#!/usr/bin/env python3
"""Check the static trust boundary of the paper-bundled Lean companion."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from graphlib import CycleError, TopologicalSorter
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
NAMESPACE = "TavisRudd.Papers.Sym5FanoSelmer"
SOURCE_ROOT = ROOT / NAMESPACE.replace(".", "/")
CLAIMS = ROOT / "verification" / "claims.json"
EXPECTED_TYPES = ROOT / "verification" / "elaborated_types.json"
EXPECTED_AXIOMS = ROOT / "verification" / "expected_axioms.txt"
MANUSCRIPT_ROOT = ROOT.parent
SECTION_DIRS = (MANUSCRIPT_ROOT / "sections",)
AXIOM_AUDIT = SOURCE_ROOT / "Verification" / "AxiomAudit.lean"
IMPORTED_SOURCES = ROOT / "verification" / "imported-sources.json"
EVIDENCE = ROOT / "verification" / "evidence.json"
MANUSCRIPT = MANUSCRIPT_ROOT / "sym5_fano_selmer.tex"
GRAPH_GENERATOR = ROOT / "verification" / "dependency_graph.py"
GRAPH = ROOT / "verification" / "dependency-graph.dot"
LEAN_README = ROOT / "README.md"
VERIFICATION_README = ROOT / "verification" / "README.md"

FORBIDDEN = {
    "sorry": re.compile(r"\bsorry\b"),
    "admit": re.compile(r"\badmit\b"),
    "project axiom": re.compile(r"(?m)^\s*axiom\s+"),
    "unsafe": re.compile(r"\bunsafe\b"),
    "native_decide": re.compile(r"\bnative_decide\b"),
    "implemented_by": re.compile(r"\bimplemented_by\b"),
    "opaque declaration": re.compile(r"(?m)^\s*opaque\s+"),
    "kernel skipping": re.compile(r"\bdebug\.skipKernelTC\b"),
    "task identifier": re.compile(r"\bC[0-9]{2,}\b"),
}

THEOREM_ENVIRONMENTS = ("theorem", "proposition", "lemma", "corollary", "definition")
ALLOWED_COVERAGE = {"absent", "fragment", "conditional_deduction", "complete"}


def fail(message: str) -> None:
    print(f"ERROR: {message}", file=sys.stderr)
    raise SystemExit(1)


def manuscript_sections() -> tuple[Path, ...]:
    """All section sources covered by the repository-wide formal artifact."""
    sections = tuple(
        section
        for directory in SECTION_DIRS
        for section in sorted(directory.glob("*.tex"))
    )

    main = MANUSCRIPT.read_text(encoding="utf-8")
    if main.count(r"\input{formal-annotations}") != 1:
        fail("the manuscript must load formal-annotations.tex exactly once")
    if re.search(r"\\begin\{(?:" + "|".join(THEOREM_ENVIRONMENTS) + r"|proof)\}", main):
        fail("place theorem and proof environments in the checked sections")
    loaded: set[Path] = set()

    def visit(text: str) -> None:
        for stem in re.findall(r"(?m)^\\input\{(sections/[^}]+)\}", text):
            path = MANUSCRIPT_ROOT / (stem + ".tex")
            if path not in sections or path in loaded:
                fail(f"missing or repeated manuscript section {stem}")
            loaded.add(path)
            visit(path.read_text(encoding="utf-8"))

    visit(main)
    if set(sections) != loaded:
        fail(f"sections outside manuscript input tree: {sorted(set(sections) - loaded)}")
    return sections


def manuscript_environments() -> dict[str, str]:
    """Map each theorem-like manuscript environment's semantic label to its body."""
    environments: dict[str, str] = {}
    environment_pattern = re.compile(
        r"\\begin\{(" + "|".join(THEOREM_ENVIRONMENTS) + r")\}"
        r"(.*?)\\end\{\1\}",
        re.DOTALL,
    )
    for section in manuscript_sections():
        text = section.read_text(encoding="utf-8")
        for match in environment_pattern.finditer(text):
            found = re.findall(
                r"\\label\{((?:thm|prop|lem|cor|def):[^}]+)\}", match.group(2)
            )
            if len(found) != 1:
                fail(
                    f"{section.relative_to(ROOT.parent)} has a {match.group(1)} "
                    f"environment with {len(found)} semantic labels"
                )
            label = found[0]
            if label in environments:
                fail(f"duplicate manuscript label {label}")
            if r"\proves" in match.group(2):
                fail(f"{label} contains a proof marker in the statement")
            environments[label] = match.group(2)
    return environments


def manuscript_proofs(labels: set[str]) -> dict[str, str]:
    """Map each proof block to the statement it establishes.

    A proof is paired with the statement it follows, unless it carries a
    \\proves annotation naming the statement it establishes, which is how a proof
    separated from its statement is paired with it.
    """
    proofs: dict[str, str] = {}
    for section in manuscript_sections():
        text = section.read_text(encoding="utf-8")
        position = 0
        for match in re.finditer(r"\\begin\{proof\}(.*?)\\end\{proof\}", text, re.DOTALL):
            body = match.group(1)
            named = re.findall(r"\\proves\{([^}]*)\}", body)
            if len(named) > 1:
                fail(f"{section.name} has a proof with {len(named)} \\proves annotations")
            if named:
                owner = named[0].strip()
                if owner not in labels:
                    fail(f"{section.name} has a proof of unknown statement {owner!r}")
            else:
                preceding = re.findall(
                    r"\\label\{((?:thm|prop|lem|cor|def):[^}]+)\}", text[position:match.start()]
                )
                if not preceding:
                    fail(f"unpaired proof in {section.name}")
                owner = preceding[-1]
            title = re.match(r"\[Proof of Theorem~\\ref\{([^}]+)\}\]", body)
            if title and (not named or title[1] != owner):
                fail(f"detached proof of {title[1]} has inconsistent ownership")
            if owner in proofs:
                fail(f"statement {owner} has more than one proof")
            proofs[owner] = body
            position = match.end()
    return proofs


ANNOTATIONS = ("coverage", "lean", "uses", "imports", "evidence", "proves")


def statement_digest(body: str) -> str:
    """Digest of a manuscript statement, ignoring its annotations and layout.

    The annotations are removed before hashing, because the annotation gate
    already compares them with the claim map; what this digest fixes is the
    mathematical text of the statement, so that rewriting it forces the row
    describing its formal coverage to be re-examined.
    """
    stripped = body
    for macro in ANNOTATIONS:
        stripped = re.sub(r"\\" + macro + r"\{.*?\}", "", stripped, flags=re.DOTALL)
    stripped = re.sub(r"(?m)%.*$", "", stripped)
    return hashlib.sha256(" ".join(stripped.split()).encode("utf-8")).hexdigest()


PUBLIC_DECLARATION = re.compile(
    r"^(?:noncomputable +)?(theorem|lemma|def|abbrev) +(\w+)(?=\s|:|$)"
)


def source_signatures(interface_sources: tuple[Path, ...]) -> dict[str, str]:
    """Read the declarations exported by the single-namespace modules.

    Include ambient variables and local notation. A theorem ends at its
    proof assignment, whereas a definition includes its value so that edits
    to the numerical data also invalidate the corresponding digest.
    """
    signatures: dict[str, str] = {}
    for source in interface_sources:
        text = source.read_text(encoding="utf-8")
        prefix = source.stem
        if re.findall(r"(?m)^namespace\s+(\S+)", text) != [f"TavisRudd.Papers.Sym5FanoSelmer.{prefix}"]:
            fail(f"unexpected namespace in {source.name}")
        text = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
        text = re.sub(r"(?m)--.*$", "", text)
        # Accept only the declaration syntax used here. An unsupported
        # modifier, attribute or new declaration kind must get an explicit
        # parsing rule before it can enter the audited interface.
        for line in text.splitlines():
            if re.search(r"\b(?:theorem|lemma|abbrev|def|axiom|instance|inductive|class|"
                         r"opaque|structure|example|alias|export|initialize|syntax|macro|"
                         r"elab|constant|mutual)\b|@\[", line):
                if not (PUBLIC_DECLARATION.match(line) or
                        re.match(r"^(?:private theorem \w+ |local instance : |"
                                 r"attribute \[local instance\] \w)", line)):
                    fail(f"unsupported declaration syntax in {source.name}: {line[:80]}")
        chunks = re.split(r"(?m)(?=^(?:variable|local|private|noncomputable|theorem|lemma|"
                          r"abbrev|def|end|open|namespace)\b)", text)
        context = []
        for chunk in chunks:
            if chunk.startswith(("variable ", "local ", "open ")):
                context.append(chunk)
                continue
            match = PUBLIC_DECLARATION.match(chunk)
            if not match:
                continue
            kind, short = match.groups()
            key = f"{prefix}.{short}"
            if key in signatures:
                fail(f"duplicate terminal {key}")
            if kind in ("theorem", "lemma"):
                parts = re.split(r":=(?= by\b|\s*\n)", chunk, maxsplit=1)
                head, sep = parts[0], len(parts) == 2
                if not sep:
                    fail(f"missing proof boundary for {key}")
            else:
                head = chunk
            signatures[key] = " ".join(" ".join([*context, head]).split())
    return signatures


def terminal_signatures(interface_sources: tuple[Path, ...]) -> dict[str, str]:
    """Bind each source header and definition to its elaborated reviewer type."""
    headers = source_signatures(interface_sources)
    types = expected_types()
    if set(types) != {NAMESPACE + "." + name for name in headers}:
        fail("elaborated type inventory differs from the source declarations")
    return {name: header + "\n" + types[NAMESPACE + "." + name]
            for name, header in headers.items()}


def reviewer_sources(manifest: dict[str, object]) -> tuple[Path, ...]:
    """Resolve the declared section-level reviewer modules inside this package."""
    modules = manifest.get("reviewer_modules")
    if not isinstance(modules, list) or not modules or not all(isinstance(x, str) for x in modules):
        fail("claim map declares no reviewer module list")
    if len(modules) != len(set(modules)):
        fail("claim map repeats a reviewer module")
    result = tuple(ROOT / (module.replace(".", "/") + ".lean") for module in modules)
    for source in result:
        if not source.is_relative_to(SOURCE_ROOT) or not source.is_file():
            fail(f"reviewer module does not resolve inside the package: {source}")
    aggregator = manifest.get("reviewer_module")
    if not isinstance(aggregator, str) or not aggregator:
        fail("claim map declares no reviewer aggregator")
    aggregator_source = ROOT / (aggregator.replace(".", "/") + ".lean")
    if not aggregator_source.is_file():
        fail("reviewer aggregator does not resolve inside the package")
    aggregator_text = aggregator_source.read_text(encoding="utf-8")
    for module in modules:
        if f"import {module}" not in aggregator_text.splitlines():
            fail(f"reviewer aggregator does not import {module}")
    if set(aggregator_text.splitlines()) - {"", *(f"import {module}" for module in modules)}:
        fail("expected an import-only reviewer aggregate")
    return result


def terminal_digest(declarations: list[str], signatures: dict[str, str], namespace: str) -> str:
    """Digest of the statements of one row's terminals, in the recorded order."""
    payload = []
    for declaration in declarations:
        name = declaration[len(namespace) + 1:]
        if name not in signatures:
            fail(f"no signature found for terminal {declaration}")
        payload.append(signatures[name])
    return hashlib.sha256("\n".join(payload).encode("utf-8")).hexdigest()


def annotation(label: str, body: str, macro: str, arity_optional: bool = False) -> str | None:
    """Read the single argument of one formal-annotation macro from an environment."""
    matches = re.findall(r"\\" + macro + r"\{(.*?)\}", body, re.DOTALL)
    if not matches:
        if arity_optional:
            return None
        fail(f"{label} carries no \\{macro} annotation")
    if len(matches) > 1:
        fail(f"{label} carries {len(matches)} \\{macro} annotations")
    return matches[0]


def registry(path: Path, key: str, schema: str) -> dict[str, dict]:
    """Read one identifier-keyed provenance registry."""
    manifest = json.loads(path.read_text(encoding="utf-8"))
    if manifest.get("schema") != schema:
        fail(f"{path.name} has an unexpected schema")
    entries = manifest.get(key)
    if not isinstance(entries, dict):
        fail(f"{path.name} has no {key} map")
    return entries


def check_imported_sources(entries: dict[str, dict]) -> None:
    """Every imported source names a bibliography key, a pinpoint, and its conventions."""
    manuscript = MANUSCRIPT.read_text(encoding="utf-8")
    files = re.findall(r"\\bibliography\{([^}]+)\}", manuscript)
    if len(files) != 1:
        fail("expected a single bibliography list")
    bibliography = {
        key.strip()
        for name in files[0].split(",")
        for key in re.findall(r"@\w+\s*[{(]\s*([^,]+),",
                              (MANUSCRIPT_ROOT / (name.strip() + ".bib")).read_text(encoding="utf-8"))
    }
    for identifier, entry in entries.items():
        for field in ("citation", "pinpoint", "used"):
            if not isinstance(entry.get(field), str) or not entry[field].strip():
                fail(f"imported source {identifier} has no nonempty {field}")
        if entry["citation"] not in bibliography:
            fail(f"imported source {identifier} cites unknown bibliography key {entry['citation']}")
        conventions = entry.get("conventions")
        if not isinstance(conventions, list) or not conventions:
            fail(f"imported source {identifier} records no conventions")
        for convention in conventions:
            for field in ("aspect", "requirement", "matched"):
                if not isinstance(convention.get(field), str) or not convention[field].strip():
                    fail(f"imported source {identifier} has a convention with no {field}")


def check_evidence(entries: dict[str, dict]) -> None:
    """Every evidence bundle names its role, its checksum manifest, and its replay commands."""
    for identifier, entry in entries.items():
        for field in ("role", "checksum_manifest"):
            if not isinstance(entry.get(field), str) or not entry[field].strip():
                fail(f"evidence bundle {identifier} has no nonempty {field}")
        if entry["checksum_manifest"] != "verification/SHA256SUMS":
            fail(f"evidence bundle {identifier} must use verification/SHA256SUMS as its checksum manifest")
        manifest_path = ROOT.parent / entry["checksum_manifest"]
        if not manifest_path.is_file():
            fail(f"evidence bundle {identifier} names a missing checksum manifest")
        commands = entry.get("commands")
        if not isinstance(commands, list) or not commands or not all(
            isinstance(command, str) and command.strip() for command in commands
        ):
            fail(f"evidence bundle {identifier} records no replay command")


def annotated_identifiers(body: str, macro: str) -> list[str]:
    """The identifiers listed by one annotation macro, in source order."""
    payload = re.findall(r"\\" + macro + r"\{(.*?)\}", body, re.DOTALL)
    if not payload:
        return []
    cleaned = re.sub(r"%.*", "", payload[0])
    return [part.strip() for part in cleaned.split(",") if part.strip()]


def annotated_references(label: str, body: str, macro: str, known: set[str], kind: str) -> None:
    """Every identifier annotated by one macro resolves in its registry."""
    payload = annotation(label, body, macro, arity_optional=True)
    if payload is None:
        return
    cleaned = re.sub(r"%.*", "", payload)
    identifiers = [part.strip() for part in cleaned.split(",") if part.strip()]
    if not identifiers:
        fail(f"{label} annotates an empty {kind} list")
    for identifier in identifiers:
        if identifier not in known:
            fail(f"{label} annotates unknown {kind} {identifier!r}")
    if len(set(identifiers)) != len(identifiers):
        fail(f"{label} annotates a repeated {kind}")


def annotated_claim(label: str, body: str, namespace: str) -> tuple[str, list[str]]:
    """Read the coverage and terminal annotations of one manuscript environment."""
    coverage = annotation(label, body, "coverage")
    if coverage not in ALLOWED_COVERAGE:
        fail(f"{label} annotates invalid coverage {coverage!r}")
    payload = annotation(label, body, "lean", arity_optional=True)
    if payload is None:
        declarations: list[str] = []
    else:
        cleaned = re.sub(r"%.*", "", payload)
        names = [part.strip() for part in cleaned.split(",") if part.strip()]
        if not names:
            fail(f"{label} annotates an empty terminal list")
        for name in names:
            if not re.fullmatch(r"[A-Za-z0-9_'.]+", name):
                fail(f"{label} annotates malformed terminal name {name!r}")
        declarations = [f"{namespace}.{name}" for name in names]
        if len(set(declarations)) != len(declarations):
            fail(f"{label} annotates a repeated terminal")
    if coverage == "absent" and declarations:
        fail(f"absent claim {label} annotates terminals")
    if coverage != "absent" and not declarations:
        fail(f"covered claim {label} annotates no terminals")
    return coverage, declarations


def check_public_docstrings(source: Path, text: str) -> None:
    lines = text.splitlines()
    comment_depth = 0
    for index, line in enumerate(lines):
        if comment_depth:
            comment_depth += line.count("/-") - line.count("-/")
            continue
        if line.lstrip().startswith("--"):
            continue
        opening_comments = line.count("/-")
        closing_comments = line.count("-/")
        if opening_comments > closing_comments:
            comment_depth += opening_comments - closing_comments
            continue
        match = PUBLIC_DECLARATION.match(line)
        if match is None:
            continue
        previous = index - 1
        while previous >= 0 and (
            not lines[previous].strip()
            or lines[previous].lstrip().startswith("@[")
        ):
            previous -= 1
        if previous < 0 or not lines[previous].rstrip().endswith("-/"):
            fail(
                f"{source.relative_to(ROOT)}:{index + 1} public declaration "
                f"{match.group(2)} has no immediately preceding docstring"
            )
        opening = previous
        while opening >= 0 and "/-" not in lines[opening]:
            opening -= 1
        if opening < 0 or not lines[opening].lstrip().startswith("/--"):
            fail(
                f"{source.relative_to(ROOT)}:{index + 1} public declaration "
                f"{match.group(2)} has a non-doc comment"
            )


def axiom_list(payload: str, declaration: str) -> tuple[str, ...]:
    names = tuple(part.strip() for part in payload.split(","))
    if len(names) != len(set(names)) or set(names) - {"propext", "Classical.choice", "Quot.sound"}:
        fail(f"unapproved or repeated axiom in {declaration}: {names}")
    return names


def expected_axioms() -> dict[str, tuple[str, ...]]:
    result: dict[str, tuple[str, ...]] = {}
    for line_number, raw in enumerate(EXPECTED_AXIOMS.read_text(encoding="utf-8").splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if ":" not in line:
            fail(f"expected_axioms.txt:{line_number} has no colon")
        declaration, payload = (part.strip() for part in line.split(":", 1))
        if declaration in result:
            fail(f"duplicate expected-axiom row for {declaration}")
        result[declaration] = () if payload == "none" else axiom_list(payload, declaration)
    return result


def observed_types(path: Path, namespace: str) -> dict[str, str]:
    """Read wrapped #check output from either the build log or Lean stdout."""
    text = re.sub(r"(?m)^info: [^\n]*?AxiomAudit\.lean:\d+:\d+: ", "",
                  path.read_text(encoding="utf-8"))
    lines: dict[str, list[str]] = {}
    active = None
    prefix = re.compile(r"^@?(" + re.escape(namespace) + r"\.[\w.]+)\s*:\s*(.*)$")
    for line in text.splitlines():
        match = prefix.match(line)
        if match:
            active, first = match.groups()
            if active in lines:
                fail(f"repeated elaborated type for {active}")
            lines[active] = [first]
        # A let/have body can resume at column zero. Preserve the whole
        # message up to the next query, diagnostic or Lake footer.
        elif active and not line.startswith(("info: ", "warning: ", "error: ",
                                              "Build completed successfully", "'"+namespace+".")):
            lines[active].append(line)
        else:
            active = None
    return {name: " ".join(" ".join(parts).split()) for name, parts in lines.items()}


def expected_types() -> dict[str, str]:
    def unique(pairs):
        values = dict(pairs)
        if len(values) != len(pairs):
            fail("duplicate entry in elaborated type inventory")
        return values

    types = json.loads(EXPECTED_TYPES.read_text(encoding="utf-8"), object_pairs_hook=unique)
    if not isinstance(types, dict) or not all(
        isinstance(value, str) and value.strip() for value in types.values()
    ):
        fail("invalid elaborated type inventory")
    return types


def observed_axioms(path: Path) -> dict[str, tuple[str, ...]]:
    text = path.read_text(encoding="utf-8")
    if re.search(r"(?im)^(?:.*?:\s*)?(?:error|fatal error|panic):", text):
        fail("error diagnostic in audit output")
    result: dict[str, tuple[str, ...]] = {}
    pattern = re.compile(
        r"'([^']+)' (does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        re.DOTALL,
    )
    for match in pattern.finditer(text):
        declaration = match.group(1)
        payload = match.group(3)
        axioms = () if payload is None else axiom_list(payload, declaration)
        if declaration in result:
            fail(f"axiom log repeats {declaration}")
        result[declaration] = axioms
    return result


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--source-only", action="store_true")
    mode.add_argument("--axiom-log", type=Path)
    args = parser.parse_args(argv)

    manifest = json.loads(CLAIMS.read_text(encoding="utf-8"))
    if manifest.get("schema") != "sym5-fano-selmer-lean-claims-v1":
        fail("unexpected claims schema")
    interface_sources = reviewer_sources(manifest)

    sources = sorted(SOURCE_ROOT.rglob("*.lean"))
    if not sources:
        fail("no Lean sources found")
    namespace = NAMESPACE
    for source in sources:
        text = source.read_text(encoding="utf-8")
        for label, pattern in FORBIDDEN.items():
            if pattern.search(text):
                fail(f"{source.relative_to(ROOT)} contains forbidden {label}")
        check_public_docstrings(source, text)

    signatures = terminal_signatures(interface_sources)
    terminals = {f"{namespace}.{name}" for name in signatures}
    if manifest.get("axiom_audit_module") != "TavisRudd.Papers.Sym5FanoSelmer.Verification.AxiomAudit":
        fail("unexpected axiom audit module")
    if manifest.get("reviewer_module") != "TavisRudd.Papers.Sym5FanoSelmer.PaperInterface":
        fail("unexpected interface module")
    if manifest.get("terminal_namespace") != namespace:
        fail("unexpected terminal namespace")
    extras = set(sources) - set(interface_sources) - {AXIOM_AUDIT, SOURCE_ROOT / "PaperInterface.lean"}
    if extras:
        fail(f"unregistered Lean modules: {sorted(extras)}")
    raw_audit = AXIOM_AUDIT.read_text(encoding="utf-8")
    audit_text = re.sub(r"/-!.*?-/", "", raw_audit, flags=re.DOTALL)
    audited = set(re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", audit_text))
    if len(audited) != len(re.findall(r"(?m)^#print axioms\s+", audit_text)):
        fail("repeated axiom query")
    if audit_text.splitlines()[:1] != ["import TavisRudd.Papers.Sym5FanoSelmer.PaperInterface"]:
        fail("axiom audit does not import the reviewer interface")
    queries = audit_text.splitlines()[1:]
    if any(line.strip() and not re.fullmatch(r"(?:#print axioms |#check @)[\w.]+", line) for line in queries):
        fail("unexpected command or terminal mismatch in axiom audit")
    typed = re.findall(r"(?m)^#check @([\w.]+)$", audit_text)
    if set(typed) != terminals or len(typed) != len(terminals):
        fail("type audit terminal mismatch")
    if audited != terminals:
        fail(
            "axiom audit terminal mismatch: "
            f"missing={sorted(terminals - audited)} extra={sorted(audited - terminals)}"
        )

    terminal_namespace = manifest.get("terminal_namespace")
    if not isinstance(terminal_namespace, str) or not terminal_namespace:
        fail("claim map declares no terminal namespace")
    claims = manifest.get("claims", [])
    labels = [claim.get("manuscript_label") for claim in claims]
    if len(labels) != len(set(labels)):
        fail("duplicate manuscript labels in claim map")
    environments = manuscript_environments()
    expected_labels = set(environments)
    if set(labels) != expected_labels:
        fail(
            "manuscript claim-map mismatch: "
            f"missing={sorted(expected_labels - set(labels))} "
            f"extra={sorted(set(labels) - expected_labels)}"
        )
    imported_sources = registry(
        IMPORTED_SOURCES, "sources", "sym5-fano-selmer-imported-sources-v1"
    )
    check_imported_sources(imported_sources)
    evidence_bundles = registry(
        EVIDENCE, "evidence", "sym5-fano-selmer-evidence-v1"
    )
    check_evidence(evidence_bundles)
    proofs = manuscript_proofs(expected_labels)
    for label, body in environments.items():
        annotated_references(label, body, "imports", set(imported_sources), "imported source")
        annotated_references(label, body, "evidence", set(evidence_bundles), "evidence bundle")
        annotated_references(label, body, "uses", expected_labels, "manuscript label")
    for label, body in proofs.items():
        annotated_references(label, body, "imports", set(imported_sources), "imported source")
        annotated_references(label, body, "evidence", set(evidence_bundles), "evidence bundle")
        annotated_references(label, body, "uses", expected_labels, "manuscript label")
        if label in annotated_identifiers(body, "uses"):
            fail(f"the proof of {label} lists {label} among its dependencies")

    registered: set[str] = set()
    for claim in claims:
        label = claim.get("manuscript_label")
        coverage = claim.get("coverage")
        annotated_coverage, annotated_declarations = annotated_claim(
            label, environments[label], terminal_namespace
        )
        if annotated_coverage != coverage:
            fail(
                f"{label} annotates coverage {annotated_coverage} but the claim map "
                f"records {coverage}"
            )
        recorded_statement = claim.get("statement_digest")
        current_statement = statement_digest(environments[label])
        if recorded_statement != current_statement:
            fail(
                f"the statement of {label} has changed since its claim-map row was "
                f"reviewed: recorded {recorded_statement}, current {current_statement}"
            )
        if annotated_declarations != claim.get("declarations"):
            fail(
                f"{label} annotates a terminal list differing from the claim map: "
                f"annotated={annotated_declarations} recorded={claim.get('declarations')}"
            )
        if coverage not in ALLOWED_COVERAGE:
            fail(f"invalid coverage for {label}")
        for field in ("objects", "hypotheses", "conclusion", "cautions"):
            if not isinstance(claim.get(field), str) or not claim[field].strip():
                fail(f"{label} has no nonempty {field}")
        declarations = claim.get("declarations")
        if not isinstance(declarations, list):
            fail(f"{label} has no declaration list")
        if coverage == "absent" and declarations:
            fail(f"absent claim {label} registers declarations")
        if coverage != "absent" and not declarations:
            fail(f"covered claim {label} registers no declarations")
        if declarations and not str(claim.get("proof_route") or "").strip():
            fail(f"{label} has no proof comparison")
        for declaration in declarations:
            if declaration not in terminals:
                fail(f"unresolved declaration {declaration}")
            if declaration in registered:
                fail(f"terminal registered more than once: {declaration}")
            registered.add(declaration)
    for claim in claims:
        if not claim["declarations"]:
            if claim.get("terminal_digest") is not None:
                fail(f"absent claim {claim['manuscript_label']} records a terminal digest")
            continue
        recorded = claim.get("terminal_digest")
        current = terminal_digest(claim["declarations"], signatures, terminal_namespace)
        if recorded != current:
            fail(
                f"the terminals of {claim['manuscript_label']} have changed since its "
                f"claim-map row was reviewed: recorded {recorded}, current {current}"
            )

    machinery = manifest.get("machinery")
    if not isinstance(machinery, list):
        fail("claim map has no machinery list")
    for entry in machinery:
        declaration = entry.get("declaration")
        if declaration not in terminals:
            fail(f"unresolved machinery declaration {declaration}")
        if declaration in registered:
            fail(f"terminal registered more than once: {declaration}")
        if not isinstance(entry.get("reason"), str) or not entry["reason"].strip():
            fail(f"machinery declaration {declaration} has no nonempty reason")
        recorded = entry.get("terminal_digest")
        current = terminal_digest([declaration], signatures, terminal_namespace)
        if recorded != current:
            fail(
                f"the statement of machinery terminal {declaration} has changed since its "
                f"row was reviewed: recorded {recorded}, current {current}"
            )
        registered.add(declaration)
    if registered != terminals:
        fail(
            "claim-map terminal mismatch: "
            f"missing={sorted(terminals - registered)} extra={sorted(registered - terminals)}"
        )
    expected = expected_axioms()
    if set(expected) != terminals:
        fail(
            "expected-axiom terminal mismatch: "
            f"missing={sorted(terminals - set(expected))} extra={sorted(set(expected) - terminals)}"
        )
    if args.axiom_log is not None:
        observed = observed_axioms(args.axiom_log)
        if observed != expected:
            fail(
                "axiom output mismatch: "
                f"expected={expected} observed={observed}"
            )
        printed = observed_types(args.axiom_log, namespace)
        reference = expected_types()
        if printed != reference:
            changed = sorted(name for name in printed.keys() | reference.keys()
                             if printed.get(name) != reference.get(name))
            fail(f"elaborated type mismatch for {changed[:5]}")
    generator: dict[str, object] = {"__file__": str(GRAPH_GENERATOR), "__name__": "dependency_graph"}
    exec(compile(GRAPH_GENERATOR.read_text(encoding="utf-8"), str(GRAPH_GENERATOR), "exec"),
         generator)
    nodes, edges = generator["collect"]()
    dependencies = TopologicalSorter()
    referenced = set()
    for dependency, label, kind in edges:
        if kind == "import":
            referenced.add(dependency)
        else:
            dependencies.add(label, dependency)
    try:
        dependencies.prepare()
    except CycleError as error:
        fail(f"cyclic manuscript dependencies: {error.args[1]}")
    registered_inputs = set(imported_sources) | set(evidence_bundles)
    if referenced != registered_inputs:
        fail(f"unmatched evidence or imported sources: {sorted(referenced ^ registered_inputs)}")
    regenerated = generator["emit"](nodes, edges)
    if regenerated != GRAPH.read_text(encoding="utf-8"):
        fail(
            "lean/verification/dependency-graph.dot does not match the manuscript annotations; "
            "regenerate it with lean/verification/dependency_graph.py"
        )

    mode_name = "axiom-log" if args.axiom_log is not None else "source-only"
    coverage_counts = {
        coverage: sum(claim["coverage"] == coverage for claim in claims)
        for coverage in sorted(ALLOWED_COVERAGE)
    }
    coverage_snapshot = (
        f"Of {len(claims)} claims, {coverage_counts['absent']} are absent, "
        f"{coverage_counts['fragment']} are fragments, "
        f"{coverage_counts['conditional_deduction']} are conditional deductions and "
        f"{coverage_counts['complete']} {'is' if coverage_counts['complete'] == 1 else 'are'} complete. "
        f"Of {len(terminals)} reviewer terminals, {len(machinery)} are auxiliary results."
    )
    for readme in (LEAN_README, VERIFICATION_README):
        normalized = " ".join(readme.read_text(encoding="utf-8").split())
        if coverage_snapshot not in normalized:
            fail(
                f"{readme.relative_to(ROOT.parent)} has a stale or missing "
                "checked coverage snapshot"
            )
    print(
        f"PASS mode={mode_name} sources={len(sources)} terminals={len(terminals)} "
        f"manuscript_claims={len(claims)} machinery={len(machinery)} "
        f"imported_sources={len(imported_sources)} evidence={len(evidence_bundles)} "
        f"coverage={coverage_counts}"
    )


if __name__ == "__main__":
    main()
