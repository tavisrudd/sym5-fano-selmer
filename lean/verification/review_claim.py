#!/usr/bin/env python3
"""Read one claim from the checked correspondence, with optional elaborated types."""

from __future__ import annotations

import argparse
from contextlib import redirect_stdout
from io import StringIO
import hashlib
import json
from pathlib import Path
import re

import check_formal_artifact as audit
import dependency_graph


def locate(source: Path, pattern: str) -> str:
    text = source.read_text(encoding="utf-8")
    match = re.search(pattern, text, re.MULTILINE)
    if not match:
        audit.fail(f"missing source anchor in {source.name}")
    line = 1 + text.count("\n", 0, match.start())
    return f"{source.relative_to(audit.MANUSCRIPT_ROOT)}:{line}"


def render(label: str, show_types: bool) -> str:
    """Derive the review view from the one inventory used by the gate."""
    manifest = json.loads(audit.CLAIMS.read_text(encoding="utf-8"))
    rows = {row["manuscript_label"]: row for row in manifest["claims"]}
    if label not in rows:
        audit.fail(f"unknown manuscript label {label}")
    row = rows[label]
    marker = r"\label{" + label + "}"
    section, = (f for f in audit.manuscript_sections() if marker in f.read_text(encoding="utf-8"))
    snapshot = hashlib.sha256()
    for source in sorted(audit.manuscript_sections()):
        snapshot.update(source.name.encode() + b"\0" + hashlib.sha256(source.read_bytes()).digest())
    lines = [f"# {label} · {row['coverage']}", "",
             "Statement  " + locate(section, re.escape(marker))]
    proof = r"\proves{" + label + "}"
    for source in audit.manuscript_sections():
        if proof in source.read_text(encoding="utf-8"):
            lines.append("Proof marker  " + locate(source, re.escape(proof)))
    lines.extend([f"Statement revision (SHA-256)  {row['statement_digest']}",
                  f"Section sources (SHA-256)  {snapshot.hexdigest()}", ""])
    for field, title in [("objects", "Objects"), ("hypotheses", "Hypotheses"),
                         ("conclusion", "Paper conclusion"),
                         ("lean_conclusion", "Lean conclusion under the stated hypotheses"),
                         ("proof_route", "Lean argument and comparison with the paper"),
                         ("cautions", "Scope and limitations")]:
        if field in row:
            lines.extend([f"## {title}", "", row[field], ""])
    # Use the graph generator so a detached proof has the same edges here.
    coverage, edges = dependency_graph.collect()
    for kind, title in [("logical", "Direct prerequisites cited in the proof"),
                        ("conceptual", "Statement dependencies"),
                        ("import", "External sources and computational evidence")]:
        inputs = dict.fromkeys(src for src, target, tag in edges if target == label and tag == kind)
        if inputs:
            lines.extend([f"## {title}", ""])
            for src in inputs:
                suffix = "" if kind == "import" else f" · {coverage[src]}"
                lines.append(f"- {src}{suffix}")
            lines.append("")
    if not row["declarations"]:
        return "\n".join([*lines, "No Lean declaration is assigned to this claim."])
    sources = {p.stem: p for p in audit.reviewer_sources(manifest)}
    types = audit.expected_types() if show_types else {}
    axioms = audit.expected_axioms() if show_types else {}
    lines.extend(["## Lean declarations", "", f"Import {manifest['reviewer_module']}", ""])
    names = row["declarations"]
    if label == "thm:selmer-basis":
        names = sorted(names, key=lambda n: not n.endswith(".basis_of_ambient_classes"))
    for name in names:
        module, short = name.removeprefix(audit.NAMESPACE + ".").split(".")
        line = locate(sources[module], r"^(?:noncomputable +)?(?:theorem|lemma|def|abbrev) +"
                      + re.escape(short) + r"(?=\s|:|$)")
        lines.extend([name, line])
        if show_types:
            lines.extend([types[name], "Recorded axioms  " + (", ".join(axioms[name]) or "none")])
        lines.append("")
    return "\n".join(lines)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("label", help="semantic manuscript label")
    parser.add_argument("--types", action="store_true", help="show recorded types and axiom lists")
    args = parser.parse_args()
    # Refuse to display stale metadata. This view never elaborates Lean.
    with redirect_stdout(StringIO()):
        audit.main(["--source-only"])
    print(render(args.label, args.types))


if __name__ == "__main__":
    main()
