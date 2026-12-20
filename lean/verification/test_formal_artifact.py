"""Exercise the correspondence checks with in-memory changes to the artifact.

Run from the paper root with python3 -B lean/verification/test_formal_artifact.py.
The tests never edit the manuscript, the Lean package or the registries.
"""

from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

import check_formal_artifact as audit
import review_claim


class Correspondence(unittest.TestCase):
    def run_check(self, changes, log=None):
        original = Path.read_text

        def read(path, *args, **kwargs):
            if path in changes:
                return changes[path]
            return original(path, *args, **kwargs)

        options = ["--source-only"] if log is None else ["--axiom-log", str(log)]
        stderr = StringIO()
        with patch.object(Path, "read_text", read), patch.object(sys, "argv", ["check", *options]):
            with redirect_stdout(StringIO()), redirect_stderr(stderr):
                try:
                    audit.main()
                except SystemExit as exc:
                    self.assertNotEqual(exc.code, 0)
                    return stderr.getvalue()
        return ""

    def reject(self, path, before, after, message):
        content = path.read_text(encoding="utf-8")
        self.assertIn(before, content)
        diagnostic = self.run_check({path: content.replace(before, after, 1)})
        self.assertIn(message, diagnostic)

    def test_source(self):
        self.assertEqual(self.run_check({}), "")

    def test_claim_partition(self):
        claims = json.loads(audit.CLAIMS.read_text(encoding="utf-8"))
        claims["claims"].pop()
        self.assertIn("claim-map mismatch", self.run_check({audit.CLAIMS: json.dumps(claims)}))
        claims = json.loads(audit.CLAIMS.read_text(encoding="utf-8"))
        claims["machinery"].pop()
        self.assertIn("terminal mismatch", self.run_check({audit.CLAIMS: json.dumps(claims)}))

    def test_statement_and_terminal(self):
        intro = audit.MANUSCRIPT_ROOT / "sections" / "01-introduction.tex"
        self.reject(intro, "40.146611", "40.146612", "statement of thm:analytic-order")
        self.reject(intro, r"\coverage{fragment}", r"\coverage{complete}", "annotates coverage")
        self.reject(intro, "IntegralPair.spans_of_independent_image", "wrong", "terminal list")
        self.reject(audit.SOURCE_ROOT / "Arithmetic" / "ResidualPair.lean", "a = 6 ∧ b = 4",
                    "a = 6 ∧ b = 5", "machinery terminal")
        self.reject(audit.SOURCE_ROOT / "PaperFacing" / "DetectorRows.lean", "(3,4,5,4,4)",
                    "(3,4,5,4,3)", "terminals of prop:independence")
        self.reject(audit.SOURCE_ROOT / "PaperFacing" / "SelmerBasis.lean", "hbound : d ≤ 22_776_299",
                    "hbound : d ≤ 22_776_300", "terminals of thm:selmer-basis")

    def test_model_and_statement_scope(self):
        sections = audit.MANUSCRIPT_ROOT / "sections"
        self.reject(sections / "06c-integral-reciprocity.tex",
                    "The period and the singular coordinate", "The period alone",
                    "statement of prop:integral-reciprocity")
        self.reject(audit.SOURCE_ROOT / "PaperFacing" / "ReciprocalModels.lean", "ℚ := -21 / 11",
                    "ℚ := 21 / 11", "terminals of lem:models")
        self.reject(audit.MANUSCRIPT, r"\begin{document}",
                    r"\begin{document}\begin{lemma}West\end{lemma}", "checked sections")
        self.reject(sections / "02-fano-cycles.tex", r"\label{lem:models}",
                    r"\label{lem:models}\proves{missing}", "proof marker")
        self.reject(audit.EVIDENCE, '"verification/SHA256SUMS"', '"sym5_fano_selmer.tex"',
                    "must use verification/SHA256SUMS")

    def test_interface_and_axiom_policy(self):
        module = audit.SOURCE_ROOT / "Arithmetic" / "ResidualPair.lean"
        self.reject(module, "/-- Proportional rows", "/- Proportional rows", "non-doc comment")
        self.reject(module, "end TavisRudd.Papers.Sym5FanoSelmer.ResidualPair",
                    "@[simp] theorem extra : True := by trivial\nend TavisRudd.Papers.Sym5FanoSelmer.ResidualPair",
                    "unsupported declaration syntax")
        self.reject(audit.AXIOM_AUDIT, "#print axioms ", "#check Nat\n#print axioms ",
                    "unexpected command")
        for value in ["sorryAx", "propext, propext", ""]:
            with self.subTest(payload=value):
                self.reject(audit.EXPECTED_AXIOMS, ": none", ": " + value, "unapproved")

    def test_proof_graph(self):
        section = audit.MANUSCRIPT_ROOT / "sections" / "05-integral-basis.tex"
        self.reject(section, r"\proves{thm:selmer-basis}", r"\proves{thm:unknown}", "unknown")
        self.reject(section, r"\proves{thm:selmer-basis}", "", "unpaired proof")
        self.reject(section, r"\uses{prop:sym5-projector,",
                    r"\uses{thm:unknown,", "unknown manuscript label")
        self.reject(audit.GRAPH, "rankdir=BT", "rankdir=TB", "dependency-graph.dot")
        self.reject(audit.MANUSCRIPT, r"\input{sections/05-integral-basis}", "",
                    "outside manuscript input tree")

    def test_provenance(self):
        for path, category, field, value, expected in (
            (audit.IMPORTED_SOURCES, "sources", "citation", "missing", "bibliography key"),
            (audit.IMPORTED_SOURCES, "sources", "conventions", [], "no conventions"),
            (audit.EVIDENCE, "evidence", "checksum_manifest", "missing", "checksum manifest"),
            (audit.EVIDENCE, "evidence", "commands", [], "replay command"),
        ):
            data = json.loads(path.read_text(encoding="utf-8"))
            next(iter(data[category].values()))[field] = value
            with self.subTest(field=field):
                self.assertIn(expected, self.run_check({path: json.dumps(data)}))

    def test_type_body_at_column_zero(self):
        path = Path("wrapped-type")
        for prefix in ("@", "info: X/AxiomAudit.lean:1:0: "):
            text = (prefix + "X.first : let A :=\n  Nat;\nhave a := 0;\na = 0\n"
                    + prefix + "X.second : True\nBuild completed successfully (2 jobs).")
            with patch.object(Path, "read_text", return_value=text):
                self.assertEqual(audit.observed_types(path, "X"), {
                    "X.first": "let A := Nat; have a := 0; a = 0", "X.second": "True"})

    def test_elaborated_types(self):
        types = audit.expected_types()
        axioms = audit.expected_axioms()
        log = Path("modified-types")
        name = next(iter(types))
        rows = [f"'{k}' depends on axioms: [{', '.join(v)}]" if v else
                f"'{k}' does not depend on any axioms" for k, v in axioms.items()]
        rows.extend(f"@{k} : {v}" for k, v in types.items())
        self.assertEqual(self.run_check({log: "\n".join(rows)}, log), "")
        transport = next(k for k in types if k.endswith(".DetectorRows.changed_transport"))
        wrapped = "\n".join(rows).replace(types[transport], types[transport].replace("; ", ";\n", 1))
        self.assertIn(";\nalt =", wrapped)
        self.assertEqual(self.run_check({log: wrapped}, log), "")
        self.assertIn("elaborated type mismatch",
                      self.run_check({log: wrapped.replace(";\nalt =", ";\nalt ≠", 1)}, log))
        for diagnostic in ["error: failed", "AxiomAudit.lean:5:0: error: failed"]:
            self.assertIn("error diagnostic", self.run_check({log: "\n".join(rows + [diagnostic])}, log))
        for query in ["#check @", "#print axioms "]:
            line = next(l for l in audit.AXIOM_AUDIT.read_text().splitlines() if l.startswith(query))
            self.reject(audit.AXIOM_AUDIT, line, "/-!\n" + line + "\n-/", "terminal mismatch")
        rows[-1] += " → False"
        self.assertIn("elaborated type mismatch", self.run_check({log: "\n".join(rows)}, log))
        self.reject(audit.AXIOM_AUDIT, "#check @", "-- #check @", "terminal mismatch")
        del types[name]
        self.assertIn("elaborated type inventory",
                      self.run_check({audit.EXPECTED_TYPES: json.dumps(types)}))

    def test_reader_view(self):
        data = json.loads(audit.CLAIMS.read_text(encoding="utf-8"))
        for row in data["claims"]:
            label = row["manuscript_label"]
            with self.subTest(label=label):
                view = review_claim.render(label, True)
                self.assertIn(row["statement_digest"], view)
                self.assertIn("Section sources (SHA-256)", view)
                self.assertIn("Paper conclusion", view)
                if row["declarations"]:
                    self.assertIn(row["lean_conclusion"], view)
                if label == "thm:selmer-basis":
                    self.assertIn("Proof marker  sections/05-integral-basis.tex:", view)
                    self.assertIn("Lean conclusion", view)
                    proof = view.split("## Direct prerequisites cited in the proof")[1].split("##")[0]
                    self.assertEqual(proof.strip().splitlines(), [
                        "- cor:cycles-in-selmer · absent", "- lem:torsion-free · absent",
                        "- cor:independence · fragment", "- thm:upper-bound · fragment",
                    ])
                for decl in row["declarations"]:
                    self.assertIn(decl, view)
                self.assertEqual(view.count("Recorded axioms  "), len(row["declarations"]))
        next(row for row in data["claims"] if row["declarations"]).pop("proof_route")
        self.assertIn("no proof comparison", self.run_check({audit.CLAIMS: json.dumps(data)}))

    def test_documentation_and_audit(self):
        module = audit.SOURCE_ROOT / "Arithmetic" / "ResidualPair.lean"
        self.reject(module, "/--", "/-", "non-doc comment")
        self.reject(module, "by\n  rw [linearIndependent_fin2]", "by\n  sorry", "forbidden")
        self.reject(audit.LEAN_README, "reviewer terminals", "declarations", "coverage snapshot")
        self.reject(audit.AXIOM_AUDIT, "#print axioms ", "-- #print axioms ", "terminal mismatch")
        self.reject(audit.EXPECTED_AXIOMS, "TavisRudd.Papers.Sym5FanoSelmer.", "Unknown.", "terminal mismatch")
        log = Path("truncated-output")
        self.assertIn("axiom output mismatch", self.run_check({log: ""}, log))


if __name__ == "__main__":
    unittest.main()
