"""Public API regressions for budget binding, exact replay and finite limits."""
import copy
from fractions import Fraction as Q
import json
from pathlib import Path
import unittest

from edab import Model, certify, exhaustive, load, precision_design, verify_certificate


def unit_model(**changes):
    raw = dict(A=[[1]], b=[1], X=[1], W=[0], rho=[0], eta=[0],
               rbar=[0], gamma=[1], U=[1])
    raw.update(changes)
    return Model.read(raw)


class ReplayTests(unittest.TestCase):
    def setUp(self):
        self.c = unit_model()

    def test_budget_binding(self):
        cert = certify(self.c, 1, 1, declared_budget=0)
        self.assertEqual(cert["declared_budget"], "0")
        self.assertIs(cert["admitted"], False)
        self.assertTrue(verify_certificate(self.c, 1, 1, json.loads(json.dumps(cert))))
        self.assertFalse(verify_certificate(self.c, 1, 1, cert, declared_budget=1))
        cert["admitted"] = True
        self.assertFalse(verify_certificate(self.c, 1, 1, cert))
        cert["declared_budget"] = "1"
        self.assertTrue(verify_certificate(self.c, 1, 1, cert, declared_budget=1))
        self.assertFalse(verify_certificate(self.c, 1, 1, cert, declared_budget=0))
        for bad in (-1, False, 1.0, "1/0", "bogus", [], {}):
            cert["declared_budget"] = bad
            self.assertFalse(verify_certificate(self.c, 1, 1, cert))

    def test_strict_witness_and_metadata(self):
        cert = certify(self.c, 1, 1)
        self.assertTrue(verify_certificate(self.c, 1, 1, cert))
        for key in ("L", "H", "lower_ticks", "upper_ticks", "action_ticks"):
            for convert in (float, bool):
                altered = copy.deepcopy(cert)
                altered["witness"][key][0] = convert(altered["witness"][key][0])
                self.assertFalse(verify_certificate(self.c, 1, 1, altered), key)
        for key, value in (("admitted", True), ("maximal_boxes", 4), ("cells", 2.0),
                           ("checked_vertices", 2), ("candidate_vertices", 3.0),
                           ("periods", []), ("witness", None), ("required_budget", "0")):
            self.assertFalse(verify_certificate(self.c, 1, 1, dict(cert, **{key: value})), key)
        altered = copy.deepcopy(cert)
        altered["periods"][0]["periods"][0] = True
        self.assertFalse(verify_certificate(self.c, 1, 1, altered))
        self.assertFalse(verify_certificate(self.c, 1, 1, None))
        self.assertFalse(verify_certificate(self.c, 1, 1, cert, max_vertices=2))

    def test_empty_rows_and_scan_position(self):
        cert = certify(self.c, 1, 2, declared_budget=1)
        self.assertIs(cert["admitted"], False)
        self.assertTrue(verify_certificate(self.c, 1, 2, cert))
        self.assertEqual(cert["witness"]["empty_rows"], [0])
        for rows in ([], [False], [1]):
            altered = copy.deepcopy(cert)
            altered["witness"]["empty_rows"] = rows
            self.assertFalse(verify_certificate(self.c, 1, 2, altered))
        for key, value in (("checked_vertices", 2), ("candidate_vertices", 1),
                           ("admitted", True), ("reason", "other")):
            self.assertFalse(verify_certificate(self.c, 1, 2, dict(cert, **{key: value})))

    def test_legacy_replay(self):
        legacy = certify(self.c, 1, 1, declared_budget="1/2")
        del legacy["declared_budget"]
        self.assertFalse(verify_certificate(self.c, 1, 1, legacy))
        self.assertTrue(verify_certificate(self.c, 1, 1, legacy, declared_budget="1/2"))
        self.assertTrue(verify_certificate(unit_model(budget="1/2"), 1, 1, legacy))
        self.assertFalse(verify_certificate(unit_model(budget="1"), 1, 1, legacy))
        no_budget = certify(self.c, 1, 1)
        del no_budget["declared_budget"]
        self.assertTrue(verify_certificate(self.c, 1, 1, no_budget))
        failure = certify(self.c, 1, 2)
        del failure["declared_budget"], failure["admitted"]
        self.assertTrue(verify_certificate(self.c, 1, 2, failure))
        root = Path(__file__).resolve().parents[1]
        raw = load(root / "examples" / "positive_margin.json")
        model = Model.read(raw)
        saved = certify(model, "1/16", "1/32", declared_budget=raw["budget"])
        del saved["declared_budget"]
        self.assertTrue(verify_certificate(model, "1/16", "1/32", saved))

    def test_input_validation(self):
        for bad in (None, -1, "-1", True, 0.5):
            with self.assertRaises(ValueError):
                precision_design(self.c, 1, bad, [0], [1])
        for weights in ([], [0], [False], [-1], [1, 2]):
            with self.assertRaises(ValueError):
                precision_design(self.c, 1, 1, [0], [1], weights=weights)
        for bad in (-1, True, 0.5):
            with self.assertRaises(ValueError):
                certify(self.c, 1, 2, declared_budget=bad)
        # A generator for the grid must remain usable across precision trials.
        c = unit_model(A=[["1/2"]])
        result = precision_design(c, iter([1]), 1, [0], [1])
        self.assertEqual(result["bits"], [1])

    def test_large_grid_guard(self):
        M = 1 << 70
        a = Q(1, M)
        report = exhaustive(self.c, a, 1, max_boxes=100)
        self.assertEqual((report["status"], report["boxes"]), ("inconclusive", 2*M+1))
        report = exhaustive(unit_model(rbar=[1]), a, 1, max_boxes=100, all_widths=True)
        self.assertEqual((report["status"], report["boxes"]),
                         ("inconclusive", (2*M+1)*(M+1)))


if __name__ == "__main__":
    unittest.main()
