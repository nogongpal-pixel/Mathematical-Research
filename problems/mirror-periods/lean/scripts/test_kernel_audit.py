"""Regression tests for the inventory and export guards. Run from lean/.

python3 -m unittest scripts.test_kernel_audit
"""
import json
from pathlib import Path
import tempfile
import unittest

from scripts.kernel_audit import inspect_export, read_inventory


class Guards(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.file = Path(tmp.name) / "test.ndjson"
        self.public = dict(parts=["P"], name="P", visibility="public", module="M",
                           kind="thm", axioms=[], roundtrip=True, unsafe=False, partial=False)
        self.private = dict(self.public, parts=["_private", 0], name="_private.0", visibility="private")
        self.rows = [self.public, self.private]
        self.data = [{"meta": {"format": {"version": "3.1.0"}}},
                     {"in": 1, "str": {"pre": 0, "str": "P"}},
                     {"in": 2, "str": {"pre": 0, "str": "_private"}},
                     {"in": 3, "num": {"pre": 2, "i": 0}},
                     {"thm": {"name": 1}}, {"thm": {"name": 3}}]

    def inventory(self):
        self.file.write_text("module M\n" + "".join(json.dumps(r) + "\n" for r in self.rows))
        return read_inventory(self.file, {"M"})

    def check(self):
        roots = self.inventory()[0]
        self.file.write_text("".join(json.dumps(r, separators=(",", ":")) + "\n" for r in self.data))
        return inspect_export(self.file, roots)

    def test_valid(self):
        self.assertEqual(self.check(), ("", 2))

    def test_missing_private(self):
        self.data.pop()
        self.assertRaisesRegex(RuntimeError, "Missing", self.check)

    def test_distinguishes_string_and_number(self):
        self.data[3] = {"in": 3, "str": {"pre": 2, "str": "0"}}
        self.assertRaisesRegex(RuntimeError, "Missing", self.check)

    def test_wrong_kind(self):
        self.data[-1] = {"def": {"name": 3, "safety": "safe"}}
        self.assertRaisesRegex(RuntimeError, "wrong kind", self.check)

    def test_hidden_partial(self):
        self.data += [{"in": 4, "str": {"pre": 0, "str": "Q"}},
                      {"def": {"name": 4, "safety": "partial"}}]
        self.assertRaisesRegex(RuntimeError, "Non-kernel definition", self.check)

    def test_hidden_axiom(self):
        self.data += [{"in": 4, "str": {"pre": 0, "str": "sorryAx"}},
                      {"axiom": {"name": 4, "isUnsafe": False}}]
        self.assertRaisesRegex(RuntimeError, "Unapproved exported axiom", self.check)

    def test_unsafe(self):
        self.private["unsafe"] = True
        self.assertRaisesRegex(RuntimeError, "Unsafe declaration", self.inventory)

    def test_unmatched_partial(self):
        self.private["partial"] = True
        self.assertRaisesRegex(RuntimeError, "Unmatched partial", self.inventory)

    def test_required_module(self):
        self.inventory()
        self.assertRaisesRegex(RuntimeError, "Module mismatch", read_inventory, self.file, {"M", "N"})

    def test_duplicate(self):
        self.data.append(self.data[-1])
        self.assertRaisesRegex(RuntimeError, "Duplicate export", self.check)

    def test_unapproved_dependency(self):
        self.private["axioms"] = ["unapproved"]
        self.assertRaisesRegex(RuntimeError, "Unapproved axiom", self.inventory)

    def test_inductive(self):
        for i, kind in enumerate(["induct", "ctor", "rec"], start=4):
            self.rows.append(dict(self.public, name=kind, parts=[kind], kind=kind))
            self.data.append({"in": i, "str": {"pre": 0, "str": kind}})
        self.data.append({"inductive": {"types": [{"name": 4}],
                                        "ctors": [{"name": 5}], "recs": [{"name": 6}]}})
        self.assertEqual(self.check(), ("", 5))
        self.data[-1]["inductive"]["recs"].clear()
        self.assertRaisesRegex(RuntimeError, "Missing", self.check)


if __name__ == "__main__":
    unittest.main()
