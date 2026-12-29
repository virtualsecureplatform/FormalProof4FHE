"""Reject changes at the boundary of the release global image."""

import sys
from types import SimpleNamespace
import unittest

sys.dont_write_bytecode = True
from hayate_rust import static_data


class StaticTest(unittest.TestCase):
    def setUp(self):
        self.fn = {"def_id": 10, "is_global_initializer": 17,
                   "body": {"Unstructured": {}}}
        self.item = {"def_id": 17, "global_kind": "NamedConst",
                     "item_meta": {"name": [{"Ident": [x, 0]}
                                            for x in static_data.NAMES[17].split("::")]},
                     "value": {"kind": {"Call": [{"kind": {"Fun": {"Regular": 10}}}, []]}}}
        self.c = SimpleNamespace(mod={"fun_decls": {10: self.fn}, "global_decls": {17: self.item}})

    def test_reference_under_projection(self):
        ty = {"Deduplicated": 34}
        glob = {"kind": {"Global": {"id": 19}}, "ty": ty}
        place = {"kind": {"Projection": [glob, "Deref"]}, "ty": ty}
        statement = {"Assign": [place, {"Use": [{"Copy": glob}, "No"]}]}
        self.assertEqual(list(static_data.references(statement)), [(19, ty), (19, ty)])

    def test_identity(self):
        self.assertIs(static_data.declaration(self.c, 17), self.item)

    def test_rebound_initializer(self):
        self.fn["is_global_initializer"] = 5
        with self.assertRaisesRegex(ValueError, "static initializer"):
            static_data.declaration(self.c, 17)

    def test_reindexed_function(self):
        self.fn["def_id"] = 20
        with self.assertRaisesRegex(ValueError, "static initializer"):
            static_data.declaration(self.c, 17)

    def test_hidden_initializer(self):
        self.fn["body"] = "Opaque"
        with self.assertRaisesRegex(ValueError, "static initializer"):
            static_data.declaration(self.c, 17)

    def test_changed_item(self):
        self.item["item_meta"]["name"][-1]["Ident"][0] = "OTHER_ID"
        with self.assertRaisesRegex(ValueError, "static declaration"):
            static_data.declaration(self.c, 17)

    def test_changed_kind(self):
        self.item["global_kind"] = "Static"
        with self.assertRaisesRegex(ValueError, "static declaration"):
            static_data.declaration(self.c, 17)


if __name__ == "__main__":
    unittest.main()
