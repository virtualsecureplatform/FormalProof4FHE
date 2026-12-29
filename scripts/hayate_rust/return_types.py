"""Classify the payload of every monomorphized normal return."""
from .project import require


def shape(c, key, decl):
    """Use the declaration and return place. Inspect the actual Ok variant."""
    output = decl["signature"]["output"]
    slot = decl["body"]["Unstructured"]["locals"]["locals"][0]
    require(slot["index"] == 0 and c.resolve(slot["ty"]) == c.resolve(output),
            key, "return place disagrees with signature")
    is_result = c.ty_name(output) == "core::result::Result"
    if is_result:
        item = c.types[c.resolve(output)["Adt"]["id"]["Adt"]]
        args = item["item_meta"]["name"][-1]["Instantiated"]["skip_binder"]["types"]
        variants = item["kind"]["Enum"]
        require(len(args) == len(variants) == 2, key, "malformed Result")
        for index, name in enumerate(("Ok", "Err")):
            v = variants[index]
            require(v["id"] == index and v["name"] == name and
                    v["discriminant"] == {"Scalar": {"Signed": ["Isize", str(index)]}} and
                    len(v["fields"]) == 1 and
                    c.resolve(v["fields"][0]["ty"]) == c.resolve(args[index]),
                    key, "unexpected Result variant", name)
        output = args[0]
    is_unit = c.resolve(output) == {"Adt": {"id": "Tuple", "generics": {
        "regions": [], "types": [], "const_generics": [], "trait_refs": []}}}
    return is_result, is_unit


def generate(shapes, parts):
    lines = [
        "module",
        "public import FormalProof4FHE.HasteBoots.HayateRustSource.Blocks",
        "", "@[expose] public section",
        "-- Generated from Charon signatures and return places by scripts/check-hayate-source.py.",
        "namespace FormalProof4FHE.HasteBoots.HayateRustSource", "",
        "/-- Whether the method returns a Result and whether a successful payload is unit. -/",
        "def returnShape : Nat → Bool × Bool",
    ]
    for i, (f, *_) in enumerate(parts):
        checked, unit = (str(b).lower() for b in shapes[f.key])
        lines.append(f"  | {i} => ({checked},{unit}) -- {f.key}")
    lines.extend([
        "  | _ => (false,false)", "",
        "def returnsUnit (i : Nat) : Bool := (returnShape i).2", "",
        "set_option maxHeartbeats 12000000 in",
        "theorem return_tags :",
        "    (List.range count).all (fun i => (returnShape i).1 == (methods i).checked) = true := by",
        "  decide +kernel", "",
        "end FormalProof4FHE.HasteBoots.HayateRustSource", "",
    ])
    return "\n".join(lines)
