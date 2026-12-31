module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-joint-surface.py.
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

inductive VecOp
  | deref | derefMut | asSlice | index | indexMut
  | new | withCapacity | push | reserve | clear
  deriving DecidableEq

def vectorImplementation : Nat → Option VecOp
  | 28 => some .deref
  | 30 => some .deref
  | 34 => some .deref
  | 49 => some .deref
  | 73 => some .deref
  | 97 => some .deref
  | 104 => some .index
  | 111 => some .deref
  | 137 => some .deref
  | 139 => some .deref
  | 141 => some .deref
  | 156 => some .index
  | 160 => some .index
  | 165 => some .deref
  | 169 => some .deref
  | 178 => some .deref
  | 191 => some .new
  | 194 => some .deref
  | 198 => some .withCapacity
  | 204 => some .push
  | 208 => some .deref
  | 326 => some .index
  | 372 => some .deref
  | 373 => some .deref
  | 413 => some .deref
  | 433 => some .deref
  | 483 => some .new
  | 485 => some .push
  | 489 => some .withCapacity
  | 490 => some .index
  | 495 => some .push
  | 503 => some .index
  | 509 => some .deref
  | 523 => some .withCapacity
  | 525 => some .push
  | 532 => some .withCapacity
  | 580 => some .deref
  | 602 => some .withCapacity
  | 604 => some .push
  | 625 => some .index
  | 696 => some .push
  | 721 => some .withCapacity
  | 725 => some .push
  | 865 => some .deref
  | 910 => some .deref
  | 995 => some .index
  | 997 => some .index
  | 998 => some .index
  | 1005 => some .index
  | 1041 => some .deref
  | 1045 => some .withCapacity
  | 1046 => some .push
  | 1067 => some .new
  | 1083 => some .deref
  | 1084 => some .deref
  | 1088 => some .index
  | 1095 => some .deref
  | 1275 => some .withCapacity
  | 1276 => some .push
  | 1331 => some .asSlice
  | 1346 => some .deref
  | 1349 => some .deref
  | 1356 => some .deref
  | 1371 => some .index
  | 1376 => some .deref
  | 1380 => some .deref
  | 1703 => some .withCapacity
  | 1704 => some .push
  | 1974 => some .withCapacity
  | 1984 => some .withCapacity
  | 1988 => some .push
  | 2392 => some .index
  | 2546 => some .push
  | 2554 => some .deref
  | _ => none

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
