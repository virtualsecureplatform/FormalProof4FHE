module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

inductive VecOp
  | deref | derefMut | asSlice | index | indexMut
  | new | withCapacity | push | reserve | clear
  deriving DecidableEq

def vectorImplementation : Nat → Option VecOp
  | 38 => some .deref
  | 40 => some .deref
  | 44 => some .deref
  | 60 => some .deref
  | 84 => some .deref
  | 108 => some .deref
  | 115 => some .index
  | 122 => some .deref
  | 148 => some .deref
  | 150 => some .deref
  | 152 => some .deref
  | 166 => some .index
  | 170 => some .index
  | 175 => some .deref
  | 179 => some .deref
  | 188 => some .deref
  | 201 => some .new
  | 204 => some .deref
  | 208 => some .withCapacity
  | 214 => some .push
  | 218 => some .deref
  | 332 => some .index
  | 379 => some .deref
  | 380 => some .deref
  | 420 => some .deref
  | 486 => some .new
  | 488 => some .push
  | 492 => some .withCapacity
  | 493 => some .index
  | 498 => some .push
  | 506 => some .index
  | 512 => some .deref
  | 526 => some .withCapacity
  | 528 => some .push
  | 535 => some .withCapacity
  | 536 => some .withCapacity
  | 539 => some .push
  | 581 => some .deref
  | 603 => some .withCapacity
  | 605 => some .push
  | 625 => some .index
  | 675 => some .withCapacity
  | 678 => some .push
  | 702 => some .withCapacity
  | 706 => some .push
  | 836 => some .deref
  | 924 => some .index
  | 926 => some .index
  | 927 => some .index
  | 934 => some .index
  | 955 => some .deref
  | 959 => some .withCapacity
  | 960 => some .push
  | 983 => some .new
  | 998 => some .deref
  | 999 => some .deref
  | 1003 => some .index
  | 1010 => some .deref
  | 1164 => some .withCapacity
  | 1165 => some .push
  | 1218 => some .asSlice
  | 1234 => some .deref
  | 1237 => some .deref
  | 1240 => some .deref
  | 1245 => some .deref
  | 1261 => some .index
  | 1266 => some .deref
  | 1270 => some .deref
  | 1344 => some .deref
  | 1345 => some .deref
  | 1353 => some .deref
  | 1360 => some .deref
  | 1367 => some .deref
  | 1380 => some .index
  | 1382 => some .index
  | 1392 => some .deref
  | 1397 => some .index
  | 1400 => some .index
  | 1403 => some .withCapacity
  | 1409 => some .push
  | 1410 => some .index
  | 1411 => some .indexMut
  | 1487 => some .withCapacity
  | 1488 => some .push
  | 1701 => some .withCapacity
  | 1855 => some .deref
  | 1893 => some .deref
  | 1899 => some .deref
  | 1972 => some .index
  | 2073 => some .push
  | 2079 => some .deref
  | 2125 => some .derefMut
  | 2178 => some .new
  | 2283 => some .deref
  | 2287 => some .deref
  | 2288 => some .deref
  | 2289 => some .deref
  | 2290 => some .asSlice
  | 2300 => some .index
  | 2331 => some .deref
  | 2627 => some .derefMut
  | 2629 => some .index
  | 2672 => some .withCapacity
  | 2673 => some .push
  | 2675 => some .index
  | 2676 => some .index
  | 2855 => some .reserve
  | 2929 => some .clear
  | 2930 => some .index
  | 2986 => some .new
  | 3061 => some .reserve
  | _ => none

end FormalProof4FHE.HasteBoots.HayateRustSource
