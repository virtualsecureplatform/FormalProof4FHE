module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

def equivalentDecls : Nat → Nat → Option (Nat × Nat)
  | 111772,82593 => some (1324,1322)
  | _,_ => none

def boxPointer : Nat → Nat → Bool
  | 25534,24938 => true
  | 25581,24940 => true
  | 47767,47632 => true
  | _,_ => false

end FormalProof4FHE.HasteBoots.HayateRustSource
