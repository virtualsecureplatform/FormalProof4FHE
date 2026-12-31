module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-joint-surface.py.
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

def equivalentDecls : Nat → Nat → Option (Nat × Nat)
  | _,_ => none

def boxPointer : Nat → Nat → Bool
  | 25077,24460 => true
  | 25124,24462 => true
  | 49051,48911 => true
  | _,_ => false

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
