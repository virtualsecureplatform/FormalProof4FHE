module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-joint-surface.py.
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

inductive HashFamily
  | shake | blake
  deriving DecidableEq

inductive HashOp
  | new | update | reset
  deriving DecidableEq

def hashLayout : HashFamily → Nat × Nat
  | .blake => (103,259)
  | .shake => (11,33)

def hashImplementation : Nat → Option (HashFamily × HashOp)
  | 46 => some (.shake,.new)
  | 47 => some (.blake,.new)
  | 51 => some (.shake,.update)
  | 52 => some (.blake,.update)
  | 53 => some (.shake,.reset)
  | 54 => some (.blake,.reset)
  | _ => none

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
