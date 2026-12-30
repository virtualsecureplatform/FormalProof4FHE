module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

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
  | .blake => (128,285)
  | .shake => (12,38)

def hashImplementation : Nat → Option (HashFamily × HashOp)
  | 57 => some (.shake,.new)
  | 58 => some (.blake,.new)
  | 62 => some (.shake,.update)
  | 63 => some (.blake,.update)
  | 64 => some (.shake,.reset)
  | 65 => some (.blake,.reset)
  | _ => none

end FormalProof4FHE.HasteBoots.HayateRustSource
