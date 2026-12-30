module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcValidation

@[expose] public section
-- Generated from release ULLBC by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource

open HayateRustUllbc HayateRustUllbcProjection
set_option maxRecDepth 62000
set_option maxHeartbeats 38000000

def workerResult := 145
def workerRange := 169

inductive Producer
  | borrow | enumerate | range
  deriving DecidableEq

def workerProducer : Nat → Option Producer
  | 2334 => some .borrow
  | 2335 => some .enumerate
  | 2643 => some .range
  | _ => none

-- Fn::call declaration, closure type, and whether the item includes a shared reference.
def workerImplementation : Nat → Option (Nat × Nat × Bool)
  | 2336 => some (2661,1127,true)
  | 2523 => some (2799,1171,true)
  | 2586 => some (2848,1205,true)
  | 2644 => some (2910,1222,false)
  | _ => none

end FormalProof4FHE.HasteBoots.HayateRustSource
