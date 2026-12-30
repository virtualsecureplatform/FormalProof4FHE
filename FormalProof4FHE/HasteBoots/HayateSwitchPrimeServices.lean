module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeWide
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeLinear

@[expose] public section
/-! The transform uses a small set of monomorphic vector primitives.
Check each argument shape, then rewrite the actual Rust calls to
pointwise word operations before reasoning about a whole kernel. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

def comparison (x y : Quad) : Mask := fun i =>
  decide (signed (x i ^^^ 2^63) > signed (y i ^^^ 2^63))

theorem comparison_eq (x y : Quad) (hx : valid x) (hy : valid y) :
    comparison x y = ltMask y x := biased x y hx hy

def services (source : Bool) : Action
  | 680,[s] => refOp 680 [s]
  | 807,xs => Wide.run xs
  | 808,[s,.custom (.quad x),.custom (.quad y)] =>
    if source then wrapping 808 [s,reg x,reg y] else some (reg fun i => add64 (x i) (y i))
  | 809,[s,.custom (.quad x),.custom (.quad y)] =>
    if source then wrapping 809 [s,reg x,reg y] else some (reg fun i => sub64 (x i) (y i))
  | 835,[s,.custom (.quad x),.custom (.quad y)] =>
    if source then greater [s,reg x,reg y] else some (flags (comparison x y))
  | 836,[s,.custom (.mask f),.custom (.quad x),.custom (.quad y)] =>
    if source then wrapping 836 [s,flags f,reg x,reg y] else some (reg (choose f x y))
  | 848,[s,.word x] =>
    if source then wrapping 848 [s,.word x] else some (reg (splat x))
  | 876,[s,.custom (.quad x),.custom (.quad y)] =>
    if source then wrapping 876 [s,reg x,reg y] else some (reg fun i => x i &&& y i)
  | 877,[s,.custom (.quad x)] =>
    if source then wrapping 877 [s,reg x] else some (reg fun i => shr32 (x i))
  | 878,[s,.custom (.quad x)] =>
    if source then wrapping 878 [s,reg x] else some (reg fun i => shl32 (x i))
  | 879,[s,.custom (.mask f),.custom (.mask g)] =>
    if source then wrapping 879 [s,flags f,flags g] else some (flags fun i => !f i && g i)
  | _,_ => none

theorem services_eq : services true = services false := by
  funext id xs
  unfold services
  split <;> rfl

def source := plain (services true)
def sim := plain (services false)

theorem source_eq : source = sim := congrArg plain services_eq

def plus (x y : Pack) := Code.evaluate source Code.solinasPlus 13
  [.empty,token,reg (bits x),reg (bits y)]
def minus (x y : Pack) := Code.evaluate source Code.solinasMinus 13
  [.empty,token,reg (bits x),reg (bits y)]

def neg (y : Quad) : Quad := fun i => sub64 goldilocksModulus (y i)

def sum (x y : Quad) :=
  choose (comparison (neg y) x) (fun i => add64 (x i) (y i)) (fun i => sub64 (x i) (neg y i))

def diff (x y : Quad) :=
  choose (comparison y x) (fun i => add64 (x i) (neg y i)) (fun i => sub64 (x i) (y i))

theorem sum_eq (x y : Pack) : plus x y = some (reg (sum (bits x) (bits y))) := by
  rw [plus,source_eq]
  rfl

theorem diff_eq (x y : Pack) : minus x y = some (reg (diff (bits x) (bits y))) := by
  rw [minus,source_eq]
  rfl

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
