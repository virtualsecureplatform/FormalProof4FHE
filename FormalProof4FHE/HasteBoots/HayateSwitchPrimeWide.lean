module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimePartial
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeWide
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeEntry

@[expose] public section
/-! Follow the 25 release blocks of the four-lane widening multiply,
including the dereference of the CPU token. Both halves agree with
the full unsigned product in every lane. -/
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

def globals (i : ℕ) : V :=
  match i with
  | 167 => .word goldilocksModulus
  | 170 => .word 1024
  | _ => .empty

def plain (op : Action) : VM := ⟨globals,fun id xs m => (op id xs).map (·,m)⟩

def refOp : Action
  | 680,[x] => Code.evaluate (Code.plain fun _ _ => none) Code.readSimd 1 [x]
  | _,_ => none

def token : V := .pair .empty .empty
theorem read_token : refOp 680 [token] = some .empty := rfl

namespace Wide

def op (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 837,[v] | 845,[v] => some v
  | 839,[_,.custom (.quad x)] => some (reg fun i => swap (x i))
  | 840,[_,.custom (.quad x),.custom (.quad y)] => some (reg fun i => small (x i) (y i))
  | 680,_ => refOp id xs
  | _,_ => intrinsics id xs

def run (args : List V) :=
  (Code.evaluate (plain op) Code.wideFour 25 args).map fun v =>
    Cell.pair (v.field 0) (v.field 1)

abbrev p := Code.wideFour
abbrev vm := plain op

def products (ll lh hl hh : Quad) : Frame :=
  ⟨22,[(14,reg (splat 0xffffffff)),(24,reg ll),(28,reg lh),(32,reg hl),(36,reg hh)],()⟩

def top (ll lh hl hh : Quad) : Frame :=
  ⟨38,[(24,reg ll),(28,reg lh),(32,reg hl),(65,reg fun i => hi (ll i) (lh i) (hl i) (hh i))],()⟩

theorem split (x y : Quad) :
    (products (fun i => small (x i) (y i)) (fun i => small (x i) (swap (y i)))
      (fun i => small (swap (x i)) (y i)) (fun i => small (swap (x i)) (swap (y i)))).has
      (Code.invoke vm p 11 [token,reg x,reg y] ()) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem upper (ll lh hl hh : Quad) :
    Path vm p (products ll lh hl hh) 8 (top ll lh hl hh) :=
  fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def out (x y : Quad) (v : V) (_ : Unit) :=
  Cell.pair (v.field 0) (v.field 1) = Cell.pair (reg x) (reg y)

theorem lower (ll lh hl hh : Quad) :
    Total vm p (top ll lh hl hh) 6
      (out (fun i => lo (ll i) (lh i) (hl i)) (fun i => hi (ll i) (lh i) (hl i) (hh i))) := by
  intro b
  exact ⟨_,(),rfl,rfl⟩

theorem compose {m : VM} {p : Body} {xs : List V} {e : Frame} {x y : Quad}
    (a : e.has (Code.invoke m p 11 xs ())) (t : Total m p e 14 (out x y)) :
    ((Code.evaluate m p 25 xs).map fun v => Cell.pair (v.field 0) (v.field 1)) =
      some (Cell.pair (reg x) (reg y)) := by
  obtain ⟨v,s,h,k⟩ := t.use a
  rw [Code.evaluate,Code.eval,show 25 = 11+14 from rfl,Code.invoke_add,h]
  exact congrArg some k

theorem return_eq (x y : Quad) :
    run [token,reg x,reg y] = some (.pair
      (reg fun i => low (x i) (y i)) (reg fun i => high (x i) (y i))) :=
  compose (split x y) ((lower _ _ _ _).after (upper _ _ _ _) (by decide))

theorem run_eq (x y : Quad) (hx : valid x) (hy : valid y) :
    run [token,reg x,reg y] = some (.pair
      (reg fun i => x i*y i % 2^64) (reg fun i => x i*y i / 2^64)) := by
  rw [return_eq,funext (fun i => exact_low _ _ (hx i) (hy i)),
    funext (fun i => exact_high _ _ (hx i) (hy i))]

end Wide

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
