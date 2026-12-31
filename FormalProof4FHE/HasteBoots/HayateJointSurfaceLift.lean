module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceGet

@[expose] public section
/-! Execute the projected lift tag test. The Option map runs the extracted row projection only on Some. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateSwitch.Source HayateRustUllbc
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace Caller
namespace Raw
variable {X H : Type}
def optionRows (z closure : Cell X) : Option (Cell X) :=
  match z with
  | .data 0 _ => some .absent
  | .data 1 f =>
    ((leaf numRows).normal (numberAt closure (f 0))).map (Cell.present ∘ Prod.fst)
  | _ => none

def geometryCall (geo : Cell X) :=
  ((leaf liftParameters).normal (atArg geo)).map Prod.fst

def liftCode : Code X Unit := ⟨liftRows,fun _ => .empty,fun i xs m =>
  match i,xs with
  | 420,[geo] => (geometryCall geo).map fun x => (x,m)
  | 421,[z,f] => (optionRows z f).map fun x => (x,m)
  | _,_ => none⟩

def atOption (z : Cell X) : Site X Unit := ⟨2,[(2,z)],()⟩
def atRows (z : Cell X) : Site X Unit := ⟨4,[(0,z)],()⟩

variable (a : Job X) {z v : Cell X}

theorem lift_first (ok : geometryCall a.geometry = some z) :
    liftCode.leads (atArg a.params) (atOption z) := by
  let m := fun b => liftCode.before (atArg a.params) b 0 0
  refine Code.hop 1 (m := fun b => (m b).write 2 z) ?_ (fun _ => ⟨rfl,rfl,trivial⟩)
  intro b
  have e : liftCode.run (atArg a.params) b 1 = Source.resume 2 2
      ((geometryCall a.geometry).map fun x => (x,m b)) := rfl
  rw [e,ok]
  rfl

theorem lift_second (ok : ∀ f, optionRows z f = some v) :
    liftCode.leads (atOption z) (atRows v) := by
  let m := fun b => liftCode.before (atOption z) b 0 2
  refine Code.hop 1 (m := fun b => (m b).write 0 v) ?_ (fun _ => ⟨rfl,rfl,trivial⟩)
  intro b
  have e : liftCode.run (atOption z) b 1 = Source.resume 4 0
      ((optionRows z ((m b).slots 4)).map fun x => (x,m b)) := rfl
  rw [e,ok]
  rfl

theorem lift_value (geo : geometryCall a.geometry = some z)
    (rows : ∀ f, optionRows z f = some v) :
    liftCode.normal (atArg a.params) = some (v,()) := by
  apply Code.reached
  apply ((lift_first a geo).trans (lift_second rows)).agree
  exact (Code.ends (ans := v) (out := ()) 1 (fun _ => rfl)).change (by simp)

theorem plain_rows (f : ℕ → Cell X) (h : a.inner = .data 0 f) :
    liftCode.normal (atArg a.params) = some (.absent,()) := by
  have e : innerAt a (.data 0 f) = a := by rw [← h]; rfl
  have read := plain_read a f
  rw [e] at read
  exact lift_value a (z := .absent) (by rw [geometryCall,read]; rfl) (fun _ => rfl)

theorem lifted_rows (f : ℕ → Cell X) (h : a.inner = .present (.data 0 f)) :
    liftCode.normal (atArg a.params) = some (.present (f 2),()) := by
  have e : innerAt a (.present (.data 0 f)) = a := by rw [← h]; rfl
  have read := lifted_read a f
  rw [e] at read
  apply lift_value a (z := .present (.data 0 f)) (by rw [geometryCall,read]; rfl)
  intro g
  change ((leaf numRows).normal (numberAt g (.data 0 f))).map _ = _
  rw [number_read]
  rfl

end Raw

end Caller

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
