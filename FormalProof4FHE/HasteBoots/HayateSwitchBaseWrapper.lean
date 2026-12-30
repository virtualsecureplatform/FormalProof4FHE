module
public import FormalProof4FHE.HasteBoots.HayateSwitchBaseSelect
public import FormalProof4FHE.HasteBoots.HayateSwitchCoeffConst
public import FormalProof4FHE.HasteBoots.HayateSwitchCoeffAssign

@[expose] public section
/-! The generic dot_base first attempts the Goldilocks specialization.
A returned None selects a second path through zip. Model the mutable
iterator cursor separately from the borrowed extension accumulator. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Arithmetic
open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open HayateGoldSix (K)
open HayateGoldSix.Lazy
open Wire (Sextic value sextic value_sextic)

namespace BaseDot
open Source.Code (Entry Path Total)

def selectCall (id : ℕ) (xs : List V) :=
  if id = 507 then Code.evaluate selector program (5+18) xs else none

def specialized (xs : List V) := Code.evaluate (Code.plain selectCall) Code.specializedBase 2 xs

def wrapCall (id : ℕ) (xs : List V) (m : Locals Unit Unit) : Reply Unit Unit :=
  match id,xs with
  | 83,[.vector n get] => some (.vector n (fun i => (get i).field 0),m)
  | 454,_ => (specialized xs).map (·,m)
  | 76,[] => (Coeff.constant false).map (·,m)
  | 85,[.vector n f] | 274,[.vector n f] => some (.iter n f 0,m)
  | 455,[.iter n f 0,.iter p g 0] =>
    some (.iter (min n p) (fun i => .pair (f i) (g i)) 0,m)
  | 456,[x] => some (x,m)
  | 457,[.ptr k] =>
    match m.slots k with
    | .iter n f j =>
      if j < n then some (.present (f j),m.write k (.iter n f (j+1)))
      else some (.absent,m)
    | _ => none
  | 164,_ => (Coeff.scale xs).map (·,m)
  | 89,[.ptr k,y] =>
    (Coeff.write Code.fieldAddAssign (m.slots k) y).map fun z => (.empty,m.write k z)
  | _,_ => none

def wrapper : Machine Unit Unit := ⟨Code.sexticGlobal,wrapCall⟩
abbrev wrapperBody := Code.extensionBase

namespace Task
variable (t : Task)

def wrappedWeights : V := .vector t.n fun j => ext (row (t.a j))
def wrapped := [t.wrappedWeights,t.scalars]
def checked (v : V) : Entry Unit Unit :=
  ⟨4,[(1,t.wrappedWeights),(2,t.scalars),(5,v)],()⟩

theorem decline (large : 2^30 ≤ t.len) :
    ∃ get, Code.evaluate selector program (5+18) t.inputs = some (.data 0 get) := by
  have h := t.bound
  rw [decide_eq_true large,ite_eq_left rfl] at h
  obtain ⟨b,w⟩ := Code.Entry.restart h
  have h₁ : ∃ get, selector.run program ((t.branch 7).start b) 2 = .returned (.data 0 get) () :=
    ⟨_,rfl⟩
  obtain ⟨get,h₁⟩ := h₁
  rw [Code.evaluate,Code.eval,Code.invoke_add _ _ 4 19,w,show 19=2+17 from rfl,
    Machine.run_add,h₁,Machine.returned]
  exact ⟨_,rfl⟩

attribute [local irreducible] rows Packed.Mixed.Task.run

theorem dispatch {v : V} (run : Code.evaluate selector program (5+18) t.inputs = some v) :
    specialized t.inputs = some v := by
  let vm := Code.plain selectCall
  let m := Code.before vm Code.specializedBase 0 t.inputs ()
  have h : Code.invoke vm Code.specializedBase 1 t.inputs () = Code.resume 0 2
      ((Code.evaluate selector program (5+18) t.inputs).map (·,m)) := by rfl
  rw [run] at h
  rw [specialized,Code.evaluate,Code.eval,Code.invoke_add _ _ 1 1,h]
  rfl

attribute [local irreducible] specialized

theorem check_run {v : V} (run : Code.evaluate selector program (5+18) t.inputs = some v) :
    (t.checked v).has (Code.invoke wrapper wrapperBody 2 t.wrapped ()) := by
  let m := Code.before wrapper wrapperBody 1 t.wrapped ()
  change Entry.has _ (Code.resume 5 4 ((specialized t.inputs).map (·,m)))
  rw [t.dispatch run]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

end Task

end BaseDot

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
