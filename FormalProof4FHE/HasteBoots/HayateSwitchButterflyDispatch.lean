module
public import FormalProof4FHE.HasteBoots.HayateSwitchButterflyVector

@[expose] public section
/-! The release extraction has constant target-feature tests.
For every WHIR serial butterfly, the minimum length takes the large
branch and the dispatcher returns the two mutated buffers. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Butterfly
open NativeFields NativeFieldRepresentation HayateGoldSix.Simd
open Packed (E V single)
open Native (Seq)
open Source.Code (Entry Path)
open Dif.Buffers (both start invoke)

def applyVector (m : M) (p q : ℕ) : Reply Reg Unit :=
  (vector (m.slots p) (m.slots q)).map fun (v,l,r,_) => (v,(m.write p l).write q r)

def dispatch : VM :=
  ⟨globals,fun id xs m =>
    match id,xs with
    | 543,[.ptr p,.ptr q] => applyVector m p q
    | _,_ => common id xs m⟩

abbrev outer := Code.pairDispatch

def execute (l r : V) := Dif.Buffers.invoke dispatch outer 8 (args outer) l r ()

namespace Task
variable (t : Task)

def ready : Frame :=
  ⟨7,[(1,.ptr 56),(2,.ptr 57),(56,array t.n t.x),(57,array t.n t.y)],()⟩

def initialCall :=
  Dif.Buffers.start outer (args outer) (array t.n t.x) (array t.n t.y) ()

theorem choose (large : 16 ≤ t.n) :
    t.ready.has (dispatch.run outer t.initialCall 4) := by
  let e : Frame := ⟨0,[],()⟩
  let b := ((Code.args (args outer) ()).write 56 (array t.n t.x) |>.write 57 (array t.n t.y)).slots
  let m := e.before dispatch outer b 3
  have step : dispatch.run outer t.initialCall 4 =
      Progress.atBlock (if decide (min t.n t.n ≥ 16) then 7 else 8) m := rfl
  rw [step,min_self,decide_eq_true large,ite_eq_left rfl]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem selected (align : 8 ∣ t.n) (fit : t.n < 2^64) (b : Bank Reg) :
    both dispatch outer (dispatch.run outer (t.ready.start b) 4) =
      some (.absent,t.left t.count,t.right t.count,()) := by
  let m := t.ready.before dispatch outer b 3
  change both dispatch outer (Code.resume 15 25
    ((vector (array t.n t.x) (array t.n t.y)).map fun (v,l,r,_) =>
      (v,(m.write 56 l).write 57 r))) = _
  rw [t.vector_eq align fit]
  rfl

theorem execute_eq (large : 16 ≤ t.n) (align : 8 ∣ t.n) (fit : t.n < 2^64) :
    execute (array t.n t.x) (array t.n t.y) =
      some (.absent,t.left t.count,t.right t.count,()) := by
  obtain ⟨b,h⟩ := Entry.restart (t.choose large)
  change both dispatch outer (dispatch.run outer t.initialCall (4+4)) = _
  rw [Machine.run_add,h,t.selected align fit]

end Task

end Butterfly
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
