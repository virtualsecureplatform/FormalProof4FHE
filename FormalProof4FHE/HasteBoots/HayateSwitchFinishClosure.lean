module
public import FormalProof4FHE.HasteBoots.HayateSwitchFinishProgression

@[expose] public section
/-! Run both extracted closure entry points on an arbitrary chunk. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Finish
variable {a : Setup} {j k : Fin 6} {d n : ℕ}

namespace Worker
variable (k : ℕ) (xs : List Pow) (i j : ℕ)


def cost := 4+5*k+3

theorem rows (le : i ≤ xs.length) : Path (outer k xs 0) (cost k*i) (outer k xs i) := by
  induction i with
  | zero => exact fun _ => ⟨rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.mul_succ]
    exact (ih (Nat.le_of_succ_le le)).trans
      (((begin_row k xs i le).trans (cells k xs i _ le_rfl)).trans (end_row k xs i le))

def finish : Frame := ⟨10,[(4,arr k (geo xs)),(10,.absent)],()⟩

theorem leave : Path (outer k xs xs.length) 1 (finish k xs) := by
  intro b
  let m := (outer k xs xs.length).before vm Code.partialSum b 0
  change Code.Entry.has _ (Code.resume 10 10 (if xs.length < xs.length then
    some (.present (powerAt xs xs.length),m.write 9 (.iter xs.length (powerAt xs) (xs.length+1)))
    else some (.absent,m)))
  rw [ite_eq_right (Nat.lt_irrefl _)]
  refine ⟨rfl,rfl,?_,rfl,trivial⟩
  change arr k (prior xs xs.length) = _
  rw [prior,List.take_length]

def execute (capture arg : V) : Option V := do
  let .word k := capture.field 0 | none
  let .custom (.powers us) := arg.field 0 | none
  Code.evaluate sourceVM Code.partialSum (4+cost k*us.length+1+2) [capture,arg]

theorem execute_eq : execute (cap k) (arg xs) = some (arr k (geo xs)) := by
  let inputs := [cap k,arg xs]
  have path := ((prepare k xs).trans (rows k xs _ le_rfl)).trans (leave k xs)
  have init : (start k xs).has (.atBlock 0 (Code.args inputs ())) := ⟨rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨b,eq⟩ := Code.Entry.restart init
  obtain ⟨c,last⟩ := Code.Entry.restart (path b)
  change Code.evaluate sourceVM Code.partialSum (4+cost k*xs.length+1+2) inputs = _
  rw [sourceVM_eq]
  unfold Code.evaluate Code.eval Code.invoke
  rw [eq,Machine.run_add,last]
  rfl

attribute [local irreducible] execute

def dispatch : Machine Data Unit :=
  Code.plain fun id vs =>
    match id,vs with
    | 241,[capture,arg] => execute capture arg
    | _,_ => none

def invoke (capture : V) (xs : List Pow) :=
  Code.evaluate dispatch Code.partialMut 2 [capture,arg xs]

theorem invoke_eq : invoke (cap k) xs = some (arr k (geo xs)) := by
  let inputs := [cap k,arg xs]
  let m := Code.before dispatch Code.partialMut 0 inputs ()
  have step : Code.invoke dispatch Code.partialMut 1 inputs () =
      Code.resume 0 2 ((execute (cap k) (arg xs)).map (·,m)) := rfl
  unfold invoke Code.evaluate Code.eval
  rw [Code.invoke_add _ _ 1 1,step,execute_eq]
  rfl

end Worker

end Finish

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
