module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPassive
public import FormalProof4FHE.HasteBoots.HayateRustUllbcEntry

@[expose] public section
/-!
# Read a Rust result and final library state directly from the ordinary interpreter
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOrdinary

open HayateRustAccepted (Surface)
open HayateRustPrepared (prepared demo)
open HayateRustSource (sourceBody)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcFrame (enter Image)
open HayateRustUllbcDriver (Handler run)
open HayateRustUllbcReplay (Good)
open HayateRustUllbcPassive (passive)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcCall (Service)
open HayateRustUllbcDispatch (Check Answer service cleanup unitResult verify forward)
open HayateRustUllbcMethod (cost)
open HayateRustUllbcPublic (Input)
open HayateRustCalls (Call)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S α : Type} {surface : Surface} {seed : Image} {x : Input}
    {a : Call α} {h : Handler S} {i fuel gas : Nat} {lib : Service}
    {next : Check} {demoCall : Bool} {s t : S} {dis : Dispose}
    {v : Datum} {mem out : Heap}
def invoke (h : Handler S) (dis : Dispose) (i fuel : Nat) (a : Call α)
    (seed : Image) (s : S) : Option (Datum × S) := do
  let mem ← enter i a seed
  let (out,t) ← run h dis i fuel (some 0) mem s
  return (← (out (.localSlot 0)).present,t)
theorem invoke_iff :
    invoke h dis i fuel a seed s = some (v,t) ↔
      ∃ mem out, enter i a seed = some mem ∧
        run h dis i fuel (some 0) mem s = some (out,t) ∧ out (.localSlot 0) = v ∧
        v ≠ .vacant := by
  constructor
  · intro ok
    rw [invoke] at ok
    obtain ⟨before,init,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨after,u⟩,ran,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨z,read,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    refine ⟨before,after,init,ran,?_⟩
    cases e : after (.localSlot 0) <;> rw [e] at read <;> cases read <;>
      exact ⟨rfl,by intro h; cases h⟩
  · rintro ⟨before,after,init,ran,read,exists₀⟩
    simp only [invoke,init,ran,read,Option.bind_eq_bind,Option.bind_some]
    cases v <;> first | contradiction | rfl

theorem result_iff :
    invoke (passive lib) dis i fuel a seed () = some (unitResult,()) ↔
      HayateRustUllbcExecute.invoke lib dis i fuel a seed = some unitResult := by
  rw [invoke_iff]
  constructor
  · rintro ⟨mem,out,init,ran,read,_⟩
    have good : Good i none out := by intro _ _; rw [read]; rfl
    have eq := HayateRustUllbcPassive.checked_run ran good
    simp only [HayateRustUllbcExecute.invoke,init,eq,read,Option.bind_eq_bind,Option.bind_some]
    rfl
  · intro ok
    obtain ⟨mem,out,init,ran,read⟩ := HayateRustUllbcExecute.completed ok
    refine ⟨mem,out,init,(HayateRustUllbcPassive.unchecked_run ran).1,?_,by intro h; cases h⟩
    cases e : out (.localSlot 0) <;> rw [e] at read <;> cases read
    rfl
def classify : Option Datum → Answer
  | some (.data 10 (some 0) [.tuple []]) => .accepted
  | some (.data 10 (some 1) [error]) => .rejected error
  | _ => .failed

theorem accepted {v : Option Datum} :
    classify v = .accepted ↔ v = some unitResult := by
  constructor
  · intro ok
    unfold classify at ok
    split at ok <;> first | contradiction | rfl
  · rintro rfl
    rfl

def execute (next : Check) (surface : Surface) (demoCall : Bool) (fuel : Nat)
    (a : Call α) (seed : Image) : Option Datum :=
  (invoke (passive (service next)) cleanup (HayateRustPrepared.entry surface demoCall)
    fuel a seed ()).map Prod.fst

theorem returned :
    execute next surface demoCall fuel a (x.image surface) = some unitResult ↔
    HayateRustUllbcDispatch.execute next surface demoCall fuel a x = some unitResult := by
  rw [execute,HayateRustUllbcDispatch.execute,← result_iff]
  cases invoke (passive (service next)) cleanup (HayateRustPrepared.entry surface demoCall)
      fuel a (x.image surface) () with
  | none => simp
  | some q => cases q; simp
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOrdinary
