module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcCapture

@[expose] public section
/-!
# Unmonitored execution of complete Rust frames with a fixed service
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcExecute

open HayateRustUllbc HayateRustUllbcHeap
open HayateRustUllbcCall (Service)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcConditions (source)
open HayateRustUllbcFrame (Image enter)
open HayateRustCalls (Call)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {i j fuel gas : Nat} {pc : Option Nat} {mem after : Heap}
    {lib : Service} {cleanup : Dispose} {a : Call α} {image : Image} {v : Datum}
/-- Direct execution with a block budget. Neither successor indices
    nor replies are replay inputs. The service is fixed for this frame. -/
def run (lib : Service) (cleanup : Dispose) (i : Nat) : Nat → Option Nat → Heap → Option Heap
  | _, none, mem => some mem
  | 0, some _, _ => none
  | fuel+1, some j, mem => do
    let bb ← source i j
    let (next,out) ← HayateRustUllbcBlock.run lib cleanup i bb mem
    run lib cleanup i fuel next out

theorem split (ok : run lib cleanup i (fuel+1) (some j) mem = some after) :
    ∃ raw next middle, source i j = some raw ∧
      HayateRustUllbcBlock.run lib cleanup i raw mem = some (next,middle) ∧
      run lib cleanup i fuel next middle = some after := by
  rw [run] at ok
  obtain ⟨raw,hit,exec⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨next,middle⟩,step,tail⟩ := Option.bind_eq_some_iff.mp exec
  exact ⟨raw,next,middle,hit,step,tail⟩
theorem monotone (ok : run lib cleanup i fuel pc mem = some after) (le : fuel ≤ gas) :
    run lib cleanup i gas pc mem = some after := by
  induction fuel generalizing gas pc mem with
  | zero =>
    cases pc with
    | none => cases gas <;> exact ok
    | some => contradiction
  | succ fuel ih =>
    cases pc with
    | none => cases gas <;> exact ok
    | some j =>
      obtain ⟨raw,next,middle,hit,step,tail⟩ := split ok
      cases gas with
      | zero => contradiction
      | succ gas =>
        simpa only [run,hit,Option.bind_eq_bind,Option.bind_some,step] using
          ih tail (Nat.le_of_succ_le_succ le)

theorem unique (first : run lib cleanup i fuel pc mem = some after) {other : Heap}
    (second : run lib cleanup i gas pc mem = some other) : after = other := by
  rcases Nat.le_total fuel gas with h | h
  · exact Option.some.inj ((monotone first h).symm.trans second)
  · exact Option.some.inj (first.symm.trans (monotone second h))
/-- Read the actual return place of a source frame. Each call is
    resolved by the service on its evaluated, already taken arguments. -/
def invoke (lib : Service) (cleanup : Dispose) (i fuel : Nat) (a : Call α)
    (image : Image) : Option Datum := do
  let mem ← enter i a image
  let out ← run lib cleanup i fuel (some 0) mem
  (out (.localSlot 0)).present

theorem completed (ok : invoke lib cleanup i fuel a image = some v) :
    ∃ mem after, enter i a image = some mem ∧
      run lib cleanup i fuel (some 0) mem = some after ∧
      (after (.localSlot 0)).present = some v := by
  obtain ⟨before,init,run⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨out,done,read⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨before,out,init,done,read⟩

theorem extend (ok : invoke lib cleanup i fuel a image = some v) (le : fuel ≤ gas) :
    invoke lib cleanup i gas a image = some v := by
  obtain ⟨before,out,init,done,read⟩ := completed ok
  simp only [invoke,init,Option.bind_eq_bind,Option.bind_some,monotone done le,read]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcExecute
