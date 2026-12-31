module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveSelection

@[expose] public section
/-! Characterize the exact normal result of the group closure on arbitrarily many slots. The first failed comparison forces the error variant. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateSwitch.Source
open Wire Wire.Replay
open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8)
open HayateReadRows (Plan)
open HayateRustChannel (Reader reply)
open HayateRustBatch (channel)
open NativeFieldVector (State)
open HayateDeferredOrder (Stage Stages)
open WhirProofBytes (Vec)
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace NativeBatch.Engine

variable {r n j cap : ℕ} {w : Fin 1024} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof} {u : Input p} {W : World} {s t parent : Transcript}
    {ps : List (Sextic × Sextic)} {xs : List Reader} {as : List Sextic}

open HayateRustUllbc
open WhirMultiProof (Raw)
open WhirTableSlots (Tables)
namespace Resolution
variable (H : Wire.Hash) {t i m : ℕ}

namespace Selection
variable (e : Capture) (a : Selection t)

theorem remaining_iff (s : Fin t) :
    a.remaining H e s.val ↔ a.correct H e s ∧ a.remaining H e (s.val+1) := by
  refine ⟨fun h => ⟨h s le_rfl,fun i hi => h i (by omega)⟩,?_⟩
  rintro ⟨now,later⟩ i hi
  rcases hi.eq_or_lt with eq|lt
  · exact (Fin.ext eq : s = i) ▸ now
  exact later i lt

def result (i : ℕ) := if a.remaining H e i then Deferred.ok a.value else wrong

theorem scan (fit : a.Fits e) (hi : i ≤ t) :
    (closure H).agrees (a.cursor H e i) (a.result H e i) () True := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [result,ite_eq_left (by intro s h; exact False.elim (Nat.not_le.mpr s.isLt h))]
    exact a.last H e
  | of_succ j lt ih =>
    let s : Fin t := ⟨j,lt⟩
    apply (a.compare_slot H e fit s).agree
    change (closure H).agrees _ (a.result H e s.val) _ _
    rw [result,a.remaining_iff H e s]
    by_cases pass : a.correct H e s
    · rw [decide_eq_false (not_not.mpr pass),and_iff_right pass]
      exact (a.next_slot H e fit s).agree ih
    rw [decide_eq_true pass,ite_eq_right (fun h => pass h.1)]
    exact reject H _ _ _ _ _ _ _

theorem returned (fit : a.Fits e) :
    callGroup H e.cell (tuple a.tree a.tabs) =
      some (if ∀ s, a.correct H e s then Deferred.ok a.value else wrong) := by
  have eq := Code.reached ((a.initial H e fit).agree (a.scan H e fit (Nat.zero_le _)))
  rw [callGroup,eq]
  simp [result,remaining]

theorem success_iff (fit : a.Fits e) (v : Slot) :
    callGroup H e.cell (tuple a.tree a.tabs) = some (Deferred.ok v) ↔
      (∀ s, a.correct H e s) ∧ v = a.value := by
  rw [a.returned H e fit]
  split
  next h =>
    rw [and_iff_right h,Option.some.injEq]
    exact ⟨fun eq => (congrArg (fun x : Slot => x.field 0) eq).symm,fun eq => eq ▸ rfl⟩
  next h =>
    simp [h,wrong,Deferred.ok,Cell.present]

end Selection

end Resolution

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
