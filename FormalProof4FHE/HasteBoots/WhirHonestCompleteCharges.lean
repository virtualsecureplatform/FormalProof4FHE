module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteRound

@[expose] public section
/-! Bound the work of each main round and its final opening. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteCharges
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedMachine (shared)
open WhirHonestCompleteTree (following guardCost weaken eachCost verifyCost)
open WhirHonestCompleteRound (series messages count draws queries)
open WhirHonestStageRisk (seqCost scalarCost)
open WhirProofRounds (Opening draw)
open WhirMainOpenings (Final compareAll finish)
open WhirForkExecution (Passed)
open WhirProofProgram (each)
open WhirProofLoop (Stage)
open WhirMainWire (Cursor middle)
open WhirSharedSumcheck (State)
open WhirMainSegment (program)
open WhirMainFold (Edge)
open NativeBabyBearLookupLogBudget (Entries)
noncomputable section

variable (w : World)

private theorem comparisons (js : List ℕ) (p : Final) (omega : K) (alpha : Fin 3 → K) :
    Entries (each (compareAll p omega alpha js) js) w 0 := by
  have h : ∀ i, Entries (compareAll p omega alpha js i) w 0 := by
    intro i
    unfold compareAll
    split
    · exact guardCost w (Entries.pure _ _ _)
    · exact Entries.pure _ _ _
  simpa using eachCost w _ js 0 h

theorem last (tr : Transcript) (p : Final) (ctx root : Digest) (g : ℕ)
    (omega : K) (alpha : Fin 3 → K) (weight : ℕ → K) (sigma : K) :
    Entries (finish tr p ctx root g omega alpha weight sigma) (shared w) (5+13*39) := by
  unfold finish
  apply following _ (draws _ _ _ _ _ _)
  intro a ha
  have len := queries w (show Passed w _ (draw (WhirMainOpenings.commit p tr) p.nonce g 12 39) a
    from ⟨ha,List.Sublist.refl _⟩)
  apply seqCost (v := 0) _ (weaken _ (WhirHonestCompleteOpen.later _ _ _ _ _ _ _)
    (Nat.mul_le_mul_left 13 len))
  intro
  exact seqCost (v := 0) _ (comparisons _ _ _ _ _)
    fun _ => guardCost _ (Entries.pure _ _ _)

variable {S R : Type} {q b k d t g : ℕ} (edge : Edge S R q b k d t g)
  (ctx : Digest) (fuel round : ℕ) (st : Stage k)

def charge (fuel k : ℕ) := k*(fuel+3) + ((fuel+3)+(5+(fuel+3)))

theorem segment (s : State K) (pre : Input) :
    Entries (program edge round fuel s pre st) w (charge fuel k) := by
  unfold program charge
  apply seqCost _ (series _ _ _ _ _ _ _ _ _)
  intro
  exact seqCost (v := 0) _ (messages _ _ _ _ _ _ _ _ _) fun _ => Entries.pure _ _ _

theorem opening (op : Opening k) (x : Cursor) :
    Entries (middle ctx fuel edge round st op x) (shared w) (charge fuel k + (b+1)*t) := by
  unfold middle
  apply following _ (segment _ _ _ _ _ _ _)
  intro a ha
  have pass : Passed w _ (program edge round fuel x.state x.input st) a :=
    ⟨ha,List.Sublist.refl _⟩
  obtain ⟨_,_,h⟩ := WhirForkExecution.split pass
  obtain ⟨_,yes,rest⟩ := WhirForkExecution.split h
  rw [← WhirForkExecution.returned rest]
  exact seqCost (v := 0) _ (weaken _ (WhirHonestCompleteOpen.later _ _ _ _ _ _ _)
    (Nat.mul_le_mul_left _ (count w _ _ _ yes.1))) fun _ => Entries.pure _ _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteCharges
