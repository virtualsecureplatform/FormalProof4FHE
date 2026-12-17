module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteTree

@[expose] public section
/-! Bound the work of the four opening checks by the number of queried positions. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteOpen
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirProofProgram (base Base each)
open WhirProofRounds (Opening authenticate Final compareAll)
open WhirGroupSlots (Table Info Row put fill)
open WhirHonestCompleteTree (weaken guardCost verifyCost eachCost)
open WhirHonestStageRisk (seqCost)
open WhirGoldFour (K)
open NativeBabyBearLookupLogBudget (Entries)
noncomputable section

private theorem fillLength (d : Info) (t out : Table) (is : List Row)
    (h : fill d t is = some out) : out.keys.length ≤ t.keys.length + is.length := by
  induction is generalizing t with
  | nil =>
    rw [fill] at h
    cases Option.some.inj h
    exact le_rfl
  | cons i is ih =>
    rw [fill] at h
    split at h
    · have le := ih _ h
      have putLe : (put d t i).keys.length ≤ t.keys.length+1 := by
        unfold put
        dsimp only
        split <;> simp
      rw [List.length_cons]
      omega
    · cases h

theorem keys (d : Info) (t : Table) (ok : WhirGroupSlots.Accepted d t) :
    t.keys.length ≤ 4 := by
  simpa [WhirGroupSlots.empty,Row] using fillLength d _ _ _ ok.1

variable (w : World) (ctx root : Digest) (js : List ℕ)

theorem first (d : Info) (c : WhirCacheAgreement.Commitments) (t : Table)
    (ht : t.keys.length ≤ 4) (b : Base) :
    Entries (base d c root t js b) w (80*js.length) := by
  unfold base
  apply guardCost
  apply weaken w (m := 80*js.length) (n := (List.finRange t.keys.length).length *
    (16*js.length) + 16*js.length)
  · apply seqCost w
    · apply eachCost
      intro
      exact verifyCost _ _ _ _ _ _ _
    · intro
      exact guardCost w (verifyCost _ _ _ _ _ _ _)
  · rw [List.length_finRange]
    have le := Nat.mul_le_mul_right (16*js.length) ht
    omega

theorem later {k : ℕ} (r depth : ℕ) (p : Opening k) :
    Entries (authenticate ctx root r depth js p) w ((depth+1)*js.length) :=
  guardCost w (verifyCost _ _ _ _ _ _ _)

theorem comparisons (p : Final) (omega : K) (alpha : Fin 1 → K) :
    Entries (each (compareAll p omega alpha js) js) w 0 := by
  have h : ∀ i, Entries (compareAll p omega alpha js i) w 0 := by
    intro i
    unfold compareAll
    split
    · exact guardCost w (Entries.pure _ _ _)
    · exact Entries.pure _ _ _
  simpa using eachCost w _ js 0 h

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteOpen
