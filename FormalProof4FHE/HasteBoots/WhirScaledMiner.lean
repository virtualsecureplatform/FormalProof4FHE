module
public import FormalProof4FHE.HasteBoots.WhirScaledPool
public import FormalProof4FHE.HasteBoots.WhirMinedCase

@[expose] public section
/-! Bound the first winning nonce using a common pool for the early
indices only. All later assignments are covered by uniform exhaustion. -/
namespace FormalProof4FHE.HasteBoots.WhirScaledMiner
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirGroundQueries (answer)
open WhirJointQueries (Seed seedPhase)
open WhirLogSelection (Case)
open WhirPowRetries (cycle pending pending_eq)
open WhirScaledSelection (fee)
open WhirScaledPool (eligible family_cost)
open WhirMinedCase (failed)
open scoped Classical
noncomputable section

def window (hard : Bool) : ℕ := 2^(if hard then 18 else 17) * 240

variable {A : Type} (p : OracleProgram.Program A) (tr : A → Transcript)
    (mode : A → Seed → Bool) (pick : A → Seed → ℕ → Case) (fuel : World → ℕ)

theorem risk {pool : Finset Case}
    (inside : ∀ a s i, i < 2^64 → pick a s i ∈ pool) (ok : WhirScaledSelection.fits pool) :
    law (failed p tr mode pick fuel) ≤ 1 / 2^80 := by
  refine (measure_mono ?_).trans (WhirScaledSelection.bound ok)
  rintro w ⟨n,_,bad⟩
  let a := answer p w
  let s := (seedPhase (tr a) w).run.1
  exact Set.mem_iUnion₂.mpr ⟨_,inside a s n.val n.isLt,(WhirCertificateEvent.wrappers _ _).mp bad⟩

theorem split_window {pool : Finset Case}
    (inside : ∀ a s i, i < window (mode a s) → pick a s i ∈ pool) :
    failed p tr mode pick fuel ⊆
      (⋃ c ∈ pool, WhirCompactSelection.event c) ∪ WhirRoundTail.exhausted 240 := by
  refine (WhirMinedCase.subset p tr mode pick fuel).trans ?_
  rintro w ⟨q,c,out,bad⟩
  let a := answer p w
  let s := (seedPhase (tr a) w).run.1
  let b := if mode a s then 18 else 17
  obtain ⟨i,_,eq,h⟩ := (WhirNonceSelector.selected b (cycle s) (pick a s) q w c).mp out
  by_cases early : i < window (mode a s)
  · exact Or.inl (Set.mem_iUnion₂.mpr
      ⟨c,eq ▸ inside a s i early,(WhirCertificateEvent.wrappers c w).mp bad⟩)
  have len : s.1.length = 32 := challenge_length w (tr a) (utf8 "WHIR PoW seed v1") 32
  have late : w ∈ pending b (cycle s) (2^b * 240) := by
    rw [pending_eq]
    apply Set.mem_iInter₂.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact h.2 j (lt_of_lt_of_le (Finset.mem_range.mp hj) (le_of_not_gt early))
  right
  unfold b at late
  split at late
  · exact Or.inr ⟨s,len,late⟩
  · exact Or.inl ⟨s,len,late⟩

theorem early_risk {pool : Finset Case}
    (inside : ∀ a s i, i < window (mode a s) → pick a s i ∈ pool)
    (ok : ∑ c ∈ pool, fee c ≤ 4088 * 2^46) :
    law (failed p tr mode pick fuel) ≤ 1 / 2^80 := by
  refine (measure_mono (split_window p tr mode pick fuel inside)).trans
    ((measure_union_le _ _).trans ?_)
  have price := (WhirScaledSelection.total pool).trans
    (ENNReal.div_le_div_right (Nat.cast_le.mpr ok) _)
  refine (add_le_add price WhirSeededNonce.short).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

def slots (q : ℕ) (hard : Bool) := 4088 * 2^46 / WhirScaledPrice.units q hard

theorem counts : slots (2^41) false = 43 ∧ slots (2^41) true = 44 := by decide +kernel

theorem routed (q : ℕ) (hard : Bool)
    (cases : Fin (slots q hard) → {c : Case // eligible q hard c})
    (route : A → Seed → ℕ → Fin (slots q hard)) (late : A → Seed → ℕ → Case) :
    law (failed p tr mode (fun a s i => if i < window (mode a s) then
      (cases (route a s i)).val else late a s i) fuel) ≤ 1 / 2^80 := by
  let f := fun i => (cases i).val
  refine early_risk p tr mode _ fuel (pool := Finset.univ.image f) ?_ ?_
  · intro a s i h
    rw [ite_eq_left h]
    exact Finset.mem_image_of_mem f (Finset.mem_univ _)
  · exact (family_cost f (fun i => (cases i).property)).trans (Nat.div_mul_le_self _ _)

end
end FormalProof4FHE.HasteBoots.WhirScaledMiner
