module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.Dedup

@[expose] public section

/-!
# Ordered column draws and transport deduplication

Schedule 5 draws Q columns WITH replacement, then sorts and deduplicates for
authentication. The sample space has Q independent coordinates even if fewer
than Q distinct columns are sent. These counting facts do not assert freshness
of the Fiat--Shamir stream; that remains a separate theorem.
-/

namespace FormalProof4FHE.HasteBoots.ColumnSampling

variable {Position : Type*} [DecidableEq Position]

/-- Deduplication preserves the event of missing every bad column. -/
theorem misses_dedup_iff (samples : List Position) (bad : Set Position) :
    (∀ p ∈ samples.dedup, p ∉ bad) ↔ (∀ p ∈ samples, p ∉ bad) := by
  simp only [List.mem_dedup]

/-- Ordered length-Q outcomes that land entirely in the designated good columns. -/
def goodDrawsEquiv (good : Finset Position) (queries : ℕ) :
    {draw : Fin queries → Position // ∀ i, draw i ∈ good} ≃
      (Fin queries → {p : Position // p ∈ good}) where
  toFun draw i := ⟨draw.1 i, draw.2 i⟩
  invFun draw := ⟨fun i => (draw i).1, fun i => (draw i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exponent is the ordered quota, not the number of distinct transmitted columns. -/
theorem card_goodDraws [Fintype Position] (good : Finset Position) (queries : ℕ) :
    Fintype.card {draw : Fin queries → Position // ∀ i, draw i ∈ good} =
      good.card ^ queries := by
  classical
  rw [Fintype.card_congr (goodDrawsEquiv good queries)]
  simp

/-- If two sets share at most the stated quota, put their overlap into
a quota-sized exception set. The other columns split into disjoint
allowable sets for the two draws. -/
theorem exists_shared_exception_split [Fintype Position] (first second : Finset Position)
    (quota : ℕ) (fits : quota ≤ Fintype.card Position) (overlap : (first ∩ second).card ≤ quota) :
    ∃ (exceptions : (Finset.univ : Finset Position).powersetCard quota)
      (assigned : (Finset.univ \ exceptions.val).powerset),
      first ⊆ exceptions.val ∪ assigned.val ∧ second ⊆ Finset.univ \ assigned.val ∧
      (exceptions.val ∪ assigned.val).card + (Finset.univ \ assigned.val).card =
        Fintype.card Position + quota := by
  obtain ⟨exceptions, overlapInside, _, size⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (first ∩ second)) overlap (by simpa only [Finset.card_univ] using fits)
  let assigned := first \ exceptions
  have assignedInside : assigned ⊆ Finset.univ \ exceptions := by
    intro position member
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp member).2⟩
  refine ⟨⟨exceptions, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, size⟩⟩,
    ⟨assigned, Finset.mem_powerset.mpr assignedInside⟩, ?_, ?_, ?_⟩
  · intro position member
    by_cases excepted : position ∈ exceptions
    · exact Finset.mem_union_left _ excepted
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨member, excepted⟩)
  · intro position member
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, fun taken => ?_⟩
    have inside := Finset.mem_sdiff.mp taken
    exact inside.2 (overlapInside (Finset.mem_inter.mpr ⟨inside.1, member⟩))
  · have disjoint : Disjoint exceptions assigned := by
      apply Finset.disjoint_left.mpr
      intro position excepted taken
      exact (Finset.mem_sdiff.mp taken).2 excepted
    change (exceptions ∪ assigned).card + ((Finset.univ : Finset Position) \ assigned).card =
      Fintype.card Position + quota
    rw [Finset.card_union_of_disjoint disjoint, size,
      Finset.card_sdiff_of_subset (Finset.subset_univ assigned), Finset.card_univ]
    have bound := Finset.card_le_univ assigned
    omega

end FormalProof4FHE.HasteBoots.ColumnSampling
