import FormalProof4FHE.LWE.GSWOneCircularHintRankTables

/-! # Security for low average rank and approximate low rank -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintRank
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Sketch (accept)
open IntervalTriangle (observer)

open HintBatches (SmallAt Covers gap)
open PrecisionBudget (span)

open Module Submodule

/-! ## Security under an average rank bound and its approximate form -/

section
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux
local notation "Both" i:arg => Bits (Nat.choose (aux i) 2) → Table i → Table i → ProbComp Bool

theorem secure (hl : regular) (P Q : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, ∀ D : Both i, SmallAt i D (P.eval i) →
        averageRank i D ≤ Q.eval i → gap i D ≤ δ i := by
  obtain ⟨δ,h₀,hd,hc⟩ := OuterLWE.uniform_cost FreeSet.index aux hl (FirstMask.budget P)
  refine ⟨_,negligible_ofReal_add (scaled Q hd) hd,fun i D hf hr ↦ ?_⟩
  exact (HintBatches.bound i D).trans
    (add_le_add ((exact_bound i (P := P) hf (hc i)).trans
      (mul_le_mul_of_nonneg_right hr (h₀ i))) (HintBatches.random_bound i (P := P) hf (hc i)))

theorem approx_secure (hl : regular) (P Q : Polynomial ℕ) {ε η : ℕ → ℝ}
    (h₀ : ∀ i, 0 ≤ ε i)
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (ht : negligible (fun i ↦ ENNReal.ofReal (η i))) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, ∀ D : Both i, SmallAt i D (P.eval i) →
        Approximates i D (Q.eval i : ℕ) (ε i) (η i) → gap i D ≤ δ i := by
  obtain ⟨δ,hδ,hd,hc⟩ := OuterLWE.uniform_cost FreeSet.index aux hl (FirstMask.budget P)
  refine ⟨_,negligible_ofReal_add
    (negligible_ofReal_add ht (scaled Q (negligible_ofReal_add hd he))) hd,fun i D hf ha ↦ ?_⟩
  exact (HintBatches.bound i D).trans (add_le_add
    (approx_bound i (P := P) hf (hc i) ha (add_nonneg (hδ i) (h₀ i)))
    (HintBatches.random_bound i (P := P) hf (hc i)))

theorem compiled (hl : regular) (P Q : Polynomial ℕ) (F : Observers) (hf : Small F P)
    (hr : ∀ᶠ i in atTop, averageRank i (PairSyndrome.read i (observer i (F i))) ≤ Q.eval i) :
    DigitSlice.Secure noise F := by
  apply (PairSyndrome.compiled hl P F hf).mpr
  obtain ⟨δ,hd,hp⟩ := secure hl (NativeTriangle.budget P) Q
  refine negligible_of_eventuallyLE ?_ hd
  filter_upwards [hr] with i hi
  exact ENNReal.ofReal_le_ofReal (hp i _ (HintBatches.wire i
    (IntervalTriangle.efficient i P _ (hf i))) hi)

end

/-! ## Allowing high variation of the reader within a small span -/

section
variable (k : ℕ)
local notation "Z" => IntervalOrdinary.correction k
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux
local notation "Both" => Bits (Nat.choose (aux k) 2) → Table k → Table k → ProbComp Bool
local notation "Scores" => Table k → Table k → ℝ

/-- Only the final joint test needs a circuit. The spanning functions
can be arbitrary real functions and can vary with the auxiliary bits. -/
def Spanned (D : Both) (b : ℕ) :=
  ∀ t, ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι ≤ b ∧
    ∃ Z' : ι → Scores, ∀ x, response k D t x ∈ Submodule.span ℝ (Set.range Z')

theorem includes {D : Both} {b : ℕ} (h : Covers k D b) : Spanned k D b := by
  intro t
  obtain ⟨ι,_,hc,z,g,hg⟩ := h t
  refine ⟨ι,inferInstance,hc,fun j X Y ↦ accept (D (g j) X Y),fun x ↦
    Submodule.subset_span ⟨z x,?_⟩⟩
  unfold response
  rw [hg]

theorem average_le {D : Both} {b : ℕ} (h : Spanned k D b) : averageRank k D ≤ b := by
  refine Finset.expect_le Finset.univ_nonempty fun t _ ↦ ?_
  obtain ⟨ι,_,hc,Z',hs⟩ := h t
  exact Nat.cast_le.mpr ((test_rank k D t).trans ((expanded _ Z' hs).trans hc))

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux
local notation "Both" i:arg => Bits (Nat.choose (aux i) 2) → Table i → Table i → ProbComp Bool

theorem functions (hl : regular) (P Q : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i, ∀ D : Both i, SmallAt i D (P.eval i) →
        Spanned i D (Q.eval i) → gap i D ≤ δ i := by
  obtain ⟨δ,hd,hp⟩ := secure hl P Q
  exact ⟨δ,hd,fun i D hf hs ↦ hp i D hf (average_le i hs)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.HintRank
