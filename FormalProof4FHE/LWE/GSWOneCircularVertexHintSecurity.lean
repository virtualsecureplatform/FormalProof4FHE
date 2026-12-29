import FormalProof4FHE.LWE.GSWOneCircularVertexHintOrbit

/-! # Full resampling and a single random vertex challenge -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VertexHint
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalTriangle (observer)

open HintBatches (SmallAt gap)

section
local notation "regular" => OuterLWE.Secure FreeSet.index FreeSet.aux
local notation "Both" i:arg => Bits (Nat.choose (aux i) 2) → Table i → Table i → ProbComp Bool

open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "selected" i:arg F:arg => PairSyndrome.read i (observer i F)

def Protects (adv : ∀ i, (Both i) → ℝ) :=
  ∀ P : Polynomial ℕ, ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ D : Both i, SmallAt i D (P.eval i) → adv i D ≤ δ i

theorem single_iff (hl : regular) : Protects gap ↔ Protects jump := by
  constructor
  · intro hs P
    obtain ⟨δ,hd,hp⟩ := hs P
    refine ⟨_,negligible_ofReal_add hd hd,?_⟩
    filter_upwards [hp,FreeSet.ready] with i hi hr
    have hv : 0 < aux i := by
      have hu := hr.2.1
      unfold aux width scale
      positivity
    exact ⟨add_nonneg hi.1 hi.1,fun _ hf ↦ reverse i hv (fun x ↦ hi.2 _ (small i x hf))⟩
  intro hs P
  obtain ⟨δ,hd,hp⟩ := hs P
  obtain ⟨ε,h₀,he,hc⟩ := OuterLWE.uniform_cost FreeSet.index aux hl (FirstMask.budget P)
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add he he) (scaled (size^2) hd),?_⟩
  filter_upwards [hp] with i hi
  have hd' := hi.1
  have he' := h₀ i
  refine ⟨by positivity,fun D hf ↦ ?_⟩
  have h := (abs_le.mp (close i (P := P) hf (hc i))).2
  apply (sub_le_iff_le_add.mp h).trans
  refine add_le_add le_rfl ((mixing i hi.1 (fun x ↦ hi.2 _ (small i x hf))).trans ?_)
  rw [Polynomial.eval_pow,size_eq,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (IntervalTriangle.room i)) _) hi.1

def Near (F : Observers) :=
  negligible (fun i ↦ ENNReal.ofReal (resample i (selected i (F i))))

theorem full_iff (hl : regular) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P → Near F := by
  rw [PairSyndrome.full_iff hl]
  refine forall_congr' fun P ↦ forall_congr' fun F ↦ imp_congr_right fun hf ↦ ?_
  obtain ⟨δ,_,hd,hc⟩ := OuterLWE.uniform_cost FreeSet.index aux hl
    (FirstMask.budget (NativeTriangle.budget P))
  refine ActiveSet.negligible_iff (negligible_ofReal_add hd hd) (Eventually.of_forall fun i ↦ ?_)
  exact close i (P := NativeTriangle.budget P)
    (HintBatches.wire i (IntervalTriangle.efficient i P _ (hf i))) (hc i)

theorem sufficient (hl : regular) (hs : Protects jump) : Full := by
  apply (PairSyndrome.full_iff hl).mpr
  intro P F hf
  obtain ⟨δ,hd,hp⟩ := (single_iff hl).mpr hs (NativeTriangle.budget P)
  refine negligible_of_eventuallyLE ?_ hd
  filter_upwards [hp] with i hi
  exact ENNReal.ofReal_le_ofReal (hi.2 _ (HintBatches.wire i
    (IntervalTriangle.efficient i P _ (hf i))))

end

end FormalProof4FHE.LWE.GSWOneCircular.VertexHint
