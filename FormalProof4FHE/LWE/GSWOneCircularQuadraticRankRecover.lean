import FormalProof4FHE.LWE.GSWOneCircularQuadraticEnergyReference

/-! # A rank criterion using only the observer on linked gadget shifts -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QuadraticRank
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

open DifferencePrice (total)
open QuadraticSpace (embed square cross freshAt average)
open QuadraticEnergy (centered activeRank)
open ResponseEnergy (rate)
open ResponseRank (translates)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Centering on the doubled shift group does not increase translation rank -/

section

variable {I X Y : Type} [Fintype X] [Fintype Y]

theorem via_change (F : I → X → ℝ) (V W : Y → ProbComp X) :
    (Matrix.of fun i y ↦ expectation (V y) (F i) - expectation (W y) (F i)).rank ≤
      (Matrix.of F).rank := by
  let J := Matrix.of fun x y ↦ Pr[= x | V y].toReal - Pr[= x | W y].toReal
  have he : (Matrix.of fun i y ↦ expectation (V y) (F i) - expectation (W y) (F i)) =
      Matrix.of F * J := by
    ext i y
    rw [of_apply,expectation,expectation,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [of_apply,J]
    ring
  rw [he]
  exact Matrix.rank_mul_le_left _ _

end

section

variable {G : Type} [AddCommGroup G] [Fintype G] [SampleableType G]

theorem center_le (f : G → ℝ) : (translates (centered f)).rank ≤ (translates f).rank := by
  let V := fun y : G ↦ (pure y : ProbComp G)
  let W := fun y : G ↦ (fun t : G ↦ y+(t+t)) <$> ($ᵗ G)
  have he : translates (centered f) = Matrix.of fun i y ↦
      expectation (V y) (translates f i) - expectation (W y) (translates f i) := by
    ext i y
    simp only [V,W,map_eq_bind_pure_comp,Function.comp_def,SquaredBias.expectation_bind_nested,
      expectation_pure,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
      translates,of_apply,centered,sub_add_eq_add_sub]
  rw [he]
  exact via_change (translates f) V W

end

/-! ## Rank measured on the original test along the linked gadget shifts -/

section

variable (k : ℕ)
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Slot" => Matrix (Fin (dimension k)) (Fin (dimension k)) (ZMod (modulus k))
local notation "offer" => ViewObserver k
local notation "Adv" i:arg D:arg => advantage (native i) (dimension i) (publicSamples i) (fresh i) D

/-- The rows translate one full stored-view test in the linked high gadget levels. -/
noncomputable def shifted (d : offer) (A : Mask) (x : Slot) (y : Body) :=
  rate k d A (y-embed k x)

noncomputable def meanRank (d : offer) := 𝔼 A, ((Matrix.of (shifted k d A)).rank:ℝ)

theorem sample_le (d : offer) (A : Mask) :
    (translates (average k d A)).rank ≤ (Matrix.of (shifted k d A)).rank := by
  let draw := fun y ↦ ResponseRank.shifted k A (embed k y)
  have he : translates (average k d A) =
      Matrix.of fun i y ↦ expectation (draw y) (shifted k d A i) := by
    ext i y
    simp only [translates,of_apply,QuadraticSpace.ordinary,ResponseEnergy.average,
      ResponseEnergy.point,draw,ResponseRank.shifted,SquaredBias.expectation_bind_nested,
      expectation_pure,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
      shifted,map_sub,add_sub_assoc]
  rw [he]
  exact OrdinaryRank.compose_rank _ _

theorem rank_le (d : offer) : activeRank k d ≤ meanRank k d :=
  Finset.expect_le_expect fun A _ ↦ Nat.cast_le.mpr
    ((center_le (average k d A)).trans (sample_le k d A))

theorem full_le (d : offer) : meanRank k d ≤ ResponseRank.meanRank k d := by
  refine Finset.expect_le_expect fun A _ ↦ Nat.cast_le.mpr ?_
  exact Matrix.rank_submatrix_le (translates (rate k d A)) (embed k) id

theorem original (hl : Hard dimension) (P B : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (hr : ∀ᶠ i in atTop, meanRank i (d i) ≤ ((B.eval i:ℕ):ℝ)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (d i))) := by
  apply QuadraticEnergy.active hl P B d hd
  filter_upwards [hr] with i hi
  exact (rank_le i (d i)).trans hi

/-- The factors can depend arbitrarily on the full mask. -/
def Separated (d : offer) (A : Mask) (r : ℕ) :=
  ∃ (p : (Slot) → Fin r → ℝ) (q : Fin r → (Body) → ℝ),
    ∀ x y, shifted k d A x y = ∑ i, p x i * q i y

theorem factor (d : offer) (A : Mask) {r : ℕ} (h : Separated k d A r) :
    (Matrix.of (shifted k d A)).rank ≤ r := by
  obtain ⟨p,q,h⟩ := h
  have he : Matrix.of (shifted k d A) = Matrix.of p * Matrix.of q := by
    ext i j
    exact h i j
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans (Fintype.card_fin r).le)

theorem separated (hl : Hard dimension) (P B : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (hr : ∀ᶠ i in atTop, ∀ A, Separated i (d i) A (B.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (d i))) := by
  apply original hl P B d hd
  filter_upwards [hr] with i hi
  exact Finset.expect_le Finset.univ_nonempty fun A _ ↦ Nat.cast_le.mpr (factor i (d i) A (hi A))

end

end FormalProof4FHE.LWE.GSWOneCircular.QuadraticRank
