import FormalProof4FHE.LWE.GSWOneCircularPlantedMasksSparse
import FormalProof4FHE.LWE.GSWOneCircularPlantedMasksIdentify

/-! # Moving all mask noise to the two prescribed rows -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PlantedMasks
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)
local notation "N" => dimension k

open LeftoverHash (binarySubsetSum)
variable (π : Split k)

local notation "T" => Mask k
local notation "Obs" => HelperEntropy.Observation k
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)

section

variable (x y : PairHalf k)
def residue (Z : T) := Z - plant k π x y Z

theorem reform (Z A : T) :
    plant k π x y (A+Z) + residue k π x y Z = plant k π x y A + Z := by
  rw [residue,plant_add]
  abel

theorem off_rows (h : different k x y) (Z : T) (i : Fin N)
    (hl : i ≠ π (.inl (differing h.1).val)) (hr : i ≠ π (.inr (differing h.2).val)) :
    residue k π x y Z i = 0 := by
  obtain ⟨i,rfl⟩ := π.surjective i
  change Z (π i) - reset k π (fun a ↦ Z a) x y (π i) = 0
  rw [reset,Equiv.symm_apply_apply,sub_eq_zero]
  cases i with
  | inl i =>
    simp only [Sum.elim_inl,force,dite_eq_left h.1]
    exact (force_away _ i (fun he ↦ hl (by rw [he])) (fun a ↦ Z (π (.inl a))) x.1 y.1).symm
  | inr i =>
    simp only [Sum.elim_inr,force,dite_eq_left h.2]
    exact (force_away _ i (fun he ↦ hr (by rw [he])) (fun a ↦ Z (π (.inr a))) x.2 y.2).symm

local notation "L" => GSWOneCircular.weight k

theorem residue_bound (Z : T) (hz : Bounded k Z L) :
    Bounded k (residue k π x y Z) ((N+2)*L) := by
  intro i j
  rw [residue,Matrix.sub_apply,Nat.succ_mul,add_comm]
  exact (TFHE.NoiseBounds.centeredRepr_sub_natAbs_le _ _).trans
    (Nat.add_le_add (hz i j) (plant_bound k π _ x y _ hz i j))

noncomputable def bodyFee (j : ℕ) :=
  Reduction.loss (count j) (wideRadius j) (retries j)
    (dimension j*((dimension j+1)*GSWOneCircular.weight j))

theorem bodyFee_small : negligible (fun j ↦ ENNReal.ofReal (bodyFee j)) := by
  apply GSWOneCircular.Mask.Transport.Flood.loss_negligible
    (fun j ↦ dimension j*((dimension j+1)*GSWOneCircular.weight j)) (size*(size+1))
  intro j
  rw [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,size_eq,← mul_assoc]
  exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_add_left _ _)

variable (G : HelperEntropy.Observation k → Bool)

noncomputable def twoRows (Z A : T) :=
  let P := plant k π x y A
  expectation Noise (fun e ↦
    flag (G (P+residue k π x y Z,binaryEmbed (assemble k π x) ᵥ* P+e) = true))

theorem move_rows (Z : T) (hz : Bounded k Z L) (A : T) :
    |twoRows k π x y G Z (A+Z) -
      expectation Noise (fun e ↦ flag (G (prepare k π x y Z e A) = true))| ≤ bodyFee k := by
  let s := assemble k π x
  let P := plant k π x y
  have h := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (Affine.Lossy.flood (wideRadius k) (retries k) _ (binaryEmbed s ᵥ* P A)
      (binaryEmbed s ᵥ* P Z) (inner_bound s (P Z) _ (plant_bound k π Z x y _ hz))
      (fun b ↦ pure (G (P A + Z,b))))
  simp only [twoRows,reform]
  simp only [plant_add,vecMul_add]
  simp only [PartialSearch.event,Amplify.pure_flag] at h
  exact h

end

/-! ## The experiment with noise on just two mask rows -/

section

variable (F : Probe k)
noncomputable def rowScore :=
  𝔼 x, 𝔼 y, expectation (blur k) fun Z ↦ 𝔼 A, twoRows k π x y (F x y) Z A

theorem row_gap : |rowScore k π F - probeScore k π F| ≤ bodyFee k := by
  apply uniform_bound
  intro x
  apply uniform_bound
  intro y
  simp only [onMask_eq]
  rw [← HelperEntropy.exchange]
  apply average_bound
  intro Z hz
  have ha := Fintype.expect_equiv (Equiv.addRight Z)
    (fun A ↦ twoRows k π x y (F x y) Z (A+Z)) (twoRows k π x y (F x y) Z)
    (fun _ ↦ rfl)
  rw [← ha]
  exact uniform_bound (move_rows k π x y (F x y) Z (blur_bound k Z hz))

theorem sparse_rows (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (S : Split i) (G : Probe i),
        FitsProbe i G (P.eval i) → Sparse i G → rowScore i S G ≤ ε i := by
  obtain ⟨ε,he,h⟩ := PlantedMasks.sparse hl P
  refine ⟨_,negligible_ofReal_add he bodyFee_small,?_⟩
  filter_upwards [h] with j hj
  intro S G hg hs
  exact (sub_le_iff_le_add'.mp (abs_le.mp (row_gap j S G)).2).trans
    (add_le_add_left (hj S G hg hs) _)

theorem circular_iff_rows (hl : Hard dimension) (S : ∀ j, Split j) :
    Circular ↔ ∀ (P : Polynomial ℕ) (g : ∀ j, Guess j), FitsGuess P g →
      negligible (fun j ↦ ENNReal.ofReal (rowScore j (S j) (answers j (S j) (g j)))) := by
  rw [circular_iff_planted_masks hl S]
  constructor
  · intro h P g hg
    refine negligible_of_le ?_ (negligible_ofReal_add (h P g hg) bodyFee_small)
    intro j
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp
      (abs_le.mp (row_gap j (S j) (answers j (S j) (g j)))).2)
  intro h P g hg
  refine negligible_of_le ?_ (negligible_ofReal_add (h P g hg) bodyFee_small)
  intro j
  have ht := row_gap j (S j) (answers j (S j) (g j))
  rw [abs_sub_comm] at ht
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (abs_le.mp ht).2)

end

/-! ## The second opening with advice about both openings -/

section

abbrev Predictor (j : ℕ) :=
  PairHalf j → PairHalf j → HelperEntropy.Observation j → Bits (dimension j)

def BitCost (j : ℕ) (g : Predictor j) (b : ℕ) :=
  ∀ x y i, Builds (signals j) {fun X ↦ g x y X i} b

def Few (j : ℕ) (g : Predictor j) :=
  ∀ x X, (Finset.univ.image (fun y ↦ g x y X)).card ≤ 2^capacity j

variable (g : Predictor k)

def correct : Probe k := fun x y X ↦ decide (g x y X = assemble k π y)

theorem correct_gates (P : Polynomial ℕ) (h : BitCost k g (P.eval k)) :
    FitsProbe k (correct k π g) ((size*(P+1+1)).eval k) := by
  intro x y
  let s := assemble k π y
  have he := IntervalCover.Circuit.Gates.Validation.every
    (fun i X ↦ g x y X i = s i)
    (fun i ↦ combine (h x y i) (.constant _ (s i)) (fun u v ↦ decide (u = v)))
  rw [Fintype.card_fin,add_zero] at he
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,size_eq]
  exact he

theorem fixed_count {α β : Type} [Fintype α] [DecidableEq β] (e : α ≃ β)
    (u : α → β) :
    (Finset.univ.filter (fun y ↦ decide (u y = e y) = true)).card ≤
      (Finset.univ.image u).card := by
  rw [← Finset.card_image_of_injective _ e.injective]
  apply Finset.card_le_card
  intro _ ht
  obtain ⟨t,hmem,rfl⟩ := Finset.mem_image.mp ht
  have hh := (Finset.mem_filter.mp hmem).2
  exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,of_decide_eq_true hh⟩

theorem correct_sparse (hg : Few k g) : Sparse k (correct k π g) := by
  intro x X
  exact (fixed_count (assemble k π) (fun y ↦ g x y X)).trans (hg x X)

/-- The observation and the first opening can be used without restriction.
For each proposed second opening there is a separate circuit. Its answer
can vary with the proposal within the indicated range. -/
theorem limited_answers (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (S : Split i) (G : Predictor i),
        BitCost i G (P.eval i) → Few i G → rowScore i S (correct i S G) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := sparse_rows hl (size*(P+1+1))
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with j hj
  intro S G hg hs
  exact hj S _ (correct_gates j S G P hg) (correct_sparse j S G hs)

theorem labels_few {J : Type} [Fintype J] (hj : Fintype.card J ≤ 2^capacity k)
    (label : PairHalf k → PairHalf k → Obs → J)
    (dec : PairHalf k → J → Obs → Bits N) :
    Few k (fun x y X ↦ dec x (label x y X) X) := by
  intro x X
  refine le_trans ?_ ((Finset.card_image_le (s := Finset.univ)
    (f := fun j ↦ dec x j X)).trans (le_trans (Finset.card_univ.le) hj))
  apply Finset.card_le_card
  intro _ ht
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ht
  exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩

/-- For advice fixed before the observation, no implementation of the
label is needed. Each first opening and label can choose its own circuits. -/
theorem hidden_with_advice (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (S : Split i) (J : Type) [Fintype J],
        Fintype.card J ≤ 2^capacity i →
        ∀ (a : PairHalf i → PairHalf i → J)
          (d : PairHalf i → J → HelperEntropy.Observation i → Bits (dimension i)),
          (∀ x j t, Builds (signals i) {fun X ↦ d x j X t} (P.eval i)) →
          rowScore i S (correct i S (fun x y ↦ d x (a x y))) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := limited_answers hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with j hj
  intro S J _ ht a d hd
  exact hj S _ (fun x y ↦ hd x (a x y)) (labels_few j ht (fun x y _ ↦ a x y) d)

end

end FormalProof4FHE.LWE.GSWOneCircular.PlantedMasks
