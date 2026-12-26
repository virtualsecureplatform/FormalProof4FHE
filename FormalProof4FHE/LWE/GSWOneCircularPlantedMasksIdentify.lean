import FormalProof4FHE.LWE.GSWOneCircularPlantedMasksTranslate

/-! # Averaging over the original rows and the small component -/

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
local notation "m" => count (atRoot k) + count (atRoot k)

open LeftoverHash (binarySubsetSum)
variable (π : Split k)

local notation "T" => Mask k
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)

section

open Mini.Remix.Roll.Wet (supported)
theorem average_bound {X : Type} [Fintype X] (P : ProbComp X) {f g : X → ℝ} {r : ℝ}
    (h : ∀ x ∈ support P, |f x - g x| ≤ r) :
    |expectation P f - expectation P g| ≤ r := by
  rw [← SquaredBias.expectation_sub,abs_le]
  exact ⟨(expectation_const P (-r)).symm.le.trans
    (supported P fun x hx ↦ (abs_le.mp (h x hx)).1),
    (supported P fun x hx ↦ (abs_le.mp (h x hx)).2).trans_eq (expectation_const P _)⟩

theorem uniform_bound {X : Type} [Fintype X] [Nonempty X] {f g : X → ℝ} {r : ℝ}
    (h : ∀ x, |f x - g x| ≤ r) :
    |(𝔼 x, f x) - 𝔼 x, g x| ≤ r := by
  rw [← Finset.expect_sub_distrib,abs_le]
  exact ⟨Finset.le_expect Finset.univ_nonempty fun x _ ↦ (abs_le.mp (h x)).1,
    Finset.expect_le Finset.univ_nonempty fun x _ ↦ (abs_le.mp (h x)).2⟩

def drawPair (hk : atRoot k ≤ k) : ProbComp (T × T) := do
  let c ← $ᵗ Low k
  let h ← $ᵗ Subsets k
  let H ← $ᵗ Base k
  let C ← $ᵗ Projection k
  let E ← matrixErrorSampler N (m) (narrow (atRoot k))
  return (clean k hk h H C,smallPart k h c E)

theorem small_support (hk : atRoot k ≤ k) (X : T × T) (hx : X ∈ support (drawPair k hk)) :
    Bounded k X.2 (smallBound k) := by
  simp only [drawPair,support_bind,Set.mem_iUnion,support_pure,Set.mem_singleton_iff] at hx
  obtain ⟨c,_,h,_,H,_,C,_,E,he,rfl⟩ := hx
  exact small_bound k hk h c E he

theorem mask_model (hk : atRoot k ≤ k) (F : T → Bool) :
    model k hk (fun _ X ↦ F X.1) =
      expectation (drawPair k hk) (fun X ↦ flag (F (X.1+X.2) = true)) := by
  simp only [model,benchmark,HelperEntropy.ideal,PartialSearch.event,Amplify.pure_flag,expectation_const,
    drawPair,Span.bind_E,expectation_pure,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,expand_split k hk]

theorem mask_score (F : T → Bool) :
    score (fresh k) (fun _ X ↦ F X.1) = 𝔼 A, flag (F A = true) := by
  simp only [score_eq,expectation_const,Finset.expect_const Finset.univ_nonempty]

theorem masks (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : atRoot i ≤ i) (F : Mask i → Bool),
        Builds (signals i) {fun X ↦ F X.1} (P.eval i) →
        |(𝔼 A, flag (F A = true)) -
          expectation (drawPair i hk) (fun X ↦ flag (F (X.1+X.2) = true))| ≤ ε i := by
  obtain ⟨ε,he,hh⟩ := compare_both hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [hh] with i hi
  intro hk F hf
  rw [← mask_score,← mask_model]
  exact hi hk _ (fun _ ↦ hf)

end

/-! ## Comparing the two ways to change the mask and body -/

section

variable (G : HelperEntropy.Observation k → Bool) (s : Bits (dimension k))
noncomputable def value (A B : T) :=
  expectation (blur k) fun Z ↦ expectation Noise fun e ↦
    flag (G (A+Z,binaryEmbed s ᵥ* B+e) = true)

theorem shift_mask (A B Z : T) (hz : Bounded k Z (drift k)) :
    |value k G s (A+Z) B - value k G s A B| ≤ (N:ℝ) * fee k := by
  have ht := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (mask_flood k A Z hz (fun X ↦ Noise >>= fun e ↦ pure (G (X,binaryEmbed s ᵥ* B+e))))
  simpa only [value,PartialSearch.event,Amplify.pure_flag] using ht

theorem shift_body (A B Z : T) (hz : Bounded k Z (drift k)) :
    |value k G s A (B+Z) - value k G s A B| ≤ fee k := by
  apply average_bound
  intro Y _
  have ht := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (body_flood k s (binaryEmbed s ᵥ* B) Z (fun i j ↦ (hz i j).trans (Nat.le_add_right _ _))
      (fun b ↦ pure (G (A+Y,b))))
  simpa only [PartialSearch.event,Amplify.pure_flag,vecMul_add] using ht

noncomputable def margin (j : ℕ) :=
  fee j + (dimension j : ℝ) * fee j + (dimension j : ℝ) * fee j

theorem margin_small : negligible (fun j ↦ ENNReal.ofReal (margin j)) :=
  negligible_ofReal_add (negligible_ofReal_add fee_small scaled_small) scaled_small

theorem compare_plant (x y : PairHalf k) (A Z : T) (hz : Bounded k Z (smallBound k)) :
    let P := plant k π x y
    |value k G s (P (A + Z)) (P (A + Z)) - value k G s (P A + Z) (P A)| ≤ margin k := by
  dsimp only
  rw [plant_add]
  have hm : Bounded k Z (drift k) :=
    fun i j ↦ (hz i j).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hp := plant_bound k π Z x y _ hz
  let P := plant k π x y
  have ht := shift_body k G s (P A + P Z) (P A) (P Z) hp
  have hu := shift_mask k G s (P A) (P A) (P Z) hp
  have hv := shift_mask k G s (P A) (P A) Z hm
  rw [abs_sub_comm] at hv
  exact (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans (add_le_add ht hu)) hv)

end

/-! ## Uniform masks and two prescribed rows -/

section

variable (x y : PairHalf k) (f : Guess k)
noncomputable def joint (A B : T) :=
  value k (checkAll k π x y f) (assemble k π x) A B

abbrev Probe (j : ℕ) := PairHalf j → PairHalf j → HelperEntropy.Observation j → Bool

def FitsProbe (j : ℕ) (F : Probe j) (a : ℕ) := ∀ u v, Builds (signals j) {F u v} a

def answers (a b : PairHalf k) := checkAll k π a b f

variable (F : Probe k)

noncomputable def onMask (A : T) :=
  let P := plant k π x y A
  value k (F x y) (assemble k π x) P P

theorem onMask_eq (A : T) : onMask k π x y F A =
    expectation (blur k) (fun Z ↦ expectation Noise (fun e ↦
      flag (F x y (prepare k π x y Z e A) = true))) := rfl

noncomputable def probeScore :=
  𝔼 a, 𝔼 b, 𝔼 A, onMask k π a b F A

noncomputable def realScore := probeScore k π (answers k π f)

noncomputable def structured (hk : atRoot k ≤ k) :=
  𝔼 a, 𝔼 b, expectation (drawPair k hk) (fun X ↦ onMask k π a b F (X.1 + X.2))

noncomputable def paired (hk : atRoot k ≤ k) :=
  𝔼 a, 𝔼 b, expectation (drawPair k hk) (fun X ↦
    let P := plant k π a b X.1
    joint k π a b f (P + X.2) P)

theorem paired_gap (hk : atRoot k ≤ k) :
    |structured k π (answers k π f) hk - paired k π f hk| ≤ margin k := by
  apply uniform_bound
  intro a
  apply uniform_bound
  intro b
  apply average_bound
  intro X hx
  exact compare_plant k π _ _ a b X.1 X.2 (small_support k hk X hx)

theorem real_gap (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : atRoot i ≤ i) (S : Split i) (g : Probe i),
        FitsProbe i g (P.eval i) →
        |probeScore i S g - structured i S g hk| ≤ ε i := by
  obtain ⟨ε,he,hh⟩ := masks hl (prepareCost P)
  refine ⟨ε,he,?_⟩
  filter_upwards [hh] with i hi
  intro hk S g hg
  apply uniform_bound
  intro a
  apply uniform_bound
  intro b
  simp only [onMask_eq]
  rw [← HelperEntropy.exchange,Amplify.swapE (drawPair i hk)]
  apply average_bound
  intro Z _
  rw [← HelperEntropy.exchange,Amplify.swapE (drawPair i hk)]
  apply average_bound
  intro e _
  exact hi hk (fun A ↦ g a b (prepare i S a b Z e A))
    (prepare_gates i S a b P (g a b) (hg a b) Z e)

end

/-! ## Identifying the shared observations in the two samplers -/

section

variable (x y : PairHalf k) (f : Guess k) (hk : atRoot k ≤ k)
theorem common_score (Z : T) (A : Context k) (C : Projection k) :
    let C' := plantedRows k π C x y
    let X := A C' (binaryEmbed (assemble k π x) ᵥ* C')
    allAnswers k π (HelperEntropy.recover k (translated k f Z)) A C' x y =
      flag (checkAll k π x y f (X.1+Z,X.2) = true) := by
  dsimp only
  rw [planted_common,check_flag]
  simp only [baseBatch,full,← translate_recover]

theorem context_score (Z : T) :
    expectation (drawContext k hk) (fun A ↦ 𝔼 C,
      allAnswers k π (HelperEntropy.recover k (translated k f Z)) A
        (plantedRows k π C x y) x y) =
    expectation (drawPair k hk) (fun B ↦
      let P := plant k π x y B.1
      expectation Noise fun e ↦ flag (checkAll k π x y f
        (P+B.2+Z,binaryEmbed (assemble k π x) ᵥ* P+e) = true)) := by
  simp only [common_score,drawContext,drawPair,Span.bind_E,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    HelperEntropy.exchange,expand_split k hk,← clean_body k hk,clean_plant]

theorem translated_score (Z : T) :
    plantedScore k π (translated k f Z) =
    𝔼 a, 𝔼 b, expectation (drawPair k hk) (fun B ↦
      let P := plant k π a b B.1
      expectation Noise fun e ↦ flag (checkAll k π a b f
        (P+B.2+Z,binaryEmbed (assemble k π a) ᵥ* P+e) = true)) := by
  rw [plantedScore,dite_eq_left hk]
  unfold plantedAverage
  rw [HelperEntropy.exchange]
  apply Finset.expect_congr rfl
  intro a _
  rw [HelperEntropy.exchange]
  exact Finset.expect_congr rfl fun b _ ↦ context_score k π a b f hk Z

theorem paired_eq : blurred k π f = paired k π f hk := by
  unfold blurred paired
  simp only [translated_score k π f hk]
  rw [HelperEntropy.exchange]
  apply Finset.expect_congr rfl
  intro a _
  rw [HelperEntropy.exchange]
  apply Finset.expect_congr rfl
  intro b _
  rw [Amplify.swapE]
  rfl

theorem real_blurred_gap (hl : Hard dimension) (S : ∀ j, Split j) (P : Polynomial ℕ)
    (g : ∀ j, Guess j) (hg : FitsGuess P g) :
    negligible (fun j ↦ ENNReal.ofReal |realScore j (S j) (g j) - blurred j (S j) (g j)|) := by
  obtain ⟨ε,he,h⟩ := real_gap hl (allCost P)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he margin_small)
  filter_upwards [smaller,h] with i hi hm
  apply ENNReal.ofReal_le_ofReal
  rw [paired_eq _ _ _ hi]
  have hb : FitsProbe i (answers i (S i) (g i)) ((allCost P).eval i) :=
    fun a b ↦ check_gates _ _ a b _ P (hg i)
  exact (abs_sub_le _ _ _).trans
    (add_le_add (hm hi (S i) _ hb) (paired_gap _ _ _ hi))

/-- No hidden short-modulus matrix is used in the right-hand experiment.
The mask has two prescribed rows before the independent perturbation. -/
theorem circular_iff_planted_masks (hl : Hard dimension) (S : ∀ j, Split j) :
    Circular ↔ ∀ (P : Polynomial ℕ) (g : ∀ j, Guess j), FitsGuess P g →
      negligible (fun j ↦ ENNReal.ofReal (realScore j (S j) (g j))) := by
  rw [circular_iff_blurred hl S]
  constructor
  · intro h P g hg
    refine negligible_of_le ?_ (negligible_ofReal_add (h P g hg) (real_blurred_gap hl S P g hg))
    intro j
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))
  intro h P g hg
  refine negligible_of_le ?_ (negligible_ofReal_add (h P g hg) (real_blurred_gap hl S P g hg))
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [abs_sub_comm]
  exact sub_le_iff_le_add'.mp (le_abs_self _)

end

end FormalProof4FHE.LWE.GSWOneCircular.PlantedMasks
