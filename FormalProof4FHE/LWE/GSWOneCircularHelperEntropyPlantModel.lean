import FormalProof4FHE.LWE.GSWOneCircularHelperEntropyPlant

/-! # From two row choices to a bound for any success predicate -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "U" => ZMod (padding k)
local notation "m" => count (atRoot k) + count (atRoot k)

open LeftoverHash (binarySubsetSum)
variable (π : Split k)

section

abbrev Payoff (j : ℕ) := Projection j → PairHalf j → PairHalf j → ℝ
variable (F : Payoff k)

noncomputable def plantedAverage :=
  𝔼 x, 𝔼 y, 𝔼 C, F (plantedRows k π C x y) x y

noncomputable def matchedAverage :=
  𝔼 C, resample (labels k π C) (F C)

theorem planted_weight (hz : ∀ C x y, ¬ different k x y → F C x y = 0) :
    (𝔼 C, weighted (labels k π C) (F C)) = plantedAverage k π F := by
  unfold weighted plantedAverage
  simp only [Finset.mul_expect]
  rw [front]
  refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_congr rfl fun y _ ↦ ?_
  rw [← Finset.mul_expect]
  by_cases hd : different k x y
  · exact planted_mean k π x y hd (fun C ↦ F C x y)
  simp [fun C ↦ hz C x y hd]

theorem planted_lower (hz : ∀ C x y, ¬ different k x y → F C x y = 0)
    (hf : ∀ C x y, F C x y ∈ Set.Icc (0:ℝ) 1) :
    (matchedAverage k π F)^2 ≤ plantedAverage k π F := by
  rw [← planted_weight k π F hz]
  exact (square_mean Finset.univ_nonempty _).trans (Finset.expect_le_expect fun C _ ↦
    weighted_square _ _ (hf C))

theorem planted_upper (hz : ∀ C x y, ¬ different k x y → F C x y = 0)
    (hf : ∀ C x y, F C x y ∈ Set.Icc (0:ℝ) 1) :
    plantedAverage k π F ≤ 2 * ((repeatLoss k + repeatLoss k) + matchedAverage k π F) := by
  let B : Payoff k := fun C x y ↦ repeated k x y + F C x y
  let T : Payoff k := fun C x y ↦ 1 - B C x y
  have ht : ∀ C x y, ¬ different k x y → T C x y = 0 := by
    intro C x y h
    simp [T,B,repeated,flag,h,hz C x y h]
  have hb (C x y) : B C x y ∈ Set.Icc (0:ℝ) 1 := by
    by_cases hd : different k x y
    · simpa [B,repeated,flag,hd] using hf C x y
    simp [B,repeated,flag,hd,hz C x y hd]
  have hw := Finset.expect_le_expect (s := Finset.univ) fun C _ ↦
    weighted_complement (labels k π C) (B C) (hb C)
  change (𝔼 _ : Projection k, (1:ℝ)) ≤ 𝔼 C, (weighted (labels k π C) (T C) +
    2 * resample (labels k π C) (B C)) at hw
  rw [Finset.expect_const Finset.univ_nonempty,Finset.expect_add_distrib,
    planted_weight k π T ht,← Finset.mul_expect] at hw
  have hd : (𝔼 C, resample (labels k π C) (B C)) ≤
      repeatLoss k + repeatLoss k + matchedAverage k π F := by
    simp only [B,resample_add,Finset.expect_add_distrib,matchedAverage]
    exact add_le_add (Finset.expect_le Finset.univ_nonempty fun C _ ↦ repetition k π C) le_rfl
  have he : plantedAverage k π F + plantedAverage k π T ≤ 1 := by
    simp only [plantedAverage,← Finset.expect_add_distrib]
    refine Finset.expect_le Finset.univ_nonempty fun x _ ↦
      Finset.expect_le Finset.univ_nonempty fun y _ ↦
      Finset.expect_le Finset.univ_nonempty fun C _ ↦ ?_
    have hn : 0 ≤ repeated k x y := by unfold repeated flag; split <;> norm_num
    simp only [T,B]
    linarith only [hn]
  linarith only [hw,hd,he]

end

/-! ## Shared coins for the two planted rows -/

section

abbrev Context (j : ℕ) := Projection j → Image j → Observation j

def drawContext (hk : atRoot k ≤ k) : ProbComp (Context k) := do
  let c ← $ᵗ Matrix (Fin N) (Fin M) U
  let h ← $ᵗ Recycle.Coins (m) M
  let H ← $ᵗ Base k
  let E ← matrixErrorSampler N (m) (narrow (atRoot k))
  let e ← ProbComp.sampleIID M (fresh k)
  return fun C z ↦ (expand (modulus k) c h (C * H + E),
    compressed (modulus_split k hk) h H z + e)

theorem context_eq (hk : atRoot k ≤ k) (F : Environment k → ℝ) :
    expectation (environment k hk) F =
    expectation (drawContext k hk) (fun A ↦ 𝔼 C, F (C,A C)) := by
  simp only [environment,drawContext,Span.bind_E,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    HelperEntropy.exchange]

variable (F : Test k) (A : Context k)

noncomputable def allAnswers : Payoff k := fun C x y ↦
  full (succeeds k π F (C,A C)) Eq Eq x.1 y.1 x.2 y.2

theorem answers_zero (C : Projection k) (x y : PairHalf k) (h : ¬different k x y) :
    allAnswers k π F A C x y = 0 := by
  simp only [allAnswers,full,flag]
  exact ite_eq_right (fun t ↦ h t.2.2.2.2)

theorem answers_range (C : Projection k) (x y : PairHalf k) :
    allAnswers k π F A C x y ∈ Set.Icc (0:ℝ) 1 := by
  unfold allAnswers full flag
  split <;> simp

theorem four_as_matched (hk : atRoot k ≤ k) (f : Guess k) :
    fourScore k π (fun _ ↦ Eq) (fun _ ↦ Eq) f =
    expectation (drawContext k hk)
      (fun B ↦ matchedAverage k π (allAnswers k π (recover k f) B)) := by
  rw [fourScore,dite_eq_left hk,context_eq]
  simp only [matchedAverage,product_grid,allAnswers,fourAt]

/-- The result is scored only when the two independent block pairs
differ in both blocks. It checks four answers on the same base batch. -/
noncomputable def plantedScore (f : Guess k) :=
  if hk : atRoot k ≤ k then
    expectation (drawContext k hk) (fun B ↦ plantedAverage k π (allAnswers k π (recover k f) B))
  else 0

theorem planted_score_lower (f : Guess k) (hk : atRoot k ≤ k) :
    (fourScore k π (fun _ ↦ Eq) (fun _ ↦ Eq) f)^2 ≤ plantedScore k π f := by
  rw [four_as_matched k π hk,plantedScore,dite_eq_left hk]
  refine (mean_square _ _).trans (Span.mono_E _ fun B ↦ ?_)
  exact planted_lower _ _ _ (answers_zero k π (recover k f) B) (answers_range _ _ _ _)

theorem planted_score_upper (f : Guess k) (hk : atRoot k ≤ k) :
    plantedScore k π f ≤
      2 * ((repeatLoss k + repeatLoss k) + fourScore k π (fun _ ↦ Eq) (fun _ ↦ Eq) f) := by
  rw [four_as_matched k π hk,plantedScore,dite_eq_left hk]
  have hh := Span.mono_E (drawContext k hk) fun B ↦
    planted_upper k π _ (answers_zero k π (recover k f) B) (answers_range _ _ _ _)
  rw [expectation_const_mul,expectation_add,expectation_const] at hh
  exact hh

theorem planted_common (x y : PairHalf k) (C : Projection k) :
    let T := plantedRows k π C x y
    let B := baseBatch k (T,A T) (assemble k π x)
    allAnswers k π F A T x y =
      full (fun u v ↦ F (assemble k π (u,v)) B = true) Eq Eq x.1 y.1 x.2 y.2 := by
  let T := plantedRows k π C x y
  have h : labels k π T x = labels k π T y := planted_labels k π C x y
  have ha : firstImage k π T x.1 = firstImage k π T y.1 := congrArg Prod.fst h
  have hb : secondImage k π T x.2 = secondImage k π T y.2 := congrArg Prod.snd h
  change full (succeeds k π F (T,A T)) Eq Eq x.1 y.1 x.2 y.2 = _
  unfold full succeeds
  rw [← common k π (T,A T) ha (rfl : secondImage k π T x.2 = _),
    ← common k π (T,A T) (rfl : firstImage k π T x.1 = _) hb,
    ← common k π (T,A T) ha hb]

theorem four_nonneg (f : Guess k) :
    0 ≤ fourScore k π (fun _ ↦ Eq) (fun _ ↦ Eq) f := by
  unfold fourScore
  split
  · refine (expectation_const _ 0).symm.le.trans (Span.mono_E _ fun a ↦ ?_)
    unfold fourAt grid resample
    iterate 4
      apply Finset.expect_nonneg
      intro _ _
    unfold full flag
    split <;> norm_num
  exact le_rfl

theorem circular_iff_planted (hl : Hard dimension) (S : ∀ j, Split j) :
    Circular ↔ ∀ (B : Polynomial ℕ) (f : ∀ j, Guess j),
      (∀ j i, Builds (StoredParity.Circuit.wires j) {fun x ↦ f j x i} (B.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (plantedScore j (S j) (f j))) := by
  rw [circular_iff_distinct hl S]
  constructor
  · intro h B f hf
    have he := negligible_ofReal_add (negligible_ofReal_add repeat_small repeat_small) (h B f hf)
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he he)
    filter_upwards [smaller] with j hj
    apply ENNReal.ofReal_le_ofReal
    rw [← two_mul]
    exact planted_score_upper j (S j) _ hj
  intro h B f hf
  apply SearchFiber.decay_of_square _ (fun j ↦ four_nonneg j (S j) _)
  refine negligible_of_eventuallyLE ?_ (h B f hf)
  filter_upwards [smaller] with j hj
  exact ENNReal.ofReal_le_ofReal (planted_score_lower j _ _ hj)

end

end FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
