import FormalProof4FHE.LWE.GSWOneCircularWeightedEnergy

/-! # Transferring the uniform response bound to an independently copied correction -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.Transfer
open Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Retain (Bits Layout hidden)
open Extract.Internal (pad observer)
open Energy (centered cost power)

section Generic
variable {n h q d : ℕ} [NeZero q] (a : ℕ) (f : Bits h → Bits n)
local notation "S" => Bits h
local notation "V" => Vec q d
local notation "M" => Seed q n d

noncomputable def count (C : M) (z : V) : ℝ :=
  ∑ s, if hash a C (f s) = z then 1 else 0

theorem second (hf : Function.Injective f) :
    (𝔼 C : M, ∑ z, count a f C z ^ 2) =
      (Fintype.card S : ℝ) * (Fintype.card S / (Fintype.card V : ℝ) +
        (1 - 1 / (Fintype.card V : ℝ))) := by
  have hs (C : M) : ∑ z, count a f C z ^ 2 =
      ∑ s, ∑ t, if hash a C (f s) = hash a C (f t) then (1:ℝ) else 0 := by
    simp only [count, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [eq_comm]
  simp only [hs, Finset.expect_sum_comm, Moment.collision a f hf, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem transfer (hf : Function.Injective f) (hc : Fintype.card V ≤ Fintype.card S)
    (F : M → V → ℝ) :
    (𝔼 C, 𝔼 s, F C (hash a C (f s)))^2 ≤ 2 * (𝔼 C, 𝔼 z, F C z ^ 2) := by
  let A := (Fintype.card S : ℝ)
  let B := (Fintype.card V : ℝ)
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  have hba : B ≤ A := by unfold B A; exact_mod_cast hc
  have cs := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : M × V ↦ count a f p.1 p.2) (fun p ↦ F p.1 p.2)
  have prod (g : M × V → ℝ) : (𝔼 p, g p) = 𝔼 C, 𝔼 z, g (C,z) := by
    rw [← Finset.expect_product (f := g), Finset.univ_product_univ]
  have avg (g : M → V → ℝ) : (𝔼 C, 𝔼 z, g C z) = (𝔼 C, ∑ z, g C z) / B := by
    rw [Finset.expect_div]
    exact Finset.expect_congr rfl fun _ _ ↦ Fintype.expect_eq_sum_div_card _
  rw [prod, prod, prod, avg, avg, second a f hf] at cs
  have he (C : M) : ∑ z, count a f C z * F C z = A * (𝔼 s, F C (hash a C (f s))) := by
    simp only [count, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm, Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ ha.ne']
    simp
  simp_rw [he, ← Finset.mul_expect] at cs
  have hs : A * (A / B + (1 - 1 / B)) / B ≤ 2 * (A/B)^2 := by
    field_simp
    nlinarith
  have hp : 0 ≤ 𝔼 C, 𝔼 z, F C z ^ 2 :=
    Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  apply le_of_mul_le_mul_left _ (show 0 < (A/B)^2 by positivity)
  refine le_trans (le_of_eq ?_) ((cs.trans (mul_le_mul_of_nonneg_right hs hp)).trans_eq ?_)
  · ring
  · ring

end Generic

variable (O : ∀ k, ViewObserver k) (L : ∀ k, Layout k) (k : ℕ)
local notation "D" => dimension k
local notation "Q" => modulus k
local notation "S" => Bits (hidden k)
local notation "M" => Seed Q D (size k)
local notation "V" => Vec Q (size k)

noncomputable def reused :=
  |𝔼 C : M, 𝔼 s : S, centered O L k C (hash (cutoff k) C (pad (L k) s)) s|

noncomputable def independent :=
  𝔼 C : M, 𝔼 s : S, 𝔼 t : S, |centered O L k C (hash (cutoff k) C (pad (L k) s)) t|

theorem independent_bound : independent O L k ^ 2 ≤ 2 * power O L k := by
  have hdim : Fintype.card S = Fintype.card V * 2^(2*k) := by
    simp only [Bits, Vec, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ZMod.card]
    unfold Retain.hidden modulus size
    rw [← pow_mul, ← pow_add, ← pow_add]
  have hc : Fintype.card V ≤ Fintype.card S := hdim.symm ▸
    Nat.le_mul_of_pos_right _ (by positivity)
  unfold independent power
  rw [Finset.expect_comm (f := fun C t ↦ 𝔼 z, centered O L k C z t ^ 2), Finset.mul_expect]
  have swap (F : M → S → S → ℝ) :
      (𝔼 C, 𝔼 s, 𝔼 t, F C s t) = 𝔼 t, 𝔼 C, 𝔼 s, F C s t := by
    conv_rhs => rw [Finset.expect_comm]
    exact Finset.expect_congr rfl fun _ _ ↦ Finset.expect_comm _ _ _
  rw [swap (fun C s t ↦ |centered O L k C (hash (cutoff k) C (pad (L k) s)) t|)]
  refine (Moment.mean_square _).trans (Finset.expect_le_expect fun t _ ↦ ?_)
  simpa only [sq_abs] using transfer (cutoff k) (pad (L k)) (Internal.pad_injective (L k))
    hc (fun C z ↦ |centered O L k C z t|)

theorem negligible_independent (hc : negligible (fun k ↦ ENNReal.ofReal (cost O L k))) :
    negligible (fun k ↦ ENNReal.ofReal (independent O L k)) := by
  have h := Energy.negligible_power O L hc
  apply Tangent.Joint.decay
  refine negligible_of_le ?_ (negligible_ofReal_add h h)
  intro i
  exact ENNReal.ofReal_le_ofReal (by linarith [independent_bound O L i])

theorem compare : |Copy.gap O L k - reused O L k| ≤ independent O L k := by
  rw [Projection.identity, Moment.evaluate]
  unfold reused independent centered
  simp only [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  apply (abs_abs_sub_abs_le _ _).trans
  rw [sub_sub_sub_cancel_left, abs_sub_comm, ← Finset.expect_sub_distrib]
  apply (Finset.abs_expect_le _ _).trans
  refine Finset.expect_le_expect fun C _ ↦ ?_
  have sub {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (b : ℝ) :
      (𝔼 i, f i) - b = 𝔼 i, (f i - b) := by
    rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  rw [sub]
  apply (Finset.abs_expect_le _ _).trans
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [sub]
  exact (Finset.abs_expect_le _ _)

attribute [local instance] Retain.full_ne

open GSWSelfKey
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
local notation "R" => Nat.choose (dimension k) 2
local notation "Z" => matrixErrorSampler (dimension k + R) R (narrow k)
local notation "Wide" => MixedBasis.floodCost k

theorem reused_eq :
    reused O L k = (Pairs.game O L k true).boolDistAdvantage
      (blind Z (observer O L k) (size k)) := by
  have hr : Pr[= true | Pairs.game O L k true].toReal =
      𝔼 C : M, 𝔼 s : S, Projection.response O L k C (hash (cutoff k) C (pad (L k) s)) s := by
    unfold Pairs.game
    rw [Projection.average]
    refine Finset.expect_congr rfl fun C _ ↦ ?_
    rw [Projection.average]
    rfl
  have hb : evalDist (blind Z (observer O L k) (size k)) =
      evalDist (($ᵗ M) >>= Energy.random Z (observer O L k)) := by
    unfold blind Energy.random
    rw [evalDist_bind_bind_swap]
  unfold reused centered ProbComp.boolDistAdvantage Energy.baseline
  rw [hr, probOutput_congr rfl hb, Projection.average]
  simp only [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]

private theorem chain (a b c d e : ℝ) :
    |(|a-e| - |c-d|)| ≤ |b-a| + |d-e| + |b-c| := by
  apply (abs_abs_sub_abs_le _ _).trans
  rw [show a-e-(c-d) = ((a-b)+(d-e))+(b-c) by ring]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (le_of_eq (abs_sub_comm _ _)) le_rfl)) le_rfl)

theorem direct (hk : 29 ≤ k) :
    |LearningWithErrors.realAdvantage (problem k) (derived k O) - reused O L k| ≤
      rowCost (narrow k) (Internal.genuine O L k) + rowCost (narrow k) (Internal.random O L k) +
      (Wide + Wide) := by
  have hsame : LearningWithErrors.realAdvantage (problem k) (derived k O) =
      LearningWithErrors.realAdvantage (Internal.source (cutoff k) (L k) Q (narrow k))
        (observer O L k) := Internal.same (cutoff k) (L k) (narrow k) (derived k O)
  rw [hsame, reused_eq]
  refine le_trans ?_ (add_le_add le_rfl
    ((abs_probOutput_toReal_sub_le_tvDist _ _).trans (Pairs.noisy_le O L k hk)))
  unfold Internal.genuine Internal.random rowCost samples
  rw [← mask_cost, ← mask_cost, advantage_eq_boolDistAdvantage,
    advantage_eq_boolDistAdvantage, advantage_eq_boolDistAdvantage]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (Internal.active_real (d := size k) (cutoff k) (L k) (narrow k) (observer O L k)),
    probOutput_congr rfl (Internal.active_uniform (d := size k) (cutoff k) (L k) (narrow k) (observer O L k)),
    probOutput_congr rfl (inactive_real (d := size k) (narrow k) (observer O L k)),
    probOutput_congr rfl (inactive_uniform (d := size k) (narrow k) (observer O L k) (cutoff k))]
  exact chain _ _ _ _ _

theorem circular_iff_reused
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k)))
    (hr : negligibleTest (fun k ↦ row (narrow k) (Internal.genuine O L k)))
    (hi : negligibleTest (fun k ↦ row (narrow k) (Internal.random O L k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (reused O L k)) := by
  rw [circular_iff_weighted O hz]
  have hw := MixedBasis.flood_negligible
  have h : negligible (fun i ↦ ENNReal.ofReal
      |LearningWithErrors.realAdvantage (problem i) (derived i O) - reused O L i|) := by
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
      (negligible_ofReal_add (rows_negligible _ hr) (rows_negligible _ hi))
      (negligible_ofReal_add hw hw))
    filter_upwards [Filter.eventually_ge_atTop 29] with i hi
    exact ENNReal.ofReal_le_ofReal (direct O L i hi)
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf h)
    intro i
    exact ENNReal.ofReal_le_ofReal (by linarith [abs_le.mp (le_refl |LearningWithErrors.realAdvantage (problem i) (derived i O) - reused O L i|)])
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg h)
    intro i
    exact ENNReal.ofReal_le_ofReal (by linarith [abs_le.mp (le_refl |LearningWithErrors.realAdvantage (problem i) (derived i O) - reused O L i|)])

end FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.Transfer
