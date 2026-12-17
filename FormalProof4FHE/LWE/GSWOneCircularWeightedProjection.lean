import FormalProof4FHE.LWE.GSWOneCircularWeightedMoment
import FormalProof4FHE.LWE.GSWOneCircularTangentJoint

/-! # Removing response subspaces from the weighted secret reuse test -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators RealInnerProductSpace

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.Projection
open Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Retain (Bits Layout hidden)
open Extract.Internal (pad observer)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)

variable (O : ∀ k, ViewObserver k) (L : ∀ k, Layout k) (k : ℕ)
local notation "D" => dimension k
local notation "Q" => modulus k
local notation "R" => Nat.choose (dimension k) 2
local notation "S" => Bits (hidden k)
local notation "M" => Seed Q D (size k)
local notation "V" => Vec Q (size k)

abbrev Space (k : ℕ) := EuclideanSpace ℝ (Bits (hidden k))

noncomputable def query (C : M) (z : V) (t : S) := do
  let H ← $ᵗ Matrix (Fin (size k)) (Index D) (ZMod Q)
  let E ← matrixErrorSampler (dimension k + R) R (narrow k)
  observer O L k (C * H + E, z ᵥ* H + Pairs.bottom (cutoff k) (pad (L k) t) E)

noncomputable def response (C : M) (z : V) : Space k :=
  WithLp.toLp 2 fun t ↦ Pr[= true | query O L k C z t].toReal

theorem norm_bound (C : M) (z : V) :
    ‖response O L k C z‖^2 ≤ (Fintype.card S : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1:ℝ)) fun t _ ↦ ?_).trans_eq (by simp)
  rw [Real.norm_eq_abs, sq_abs]
  change Pr[= true | query O L k C z t].toReal ^ 2 ≤ 1
  have hu : Pr[= true | query O L k C z t].toReal ≤ (1:ℝ≥0∞).toReal :=
    ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  rw [ENNReal.toReal_one] at hu
  exact pow_le_one₀ ENNReal.toReal_nonneg hu

theorem average {ι : Type} [Fintype ι] [Nonempty ι] [SampleableType ι]
    (F : ι → ProbComp Bool) :
    Pr[= true | ($ᵗ ι) >>= F].toReal = 𝔼 i, Pr[= true | F i].toReal := by
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.expect_eq_sum_div_card]

theorem identity :
    Copy.gap O L k =
      |Moment.deviation (cutoff k) (pad (L k)) (response O L k)| := by
  unfold Copy.gap ProbComp.boolDistAdvantage
  rw [Moment.evaluate]
  have hr : Pr[= true | Pairs.game O L k true].toReal =
      𝔼 C : M, 𝔼 s : S, response O L k C (hash (cutoff k) C (pad (L k) s)) s := by
    unfold Pairs.game
    rw [average]
    refine Finset.expect_congr rfl fun C _ ↦ ?_
    rw [average]
    rfl
  have hi : Pr[= true | Copy.separate O L k].toReal =
      𝔼 C : M, 𝔼 s : S, 𝔼 t : S, response O L k C (hash (cutoff k) C (pad (L k) s)) t := by
    unfold Copy.separate
    simp only [average (ι := S), average (ι := M)]
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun C _ ↦ ?_
    rw [Finset.expect_comm]
    rfl
  rw [hr, hi]

variable (U : ∀ k, Submodule ℝ (Space k))

noncomputable def remainder :=
  |Moment.deviation (cutoff k) (pad (L k)) (Moment.tail (U k) (response O L k))|

theorem bound :
    |Copy.gap O L k - remainder O L k U| ≤
      Real.sqrt ((Module.finrank ℝ (U k) : ℝ) / 2^(2*k)) := by
  rw [identity, remainder]
  refine (abs_abs_sub_abs_le _ _).trans ((Moment.projection_bound (cutoff k) (pad (L k))
    (U k) (response O L k) (Internal.pad_injective _) (norm_bound O L k)).trans_eq ?_)
  have hdim : Fintype.card S = Fintype.card V * 2^(2*k) := by
    simp only [Bits, Vec, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ZMod.card]
    unfold Retain.hidden modulus size
    rw [← pow_mul, ← pow_add, ← pow_add]
  rw [hdim, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  field_simp

theorem small (hu : ∀ᶠ k in Filter.atTop, Module.finrank ℝ (U k) ≤ 2^k) :
    negligible (fun k ↦ ENNReal.ofReal |Copy.gap O L k - remainder O L k U|) := by
  have hs : negligible (fun k ↦ ENNReal.ofReal (Real.sqrt ((1/2:ℝ)^k))) := by
    apply Tangent.Joint.decay
    simp_rw [fun k : ℕ ↦ Real.sq_sqrt (by positivity : 0 ≤ (1/2:ℝ)^k)]
    exact DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_eventuallyLE ?_ hs
  filter_upwards [hu] with k hk
  refine ENNReal.ofReal_le_ofReal ((bound O L k U).trans (Real.sqrt_le_sqrt ?_))
  rw [div_pow, one_pow, two_mul, pow_add]
  have h : (Module.finrank ℝ (U k) : ℝ) ≤ 2^k := by exact_mod_cast hk
  exact (div_le_div_of_nonneg_right h (by positivity)).trans_eq (by field_simp)

attribute [local instance] Retain.full_ne

theorem circular_iff_remainder
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k)))
    (hr : negligibleTest (fun k ↦ row (narrow k) (Internal.genuine O L k)))
    (hi : negligibleTest (fun k ↦ row (narrow k) (Internal.random O L k)))
    (ht : negligibleTest (Copy.test O L))
    (hu : ∀ᶠ k in Filter.atTop, Module.finrank ℝ (U k) ≤ 2^k) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (remainder O L k U)) := by
  rw [Copy.circular_iff_copy O L hz hr hi ht]
  have h := small O L U hu
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf h)
    intro i
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (Copy.gap O L i - remainder O L i U)])
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg h)
    intro i
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (Copy.gap O L i - remainder O L i U)])

theorem remainder_zero (hx : ∀ C z, response O L k C z ∈ U k) :
    remainder O L k U = 0 := by
  have he (C z) : Moment.tail (U k) (response O L k) C z = 0 := by
    unfold Moment.tail
    apply sub_eq_zero.mpr
    exact (congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨_,hx C z⟩ : U k))).symm
  simp only [remainder, Moment.deviation, he, map_zero, Finset.sum_const_zero,
    Finset.expect_const Finset.univ_nonempty, zero_div, abs_zero]

theorem circular_of_rank
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k)))
    (hr : negligibleTest (fun k ↦ row (narrow k) (Internal.genuine O L k)))
    (hi : negligibleTest (fun k ↦ row (narrow k) (Internal.random O L k)))
    (ht : negligibleTest (Copy.test O L))
    (hu : ∀ᶠ k in Filter.atTop, Module.finrank ℝ (U k) ≤ 2^k)
    (hx : ∀ᶠ k in Filter.atTop, ∀ C z, response O L k C z ∈ U k) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) := by
  rw [circular_iff_remainder O L U hz hr hi ht hu]
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [hx] with i hi
  rw [remainder_zero O L i U hi, ENNReal.ofReal_zero]
  exact zero_le

end FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.Projection
