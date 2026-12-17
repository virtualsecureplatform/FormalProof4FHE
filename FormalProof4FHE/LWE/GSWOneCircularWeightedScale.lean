import FormalProof4FHE.LWE.GSWOneCircularWeightedRow

/-! # Multiplying the hidden row by a bounded integer, including even multipliers -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.Scaled
open Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Retain (Bits Layout hidden)
open Extract.Internal (pad observer)
open GSWSelfKey Extrapolate TFHE.NoiseBounds
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open TFHE.Native.KeySwitchRecovery (mem_support_mOfFn_apply)

section Generic
variable {q d m n : ℕ} [NeZero q] (a : ℕ)
local notation "Y" => Vec q m

def low (u : Y) : Y := fun j ↦ ((u j).val % a : ℕ)

theorem uniform (F : Y → ProbComp Bool) :
    evalDist (do
      let y ← $ᵗ Y
      let u ← $ᵗ Y
      F ((a : ZMod q) • y + low a u)) = evalDist (($ᵗ Y) >>= F) := by
  let hi (u : Y) : Y := fun j ↦ ((u j).val / a : ℕ)
  have split (u : Y) : (a : ZMod q) • hi u + low a u = u := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi, low, ← Nat.cast_mul,
      ← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_zmod_val]
  rw [evalDist_bind_bind_swap]
  have h (u : Y) :
      evalDist (($ᵗ Y) >>= fun y ↦ F ((a : ZMod q) • y + low a u)) =
      evalDist (($ᵗ Y) >>= fun y ↦ F ((a : ZMod q) • y + u)) := by
    conv_lhs => rw [← evalDist_bind_bijective_uniform_cross _
      (AddGroup.addRight_bijective (hi u))]
    simp only [smul_add, add_assoc, split]
  refine (evalDist_bind_congr' _ h).trans ?_
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Y) (by simp)]
  exact evalDist_bind_congr' _ fun y ↦ evalDist_bind_bijective_uniform_cross _
    (AddGroup.addLeft_bijective ((a : ZMod q) • y)) F

variable (Z : ProbComp (Errors q n m)) (K : Test q n m) (C : Seed q n d)
  (z : Vec q d) (w : Vec q (n+n.choose 2))
local notation "Raw" => BatchTranscript (ZMod q) d m

def applyScale (X : Raw) := do
  let u ← $ᵗ Y
  let E ← Z
  K (C * X.1 + E, z ᵥ* X.1 + w ᵥ* E + ((a : ZMod q) • X.2 + low a u))

theorem random_law :
    evalDist (($ᵗ Raw) >>= applyScale a Z K C z w) = evalDist (Energy.random Z K C) := by
  rw [FreeMask.separate]
  unfold Energy.random finish applyScale
  refine evalDist_bind_congr' _ fun H ↦ ?_
  conv_rhs => rw [evalDist_bind_bind_swap]
  let F (y : Y) := do
    let E ← Z
    K (C * H + E, z ᵥ* H + w ᵥ* E + y)
  refine (uniform a F).trans ?_
  unfold F
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun E ↦ ?_
  exact evalDist_bind_bijective_uniform_cross _
    (AddGroup.addLeft_bijective (z ᵥ* H + w ᵥ* E)) (fun y ↦ K (C * H + E,y))

end Generic

open MixedBasis (digitMod)
variable (O : ∀ k, ViewObserver k) (L : ∀ k, Layout k) (k a : ℕ)
local notation "D" => dimension k
local notation "Q" => modulus k
local notation "R" => Nat.choose (dimension k) 2
local notation "S" => Bits (hidden k)
local notation "M" => Seed Q D (size k)
local notation "V" => Vec Q (size k)
local notation "B" => Bits (size k)
local notation "Z" => matrixErrorSampler (dimension k + R) R (narrow k)
local notation "Wide" => MixedBasis.floodCost k

def limit := 2 ^ (scale k ^ 2 - 30 * scale k)

theorem room (hk : 29 ≤ k) (ha : a ≤ limit k) :
    a * (narrowPrecision k + 1) * (samples k * digitMod k) ≤ tolerance k := by
  have hs : samples k ≤ dimension k ^ 2 := by
    unfold samples
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
  have ht : 30 ≤ scale k := by unfold scale; omega
  have hp : scale k ≤ 2 ^ scale k := Nat.lt_two_pow_self.le
  have hd := hn.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 5))
  have he : narrowPrecision k + 1 ≤ 2 * (2 ^ scale k)^4 := by
    unfold narrowPrecision
    rw [two_mul]
    exact Nat.add_le_add (Nat.pow_le_pow_left hp _) (one_le_pow₀ (one_le_pow₀ (by decide)))
  refine (Nat.mul_le_mul (Nat.mul_le_mul ha he)
    (Nat.mul_le_mul_right _ (hs.trans (Nat.pow_le_pow_left hd 2)))).trans ?_
  unfold digitMod tolerance limit
  rw [← pow_mul, ← pow_succ', ← pow_add, ← pow_mul, ← pow_succ', ← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by
    have : 30 * scale k ≤ scale k ^ 2 := by nlinarith
    omega)

noncomputable def driver (C : M) (s : S) := applyScale a Z (observer O L k) C
  (hash (cutoff k) C (pad (L k) s)) (Copy.offset (cutoff k) (L k) s)

def shift (b : B) : V := (a : ZMod Q) • binaryEmbed b

theorem close (hk : 29 ≤ k) (ha : a ≤ limit k) (ha0 : 0 < a) (C : M) (s : S) (b : B) :
    tvDist (Tangent.Twin.fixed (narrow k) R b >>= driver O L k a C s)
      (Projection.query O L k C (hash (cutoff k) C (pad (L k) s) + shift k a b) s) ≤ Wide := by
  simp only [Tangent.Twin.fixed, driver, applyScale, Projection.query, bind_assoc, pure_bind,
    Copy.offset_eq, add_vecMul, shift, smul_vecMul, smul_add]
  apply tvDist_bind_left_le_const'
  intro H
  unfold tvDist
  conv_lhs => arg 2; rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    (ProbComp.sampleIID R (narrow k)) (by simp)]
  apply tvDist_bind_left_le_const
  intro e he
  unfold tvDist
  conv_lhs => arg 2; rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Vec Q R) (by simp)]
  apply tvDist_bind_left_le_const'
  intro u
  apply tvDist_bind_left_le_const'
  intro E
  rw [add_assoc ((a : ZMod Q) • _), ← add_assoc, add_right_comm (_ ᵥ* H) (Pairs.bottom _ _ E)]
  apply Stability.observer_shift_of_room k O (room k a hk ha) L hk
  intro j
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_one]
  exact (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add
    ((centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul
      (centeredRepr_natCast_natAbs_le a)
      (narrow_support_bound k _ (mem_support_mOfFn_apply _ _ e he j))))
    ((centeredRepr_natCast_natAbs_le _).trans (Nat.mod_lt _ ha0).le))

noncomputable def signed (C : M) (s : S) (b : B) :=
  delta (Tangent.Twin.fixed (narrow k) R b) ($ᵗ BatchTranscript (ZMod Q) (size k) R)
    (driver O L k a C s)

theorem pointwise (hk : 29 ≤ k) (ha : a ≤ limit k) (ha0 : 0 < a) (C : M) (s : S) (b : B) :
    |Row.value O L k C s (shift k a b)| ≤ |signed O L k a C s b| + Wide := by
  have h := (abs_probOutput_toReal_sub_le_tvDist _ _).trans (close O L k a hk ha ha0 C s b)
  unfold signed delta score driver
  rw [probOutput_congr rfl (random_law _ _ _ _ _ _)]
  unfold Row.value Energy.centered Energy.baseline
  change |Pr[= true | Projection.query O L k C
    (hash (cutoff k) C (pad (L k) s) + shift k a b) s].toReal - _| ≤ _
  unfold driver at h
  exact (abs_sub_le _ _ _).trans (add_le_add (abs_sub_comm _ _).le le_rfl |>.trans
    (by rw [add_comm]; exact add_le_add le_rfl h))

noncomputable def test := Color.mix fun C : M ↦ Color.mix fun s : S ↦
  Tangent.Twin.check (driver O L k a C s)

noncomputable def cost := LearningWithErrors.realAdvantage (binary (size k) (R+R) (narrow k))
  (test O L k a)

noncomputable def error := 𝔼 C : M, 𝔼 s : S, 𝔼 b : B, |signed O L k a C s b|

theorem energy : error O L k a ^ 2 ≤ 4 * cost O L k a := by
  have he : (𝔼 C : M, 𝔼 s : S, 𝔼 b : B, signed O L k a C s b ^ 2) = 4 * cost O L k a := by
    unfold cost
    rw [advantage_eq_boolDistAdvantage]
    change _ = 4 * |delta _ _ (test O L k a)|
    simp only [test, Color.mix_delta, Tangent.Twin.conditional_square, signed]
    rw [abs_of_nonneg (Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
      div_nonneg (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num))]
    simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div]
    ring
  rw [← he]
  refine (Moment.mean_square _).trans (Finset.expect_le_expect fun C _ ↦ ?_)
  refine (Moment.mean_square _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  simpa only [sq_abs] using Moment.mean_square (fun b ↦ |signed O L k a C s b|)

noncomputable def magnitude (v : V) := 𝔼 C : M, 𝔼 s : S, |Row.value O L k C s v|

theorem same (i : Fin (size k)) (b : B) (hb : b i = true) :
    magnitude O L k ((a : ZMod Q) • Row.pivot i) = magnitude O L k (shift k a b) := by
  let v : V := binaryEmbed b
  let P := Row.change i v
  let U := Row.undo i v
  have hu : P * U = 1 := Row.inverse i v (by simp [v, binaryEmbed, hb])
  have hr : U * P = 1 := mul_eq_one_comm.mp hu
  let e : Equiv.Perm M := {
    toFun := fun C ↦ C * P
    invFun := fun C ↦ C * U
    left_inv := fun C ↦ by simp [Matrix.mul_assoc, hu]
    right_inv := fun C ↦ by simp [Matrix.mul_assoc, hr] }
  refine Fintype.expect_equiv e _ _ fun C ↦ Finset.expect_congr rfl fun s _ ↦ ?_
  have h := Row.rotate O L k P U hu C s ((a : ZMod Q) • Row.pivot i)
  unfold P at h
  rw [smul_vecMul, Row.act] at h
  exact congrArg abs h.symm

theorem bound (hk : 29 ≤ k) (ha : a ≤ limit k) (ha0 : 0 < a) (i : Fin (size k)) :
    magnitude O L k ((a : ZMod Q) • Row.pivot i) ≤ 2 * (error O L k a + Wide) := by
  let f (b : B) := magnitude O L k (shift k a b)
  have hp (b : B) : 0 ≤ f b :=
    Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ abs_nonneg _
  let flip : Equiv.Perm B := {
    toFun := fun b j ↦ !(b j)
    invFun := fun b j ↦ !(b j)
    left_inv := fun b ↦ by simp
    right_inv := fun b ↦ by simp }
  have he : (𝔼 b, f (flip b)) = 𝔼 b, f b :=
    Fintype.expect_equiv flip _ f fun _ ↦ rfl
  have h : (𝔼 b, f b) ≤ error O L k a + Wide := by
    have add {α : Type} [Fintype α] [Nonempty α] (g : α → ℝ) :
        (𝔼 x, g x) + Wide = 𝔼 x, (g x + Wide) := by
      rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
    simp only [f, magnitude, error, add]
    rw [Finset.expect_comm]
    refine Finset.expect_le_expect fun C _ ↦ ?_
    rw [Finset.expect_comm]
    exact Finset.expect_le_expect fun s _ ↦ Finset.expect_le_expect fun b _ ↦
      pointwise O L k a hk ha ha0 C s b
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  rw [two_mul]
  conv_rhs => rhs; rw [← he]
  rw [← Finset.expect_add_distrib]
  refine (Finset.expect_const (Finset.univ_nonempty (α := B)) _).symm.le.trans ?_
  refine Finset.expect_le_expect fun b _ ↦ ?_
  by_cases hb : b i = true
  · rw [same O L k a i b hb]
    exact le_add_of_nonneg_right (hp _)
  · have ht : flip b i = true := by simp [flip,hb]
    rw [same O L k a i (flip b) ht]
    exact le_add_of_nonneg_left (hp _)

theorem negligible_start (i : ∀ k, Fin (size k))
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost O L k (limit k)))) :
    negligible (fun k ↦ ENNReal.ofReal
      |Row.mean O L k ((limit k : ZMod (modulus k)) • Row.pivot (i k))|) := by
  have he : negligible (fun j ↦ ENNReal.ofReal (error O L j (limit j))) := by
    apply Tangent.Joint.decay
    have h := negligible_ofReal_add hc hc
    refine negligible_of_le ?_ (negligible_ofReal_add h h)
    intro j
    exact ENNReal.ofReal_le_ofReal (by linarith [energy O L j (limit j)])
  have h := negligible_ofReal_add he MixedBasis.flood_negligible
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add h h)
  filter_upwards [Filter.eventually_ge_atTop 29] with j hj
  apply ENNReal.ofReal_le_ofReal
  rw [← two_mul]
  refine le_trans ?_ (bound O L j (limit j) hj le_rfl (by unfold limit; positivity) (i j))
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _)

def steps := 30 * scale k

noncomputable def stage (i : Fin (size k)) (j : ℕ) :=
  Row.mean O L k (((limit k * 2^j : ℕ) : ZMod Q) • Row.pivot i)

noncomputable def adjacent (i : Fin (size k)) :=
  |𝔼 j : Fin (steps k), (stage O L k i (j.val+1) - stage O L k i j.val)|

theorem endpoint (hk : 29 ≤ k) (i : Fin (size k)) :
    stage O L k i (steps k) = Row.mean O L k 0 := by
  have he : limit k * 2 ^ steps k = modulus k := by
    have ht : 30 ≤ scale k := by unfold scale; omega
    unfold limit steps modulus
    rw [← pow_add, Nat.sub_add_cancel (by nlinarith : 30 * scale k ≤ scale k ^ 2)]
  rw [stage, he, ZMod.natCast_self, zero_smul]

theorem telescope (hk : 29 ≤ k) (i : Fin (size k)) :
    (steps k : ℝ) * adjacent O L k i =
      |Row.mean O L k 0 - Row.mean O L k ((limit k : ZMod Q) • Row.pivot i)| := by
  have hp : 0 < (steps k : ℝ) := by unfold steps scale; positivity
  rw [adjacent, Fintype.expect_eq_sum_div_card, Fintype.card_fin, Fin.sum_univ_eq_sum_range
    (fun j ↦ stage O L k i (j+1) - stage O L k i j),
    Finset.sum_range_sub, endpoint O L k hk i, abs_div, abs_of_pos hp, mul_div_cancel₀ _ hp.ne']
  simp [stage]

attribute [local instance] Retain.full_ne

theorem circular_iff_adjacent (i : ∀ k, Fin (size k))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost O k)))
    (hr : negligibleTest (fun k ↦ row (narrow k) (Internal.genuine O L k)))
    (hi : negligibleTest (fun k ↦ row (narrow k) (Internal.random O L k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost O L k (limit k)))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (O k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (adjacent O L k (i k))) := by
  rw [Transfer.circular_iff_reused O L hz hr hi]
  have h := negligible_start O L i hc
  have he (j : ℕ) : Transfer.reused O L j = |Row.mean O L j 0| := by
    simp only [Transfer.reused, Row.mean, Row.value, Energy.centered, add_zero]
  constructor
  · intro hf
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hf h)
    filter_upwards [Filter.eventually_ge_atTop 29] with j hj
    apply ENNReal.ofReal_le_ofReal
    have hp : (1:ℝ) ≤ steps j := by
      exact_mod_cast (show 1 ≤ steps j by unfold steps scale; omega)
    refine le_trans (le_mul_of_one_le_left (abs_nonneg _) hp) ?_
    rw [telescope O L j hj, he]
    exact abs_sub _ _
  · intro hg
    let p : Polynomial ℕ := 30 * (Polynomial.X + 1)
    have hm : negligible (fun j ↦ ENNReal.ofReal (((p.eval j : ℕ) : ℝ) * adjacent O L j (i j))) := by
      simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using
        negligible_polynomial_mul hg p
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hm h)
    filter_upwards [Filter.eventually_ge_atTop 29] with j hj
    apply ENNReal.ofReal_le_ofReal
    have hp : p.eval j = steps j := by simp [p, steps, scale]
    rw [hp, telescope O L j hj, he]
    simpa only [sub_zero] using abs_sub_le (Row.mean O L j 0)
      (Row.mean O L j ((limit j : ZMod (modulus j)) • Row.pivot (i j))) 0

end FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.Scaled
