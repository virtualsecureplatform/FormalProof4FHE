import FormalProof4FHE.LWE.GSWOneCircularSketchRectangle
import FormalProof4FHE.LWE.GSWOneCircularSwitchCube

/-! # Uniform low-order bounds for the conditional fresh-key gap -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Sketch.Rectangle.Envelope
open GSWSampling GSWSelfKey Security Interaction Internal.Shuffle
  RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {q n m : ℕ} [NeZero q]

theorem absolute {α : Type} [Fintype α] [DecidableEq α] (f : α → ℝ) {b : ℝ}
    (h : ∀ B : Finset α, |𝔼 s, if s ∈ B then f s else 0| ≤ b) :
    (𝔼 s, |f s|) ≤ 2*b := by
  let P := Finset.univ.filter fun s ↦ 0 ≤ f s
  let N := Finset.univ.filter fun s ↦ f s < 0
  have he (s : α) : |f s| =
      (if s ∈ P then f s else 0) - (if s ∈ N then f s else 0) := by
    rcases le_or_gt 0 (f s) with hs|hs
    · simp [P,N,hs,not_lt.mpr hs,abs_of_nonneg hs]
    simp [P,N,hs,not_le.mpr hs,abs_of_neg hs]
  simp_rw [he]
  rw [Finset.expect_sub_distrib]
  linarith [abs_le.mp (h P),abs_le.mp (h N)]

variable {k : ℕ} (D : BatchTranscript (ZMod (modulus k)) n m → ProbComp Bool)

theorem one (hk : 1 ≤ k) (S : Groups m) (z : Bits n → Vec (modulus k) m) :
    (𝔼 s, |contribution (fresh k) z D S s|) ≤
      2 * ((2:ℝ)^S.card * Real.sqrt (2 * ((2:ℝ)^scale k)^S.card / (2:ℝ)^n)) := by
  apply absolute
  intro B
  rw [← joint,inversion]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← show (S.powerset.card : ℝ) = 2^S.card by simp,
    ← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun W _ ↦ ?_
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,difference]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_)
  refine (Noisy.fresh_gap hk _ _ _ _).trans (Real.sqrt_le_sqrt ?_)
  gcongr
  · exact one_le_pow₀ (by norm_num)
  · exact Finset.sdiff_subset

def overhead (m : ℕ) := Nat.log 2 (((m+1)*2)^2) + 1

def depth (k : ℕ) :=
  (dimension k - (2*k+3)) / (scale k + overhead (count k))

theorem room (k : ℕ) (hk : 1 ≤ k) :
    overhead (count k) * depth k + (scale k * depth k + 1) + 2 + k * 2 ≤ dimension k := by
  have hd : 2*k + 3 ≤ dimension k := by
    have hn : dimension k = 2 * scale k ^ 5 := by
      simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
        RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
    have : scale k ^ 2 ≤ scale k ^ 5 := Nat.pow_le_pow_right (by unfold scale; omega) (by decide)
    rw [hn]
    unfold scale at *
    nlinarith
  have ht : (scale k + overhead (count k)) * depth k ≤ dimension k - (2*k+3) :=
    Nat.mul_div_le _ _
  rw [add_mul] at ht
  omega

theorem margin (k : ℕ) (hk : 1 ≤ k) :
    2 * ((((Security.count k : ℝ)+1)*2)^depth k *
      Real.sqrt (2 * ((2:ℝ)^scale k)^depth k / (2:ℝ)^dimension k)) ≤ (1/2:ℝ)^k := by
  have hn : ((((Security.count k:ℝ)+1)*2)^2)^depth k ≤ 2^(overhead (Security.count k) * depth k) := by
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two (((Security.count k+1)*2)^2)).le
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),← pow_mul,
    mul_comm (depth k) 2,pow_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn
    (by positivity)) (by positivity)).trans ?_
  rw [← pow_mul,← pow_succ',← mul_div_assoc,← pow_add,← mul_div_assoc,
    mul_comm ((2:ℝ)^2),← pow_add,← pow_mul,div_pow,one_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [← pow_add,one_mul]
  exact pow_le_pow_right₀ (by norm_num) (room k hk)

abbrev Raw (k : ℕ) := BatchTranscript (ZMod (modulus k)) (dimension k) (Security.count k)
abbrev Shift (k : ℕ) := Bits (dimension k) → Vec (modulus k) (Security.count k)

theorem low (hk : 1 ≤ k) (K : Raw k → ProbComp Bool) (z : Groups (Security.count k) → Shift k) :
    (𝔼 s, ∑ S ∈ small (Security.count k) (depth k), |contribution (fresh k) (z S) K S s|) ≤
      (1/2:ℝ)^k := by
  let B := Real.sqrt (2 * ((2:ℝ)^scale k)^depth k / (2:ℝ)^dimension k)
  rw [Finset.expect_sum_comm]
  refine le_trans (b := ∑ _S ∈ small (Security.count k) (depth k), 2 * ((2:ℝ)^depth k * B))
    (Finset.sum_le_sum fun S hS ↦ ?_) ?_
  · have hs : S.card ≤ depth k := (Finset.mem_filter.mp hS).2
    refine (one K hk S (z S)).trans ?_
    unfold B
    gcongr
    all_goals first | exact one_le_pow₀ (by norm_num) | norm_num
  rw [Finset.sum_const,nsmul_eq_mul]
  refine le_trans ?_ (margin k hk)
  rw [mul_left_comm,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by exact_mod_cast small_card (Security.count k) (depth k)) (by unfold B; positivity)) (by norm_num)

noncomputable def peak (K : Raw k → ProbComp Bool) (s : Bits (dimension k))
    (S : Groups (Security.count k)) :=
  Finset.univ.sup' Finset.univ_nonempty fun v : Vec (modulus k) (Security.count k) ↦
    |contribution (fresh k) (fun _ ↦ v) K S s|

theorem peak_bound (hk : 1 ≤ k) (K : Raw k → ProbComp Bool) :
    (𝔼 s, ∑ S ∈ small (Security.count k) (depth k), peak K s S) ≤ (1/2:ℝ)^k := by
  classical
  have hp (S : Groups (Security.count k)) (s : Bits (dimension k)) :
      ∃ v, peak K s S = |contribution (fresh k) (fun _ ↦ v) K S s| := by
    obtain ⟨v,_,hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun v : Vec (modulus k) (Security.count k) ↦ |contribution (fresh k) (fun _ ↦ v) K S s|)
    exact ⟨v,hv⟩
  choose z hz using hp
  simp_rw [hz]
  exact low hk K z

open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate

variable (χ : ProbComp (ZMod q)) (z : Bits n → Vec q m)
  (K : BatchTranscript (ZMod q) n m → ProbComp Bool)

theorem sum_terms (s : Bits n) (v : Vec q m) :
    ∑ S : Groups m, term s v (rawResponse K) S =
      𝔼 A, rawResponse K A (vecMul (binaryEmbed s) A + v) := by
  have he := Interaction.expand (observe s v (rawResponse K)) Finset.univ
  simp only [monomialAt,Finset.subset_univ,ite_true,mul_one] at he
  unfold term
  rw [← he]
  have hf (x b : Vec q m) : mix Finset.univ x b = b := by
    funext j; simp [mix,fill,restrict]
  simp only [observe,hf,Finset.expect_const Finset.univ_nonempty]

theorem fixed (s : Bits n) (v : Vec q m) :
    Extrapolate.score (Twin.fixed χ m s) (fun X ↦ K (X.1,X.2 + v)) =
      ∑ e, errorMass χ e * 𝔼 A, rawResponse K A (vecMul (binaryEmbed s) A + (v + e)) := by
  simp only [Extrapolate.score,Twin.fixed,bind_assoc,pure_bind,Finset.mul_expect,← Finset.expect_sum_comm]
  rw [BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]
  congr 1
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [probOutput_bind_eq_sum_fintype,ENNReal.toReal_sum (fun _ _ ↦
    ENNReal.mul_ne_top probOutput_ne_top probOutput_ne_top)]
  simp only [errorMass,rawResponse,accept,ENNReal.toReal_mul,add_assoc,add_comm v]

theorem sum_eq (s : Bits n) :
    ∑ S : Groups m, contribution χ z K S s =
      Extrapolate.score (Twin.fixed χ m s) (fun X ↦ K (X.1,X.2 + z s)) -
      Extrapolate.score (Twin.fixed χ m s) (fun X ↦ K (X.1,X.2 + 0)) := by
  simp only [contribution,rectangle,↓reduceIte]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,sum_terms,fixed,zero_add,mul_sub]

variable (g : GSWGadget.Parameters q) (p : ℕ) (L : Observer g n p)
local notation "M" => errorCount g n p

theorem exact_gap (s : Bits n) (v : Bits n → Vec q M) :
    Cube.response g p χ L s (v s) =
      ∑ S : Groups M, contribution χ (fun t ↦ -Cube.reset g p t + v t)
        (liftObserver g n p L) S s := by
  rw [sum_eq,Cube.response,complete,complete]
  have ha (X : BatchTranscript (ZMod q) n M) (y : Vec q M) :
      X.2 + vecMul (binaryEmbed s) (Layout.affine g n p) + Layout.cross g n p (binaryEmbed s) + y =
        X.2 + (-Cube.reset g p s + y) := by simp [Cube.reset,add_assoc]
  simp only [ha,neg_add_cancel]

theorem sharp (c : ℕ) (hc : 1 ≤ c) : ∀ᶠ k in Filter.atTop,
    2*c*Noisy.depth k ≤ c*depth k + Noisy.depth k ∧ depth k ≤ 2*Noisy.depth k := by
  filter_upwards [eventually_polynomial_lt (((rowPolynomial+1)*2)^(2*(4*c))),
    Filter.eventually_ge_atTop (8*c)] with k hk hl
  simp only [Polynomial.eval_pow,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
    Polynomial.eval_ofNat,rowPolynomial_eval] at hk
  let N := ((Security.count k + 1)*2)^2
  have hn : N^(4*c) < 2^k := by simpa only [N,← pow_mul] using hk
  have hpos : N ≠ 0 := by unfold N; positivity
  have hx : 4*c * Nat.log 2 N < k := by
    rw [mul_comm]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hpos) (4*c)).trans_lt hn)
  let a := scale k
  let b := overhead (Security.count k)
  let t := Noisy.depth k
  have ha : a = k+1 := rfl
  have hb : b = Nat.log 2 N + 1 := rfl
  have hd : dimension k = 2 * (a * t) := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension,t,Noisy.depth,a,pow_succ,mul_comm]
  have hp : 2*k+3 ≤ t := by
    have : (k+1)^2 ≤ t := Nat.pow_le_pow_right (by omega : 0 < k+1) (by decide : 2 ≤ 4)
    nlinarith
  have hs : 2*c*b + 2*c ≤ a := by rw [hb]; nlinarith
  have hw : a+b ≤ t := by nlinarith
  have hpos' : 0 < a+b := by omega
  have hlo : dimension k - (2*k+3) < (depth k + 1) * (a+b) :=
    Nat.lt_mul_div_succ _ hpos' |>.trans_eq (mul_comm _ _)
  have hup : (a+b)*depth k ≤ dimension k - (2*k+3) := Nat.mul_div_le _ _
  constructor
  · apply le_of_mul_le_mul_right _ hpos'
    have h1 : 2*(a*t) ≤ depth k * (a+b) + 2*t := by
      rw [← hd]
      rw [add_mul,one_mul] at hlo
      omega
    nlinarith only [Nat.mul_le_mul_right t hs,Nat.mul_le_mul_left c h1,Nat.zero_le (t*b)]
  · apply le_of_mul_le_mul_right _ hpos'
    change depth k * (a+b) ≤ 2*t*(a+b)
    nlinarith [Nat.sub_le (dimension k) (2*k+3),Nat.zero_le (t*b)]

theorem improvement : ∀ᶠ k in Filter.atTop, 3 * Noisy.depth k ≤ 2 * depth k := by
  filter_upwards [sharp 2 (by decide)] with k hk
  omega

variable (V : ViewObserver k)
local notation "obs" => liftObserver (native k) (dimension k) (publicSamples k) V
local notation "responseAt" => Cube.response (native k) (publicSamples k) (fresh k) V

noncomputable def budget (s : Bits (dimension k)) :=
  ∑ S ∈ small (Security.count k) (depth k), peak obs s S

noncomputable def tail (v : Shift k) (s : Bits (dimension k)) :=
  ∑ S ∈ Finset.univ \ small (Security.count k) (depth k),
    contribution (fresh k) (fun t ↦ -Cube.reset (native k) (publicSamples k) t + v t) obs S s

theorem uniform (s : Bits (dimension k)) (v : Shift k) :
    |responseAt s (v s) - tail V v s| ≤ budget V s := by
  rw [exact_gap _ _ _ _ s v,tail,← Finset.sum_sdiff
    (Finset.subset_univ (small (Security.count k) (depth k))),add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
  exact Finset.le_sup' (f := fun y : Vec (modulus k) (Security.count k) ↦
    |contribution (fresh k) (fun _ ↦ y) obs S s|)
    (Finset.mem_univ (-Cube.reset (native k) (publicSamples k) s + v s))

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
variable {r l : ℕ → ℕ} {P : Polynomial ℕ}
  (D₀ : ∀ k, ViewObserver k)
  (A : ∀ k, Fin (l k) → Cube.Plan (dimension k) (r k) (native k) (publicSamples k))
  (R : Polynomial ℕ)

noncomputable def retained (k : ℕ) (s : Bits (dimension k)) :=
  let z := Cube.residual (native k) (publicSamples k) (fresh k) (D₀ k) (A k) s
  if (((R.eval k : ℕ) : ℝ) + 1) * budget (D₀ k) s < |z| then tail (D₀ k) 0 s else 0

attribute [local irreducible] Cube.residual budget tail in
theorem pointwise (s : Bits (dimension k)) :
    |Cube.residual (native k) (publicSamples k) (fresh k) (D₀ k) (A k) s -
      retained D₀ A R k s| ≤ (((R.eval k : ℕ) : ℝ)+1) * budget (D₀ k) s := by
  have hu := uniform (D₀ k) s 0
  have hp := (abs_nonneg _).trans hu
  have hb := le_mul_of_one_le_left hp (by simp : (1:ℝ) ≤ ((R.eval k : ℕ) : ℝ)+1)
  unfold retained
  dsimp only
  split
  next h =>
    unfold Cube.residual Cube.keep at *
    split at h
    next ha =>
      rw [ite_eq_left ha]
      exact hu.trans hb
    rw [abs_zero] at h
    exact (h.not_ge (hp.trans hb)).elim
  next h => rw [sub_zero]; exact le_of_not_gt h

noncomputable def target (k : ℕ) := |𝔼 s, retained D₀ A R k s|

theorem approximation : negligible (fun k ↦ ENNReal.ofReal
    |Cube.target D₀ A k - target D₀ A R k|) := by
  refine negligible_of_eventuallyLE ?_
    (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible (R+1))
  filter_upwards [Filter.eventually_ge_atTop 1] with i hi
  rw [Polynomial.eval_add,Polynomial.eval_one,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_add,Nat.cast_one]
  apply ENNReal.ofReal_le_ofReal
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ((Finset.expect_le_expect
    fun s _ ↦ pointwise D₀ A R s).trans ?_)
  rw [← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (peak_bound hi _) (by positivity)

theorem circular_iff (hl : Hard r) (hd : Small D₀ P)
    (N T : Polynomial ℕ) (hm : ∀ k, l k ≤ N.eval k)
    (ht : ∀ k i, (A k i).order ≤ T.eval k) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D₀ k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (target D₀ A R k)) := by
  rw [Cube.circular_iff D₀ A hl hd N T hm ht]
  have h := approximation D₀ A R
  constructor
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add h hc)
    intro i
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp
      ((le_abs_self _).trans (abs_sub_comm _ _).le))
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add h hc)
    intro i
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_abs_self _))

end FormalProof4FHE.LWE.GSWOneCircular.Sketch.Rectangle.Envelope
