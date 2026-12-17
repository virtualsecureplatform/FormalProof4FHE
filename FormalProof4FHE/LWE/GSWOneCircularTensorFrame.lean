import Mathlib.LinearAlgebra.Matrix.Gershgorin
import FormalProof4FHE.LWE.GSWOneCircularTensorFamily

/-! # Rounding public relations between products of helper masks -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame
open Recycle Carry Fraction

variable {q n r m : ℕ} [NeZero q] (A : Recycle.Table (Vec q n) r)

abbrev Coeff (r : ℕ) := Index r → ℤ

def imageAt (x : Coeff r) (i j : Fin n) : ZMod q :=
  ∑ t, (x t : ZMod q) * (A t.1 i * A t.2 j)

structure Plan (r m : ℕ) where
  start : Coeff r
  rel : Fin m → Coeff r
  num : Fin m → ℤ
  den : ℕ

variable (P : Plan r m)

def reduce : Coeff r := fun t ↦
  P.start t - ∑ a, P.num a / (P.den : ℤ) * P.rel a t

def cost : ℕ := ∑ t, ∑ a, (P.rel a t).natAbs

omit [NeZero q] in
theorem unchanged (h : ∀ a i j, imageAt A (P.rel a) i j = 0) (i j : Fin n) :
    imageAt A (reduce P) i j = imageAt A P.start i j := by
  simp only [imageAt, reduce, Int.cast_sub, Int.cast_sum, Int.cast_mul,
    sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ (α := Index r)) (t := Finset.univ (α := Fin m))]
  simp only [← Finset.mul_sum, show ∀ a, (∑ t, (P.rel a t : ZMod q) *
    (A t.1 i * A t.2 j)) = 0 from fun a ↦ h a i j, mul_zero,
    Finset.sum_const_zero, sub_zero]

theorem short (hd : 0 < P.den)
    (hs : ∀ t, (P.den : ℤ) * P.start t = ∑ a, P.num a * P.rel a t) :
    (∑ t, (reduce P t).natAbs) ≤ cost P := by
  unfold cost
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have he : (P.den : ℤ) * reduce P t =
      ∑ a, P.num a % (P.den : ℤ) * P.rel a t := by
    rw [reduce, mul_sub, hs, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Int.emod_def]
    ring
  apply le_of_mul_le_mul_left _ hd
  rw [← Int.natAbs_natCast P.den, ← Int.natAbs_mul, he, Int.natAbs_natCast, Finset.mul_sum]
  refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [Int.natAbs_mul]
  apply Nat.mul_le_mul_right
  have := Int.emod_nonneg (P.num a) (show (P.den : ℤ) ≠ 0 by omega)
  have := Int.emod_lt_of_pos (P.num a) (show 0 < (P.den : ℤ) by omega)
  omega

def raw (i j : Fin n) : ℤ :=
  ∑ t, reduce P t * (lift (A t.1 i) * lift (A t.2 j))

def build (u v : Fin n) (W : ℕ) : Certificate n r :=
  ⟨fun t ↦ ⟨reduce P t,0⟩, 0, 0,
    fun i j ↦ (raw A P i j - (if i = u ∧ j = v then (W:ℤ) else 0)) / (q:ℤ)⟩

structure Valid (u v : Fin n) (W E T : ℕ) : Prop where
  positive : 0 < P.den
  span : ∀ t, (P.den : ℤ) * P.start t = ∑ a, P.num a * P.rel a t
  kernel : ∀ a i j, imageAt A (P.rel a) i j = 0
  target : ∀ i j, imageAt A P.start i j = if i = u ∧ j = v then (W : ZMod q) else 0
  budget : cost P * (E*E) + 1 + n ≤ T

theorem passes {u v : Fin n} {W E T : ℕ} (h : Valid A P u v W E T) :
    Pass (rows A,0) (build A P u v W) u v W E T := by
  have he (i j : Fin n) : delta (rows A,0) (build A P u v W) u v W i j = 0 := by
    have hd : (q:ℤ) ∣ raw A P i j - (if i = u ∧ j = v then (W:ℤ) else 0) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
      simp only [raw, Int.cast_sum, Int.cast_mul, cast_lift]
      rw [← imageAt, unchanged A P h.kernel, h.target]
      split <;> simp
    have ht : tensor (rows A,0) (build A P u v W).digits i j = (q:ℤ) * raw A P i j := by
      simp only [tensor, build, coeff, add_zero, raw, Finset.mul_sum, mul_assoc,
        show ∀ a i, rows A i a = A a i from fun _ _ ↦ rfl]
    rw [delta, ht]
    simp only [build, Pi.zero_apply, ite_self, sub_zero]
    rw [sq, mul_assoc (q:ℤ) (q:ℤ), Int.mul_ediv_cancel_of_dvd hd]
    split <;> ring
  have hb := (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right (E*E) (short P h.positive h.span)) 1) n).trans h.budget
  simp only [Pass, he, Int.natAbs_zero, Finset.sum_const_zero, add_zero]
  simp only [Int.natAbs_zero, add_zero, charge, build, zero_mul, ← Finset.sum_mul]
  nlinarith [Nat.mul_le_mul_left q hb]

def fromMatrix (x : Coeff r) (B : Matrix (Index r) (Index r) ℤ) : Plan r (r*r) where
  start := x
  rel a t := B t (finProdFinEquiv.symm a)
  num a := B.det * (B.adjugate.mulVec x) (finProdFinEquiv.symm a)
  den := (B.det * B.det).natAbs

theorem fromMatrix_span (x : Coeff r) (B : Matrix (Index r) (Index r) ℤ) (t : Index r) :
    ((fromMatrix x B).den : ℤ) * x t =
      ∑ a, (fromMatrix x B).num a * (fromMatrix x B).rel a t := by
  have he : B.mulVec (B.adjugate.mulVec x) = B.det • x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have ht := congrFun he t
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at ht
  simp only [fromMatrix, Int.natCast_natAbs, abs_of_nonneg (mul_self_nonneg B.det)]
  rw [mul_assoc, ← ht, Finset.mul_sum]
  exact Fintype.sum_equiv finProdFinEquiv _ _ fun a ↦ by simp [Matrix.mulVec, dotProduct]; ring

theorem fromMatrix_positive (x : Coeff r) (B : Matrix (Index r) (Index r) ℤ)
    (h : B.det ≠ 0) : 0 < (fromMatrix x B).den :=
  Int.natAbs_pos.mpr (mul_ne_zero h h)

theorem matrix_passes (x : Coeff r) (B : Matrix (Index r) (Index r) ℤ)
    (u v : Fin n) (W E T : ℕ) (hd : B.det ≠ 0)
    (hk : ∀ a i j, imageAt A (fun t ↦ B t a) i j = 0)
    (ht : ∀ i j, imageAt A x i j = if i = u ∧ j = v then (W : ZMod q) else 0)
    (hb : cost (fromMatrix x B) * (E*E) + 1 + n ≤ T) :
    Pass (rows A,0) (build A (fromMatrix x B) u v W) u v W E T :=
  passes A _ ⟨fromMatrix_positive x B hd, fromMatrix_span x B,
    fun a ↦ hk (finProdFinEquiv.symm a), ht, hb⟩

omit [NeZero q] in
theorem start_of_solutions (x y : Fin r → ℤ) (u v : Fin n) (W : ℕ)
    (hx : ∀ i, ∑ a, (x a : ZMod q) * A a i = if i = u then 1 else 0)
    (hy : ∀ j, ∑ b, (y b : ZMod q) * A b j = if j = v then (W : ZMod q) else 0)
    (i j : Fin n) :
    imageAt A (fun t ↦ x t.1 * y t.2) i j =
      if i = u ∧ j = v then (W : ZMod q) else 0 := by
  have hh := congrArg₂ (· * ·) (hx i) (hy j)
  simp only [Finset.sum_mul, Finset.mul_sum] at hh
  rw [imageAt, Fintype.sum_prod_type, Finset.sum_comm]
  refine Eq.trans ?_ (hh.trans ?_)
  · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [Int.cast_mul]
      ring
  · by_cases hi : i = u <;> by_cases hj : j = v <;> simp [hi,hj]

theorem exists_matrix (ha : Function.Surjective (LeftoverHash.binarySubsetSum A)) :
    ∃ B : Matrix (Index r) (Index r) ℤ, B.det ≠ 0 ∧
      (∀ a i j, imageAt A (fun t ↦ B t a) i j = 0) ∧
      ∀ t a, (B t a).natAbs ≤ r*r+2 := by
  let d : ℤ := (r:ℤ)*r + 2
  choose x hx using fun a : Index r ↦ ha (fun i ↦ (d : ZMod q) * A a.1 i)
  choose y hy using fun a : Index r ↦ ha (A a.2)
  let f (t a : Index r) := bit (x a) t.1 * bit (y a) t.2
  have hf (t a : Index r) : f t a = 0 ∨ f t a = 1 := by
    unfold f bit
    split <;> split <;> norm_num
  let B : Matrix (Index r) (Index r) ℤ := Matrix.of fun t a ↦
    (if t = a then d else 0) - f t a
  refine ⟨B, ?_, ?_, ?_⟩
  · let C := B.map (Int.castRingHom ℝ)
    have hn : C.det ≠ 0 := by
      apply det_ne_zero_of_sum_col_lt_diag
      intro a
      have hu : ∑ t ∈ Finset.univ.erase a, ‖C t a‖ ≤ (r:ℝ)*r := by
        refine le_trans (b := ∑ _t ∈ Finset.univ.erase a, (1:ℝ))
          (Finset.sum_le_sum fun t ht ↦ ?_) ?_
        · have hne := (Finset.mem_erase.mp ht).1
          rcases hf t a with h|h <;> simp [C, B, hne, h]
        · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a _)
            (fun _ _ _ ↦ by norm_num)).trans (by simp [Index])
      refine hu.trans_lt ?_
      rcases hf a a with h|h <;> simp [C, B, d, h, Real.norm_eq_abs] <;>
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    intro hz
    apply hn
    rw [show C = (Int.castRingHom ℝ).mapMatrix B from rfl, ← RingHom.map_det, hz, map_zero]
  · intro a i j
    have hxy : imageAt A (fun t ↦ f t a) i j =
        (d : ZMod q) * A a.1 i * A a.2 j := by
      have h := congrArg₂ (· * ·) (congrFun (hx a) i) (congrFun (hy a) j)
      rw [← linear_cast, ← linear_cast] at h
      rw [← h]
      simp only [imageAt, f, Index, Fintype.sum_prod_type, linearLift, Int.cast_sum,
        Int.cast_mul, cast_lift, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [imageAt] at hxy
    simp only [imageAt, B, Matrix.of_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
      hxy, apply_ite Int.cast, Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, mul_assoc, sub_self]
  · intro t a
    simp only [B, Matrix.of_apply, d]
    have := hf t a
    have he : (r:ℤ)*r = ((r*r:ℕ):ℤ) := by push_cast; rfl
    rw [he]
    split <;> omega

open WeakCompiler (candidate)
open IntervalCover Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open StoredParity (Candidate)
open scoped Classical

def missingMatrix (k : ℕ) (X : Columns k) : Prop :=
  ¬ ∃ B : Matrix (Index (width k)) (Index (width k)) ℤ, B.det ≠ 0 ∧
    (∀ a i j, imageAt X (fun t ↦ B t a) i j = 0) ∧
    ∀ x, cost (fromMatrix x B) * (narrowPrecision k * narrowPrecision k)
      + 1 + dimension k ≤ precision k

theorem available : ∀ᶠ k in Filter.atTop,
    Pr[missingMatrix k | $ᵗ Columns k].toReal ≤ ((2:ℝ)^k)⁻¹ := by
  let t : Polynomial ℕ := Polynomial.X + 1
  let w := widthPoly * widthPoly
  filter_upwards [eventually_ready, eventually_polynomial_lt
    (w * (w * (w + 2)) * (t^4 * t^4) + 1 + 2*t^5)] with k hk hp
  refine (failure_bound (missingMatrix k) (fun A ha hn ↦ hn ?_)).trans ?_
  · obtain ⟨B,hd,hk',hb⟩ := exists_matrix A ha
    refine ⟨B,hd,hk',fun x ↦ ?_⟩
    have hc : cost (fromMatrix x B) ≤
        width k * width k * (width k * width k * (width k * width k + 2)) := by
      unfold cost
      refine le_trans (b := ∑ _ : Index (width k), ∑ _ : Fin (width k * width k),
        (width k * width k + 2)) (Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ hb i (finProdFinEquiv.symm j)) ?_
      simp [Index]
    have h : k ≤ scale k ^ 2 - 4 * bits k := by
      have hb' := hk.2
      unfold scale at *
      nlinarith [Nat.sub_add_cancel (show 4 * bits k ≤ (k+1)^2 by nlinarith)]
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) _) _).trans
      (le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) h))
    simpa only [t, w, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, width_eval,
      narrowPrecision, dim_eq, scale] using hp.le
  · simp only [Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow,
      width, modulus, Nat.cast_ofNat, ← pow_mul]
    exact scaled_loss _ _

variable {widthAt countAt : ℕ → ℕ}
    (H : ∀ k, Masks k (widthAt k) → Plan (widthAt k) (countAt k))

def compile (k : ℕ) (B : Masks k (widthAt k)) :=
  build (rows.symm B) (H k B) (first k) (second k) (2^levelAt k)

def good (k : ℕ) (B : Masks k (widthAt k)) :=
  Valid (rows.symm B) (H k B) (first k) (second k) (2^levelAt k)
    (narrowPrecision k) (precision k)

noncomputable def rate (k : ℕ) :=
  Pr[good H k | $ᵗ Masks k (widthAt k)].toReal

theorem rate_le (k : ℕ) : rate H k ≤ passRate (compile H) k := by
  apply ENNReal.toReal_mono probEvent_ne_top
  apply probEvent_mono
  intro B _ h
  exact passes (rows.symm B) (H k B) h

theorem circular (F : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ ((F.eval k:ℕ):ℝ) * rate H k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (binaryGap
      (IntervalCover.plan (r := fun u ↦ trials F u * widthAt u)
        (IntervalCover.solve (compile H) F)) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  apply circular_of_certificates (compile H) F D _ hz hc
  filter_upwards [hp] with k hk
  exact hk.trans (mul_le_mul_of_nonneg_left (rate_le H k) (by positivity))

end FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame
