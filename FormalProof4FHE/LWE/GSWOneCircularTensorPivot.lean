import FormalProof4FHE.LWE.GSWOneCircularTensorFrame

/-! # Computing the initial tensor by row elimination over a power of two -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame.Pivot
open Recycle Fraction

variable {n r q : ℕ} [NeZero q]
  (A : Matrix (Fin n) (Fin r) (ZMod q))
  (R : Matrix (Fin r) (Fin n) (ZMod q))

def remMat := 1 - A * R

def choices (i : Fin n) :=
  Finset.univ.filter fun b ↦ ((remMat A R * A) i b).val % 2 = 1

def step (i : Fin n) (b : Fin r) :=
  R + (1 - R * A) * Matrix.single b i ((remMat A R * A) i b)⁻¹ * remMat A R

def compute : ℕ → Matrix (Fin r) (Fin n) (ZMod q)
  | 0 => 0
  | l+1 =>
    let S := compute l
    if h : l < n then
      let i : Fin n := ⟨l,h⟩
      if e : (choices A S i).Nonempty then step A S i ((choices A S i).min' e) else S
    else S

omit [NeZero q] in
theorem update (i : Fin n) (b : Fin r) (u v : Fin n) :
    remMat A (step A R i b) u v = remMat A R u v -
      (remMat A R * A) u b * ((remMat A R * A) i b)⁻¹ * remMat A R i v := by
  have he : A * (1 - R * A) = remMat A R * A := by
    rw [remMat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  unfold step
  rw [remMat, Matrix.mul_add, ← sub_sub, ← Matrix.mul_assoc A, ← Matrix.mul_assoc A, he,
    Matrix.sub_apply]
  change remMat A R u v - _ = _
  congr 1
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul, mul_ite]

theorem found {L : ℕ} (hq : q = 2^L) (hl : 0 < L)
    (ha : Function.Surjective (LeftoverHash.binarySubsetSum (rows.symm A)))
    (i : Fin n) (hd : remMat A R i i = 1) : (choices A R i).Nonempty := by
  obtain ⟨x,hx⟩ := ha (fun j ↦ if j = i then 1 else 0)
  let v : Vec q r := fun a ↦ if x a then 1 else 0
  have hv : A.mulVec v = fun j ↦ if j = i then 1 else 0 := by
    rw [← hx]
    funext j
    simp only [mulVec, dotProduct, v, LeftoverHash.binarySubsetSum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by cases x a <;> simp; rfl
  have h1 : ∑ a, (remMat A R * A) i a * v a = 1 := by
    change ((remMat A R * A).mulVec v) i = _
    rw [← Matrix.mulVec_mulVec, hv]
    simp [Matrix.mulVec, dotProduct, mul_ite, hd]
  have h2 : 2 ∣ q := hq.symm ▸ dvd_pow_self 2 (by omega : L ≠ 0)
  let f := ZMod.castHom h2 (ZMod 2)
  by_contra hn
  have hz (a : Fin r) : f ((remMat A R * A) i a) = 0 := by
    have hm : ((remMat A R * A) i a).val % 2 ≠ 1 :=
      fun he ↦ hn ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
    have he : 2 ∣ ((remMat A R * A) i a).val := Nat.dvd_of_mod_eq_zero (by omega)
    rw [← ZMod.natCast_zmod_val ((remMat A R * A) i a), map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr he
  have h := congrArg f h1
  simp [map_sum,hz] at h

theorem invariant {L : ℕ} (hq : q = 2^L) (hl : 0 < L)
    (ha : Function.Surjective (LeftoverHash.binarySubsetSum (rows.symm A)))
    (l : ℕ) (h : l ≤ n) :
    (∀ u v : Fin n, u.val < l → remMat A (compute A l) u v = 0) ∧
    (∀ u v : Fin n, l ≤ v.val → remMat A (compute A l) u v = (1 : Matrix _ _ _) u v) := by
  induction l with
  | zero => simp [compute, remMat]
  | succ l ih =>
    obtain ⟨old,rest⟩ := ih (by omega)
    let i : Fin n := ⟨l,h⟩
    have hd : remMat A (compute A l) i i = 1 := by
      rw [rest i i le_rfl,Matrix.one_apply_eq]
    have hn := found A (compute A l) hq hl ha i hd
    let b := (choices A (compute A l) i).min' hn
    have ho : ((remMat A (compute A l) * A) i b).val % 2 = 1 :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hn)).2
    have hu : IsUnit ((remMat A (compute A l) * A) i b) := by
      let z := (remMat A (compute A l) * A) i b
      change IsUnit z
      have hcop : Nat.Coprime z.val q := by
        conv_rhs => rw [hq]
        exact (Nat.odd_iff.mpr ho).coprime_two_right.pow_right L
      simpa using (ZMod.isUnit_iff_coprime z.val q).mpr hcop
    have hs : compute A (l+1) = step A (compute A l) i b := by
      rw [compute, dite_eq_left (show l < n from h), dite_eq_left hn]
    rw [hs]
    constructor
    · intro u v hv
      rw [update]
      by_cases e : u = i
      · subst u
        rw [mul_comm _ (_⁻¹), ZMod.inv_mul_of_unit _ hu, one_mul, sub_self]
      have hu' : u.val < l := by
        have : u.val ≠ l := fun he ↦ e (Fin.ext he)
        omega
      have hz : (remMat A (compute A l) * A) u b = 0 := by
        simp [Matrix.mul_apply, fun j ↦ old u j hu']
      rw [old u v hu', hz, zero_mul, zero_mul, sub_zero]
    · intro u v hv
      have he : i ≠ v := fun e ↦ by have : l = v.val := congrArg Fin.val e; omega
      rw [update, rest u v (by omega), rest i v (by omega), Matrix.one_apply_ne he,
        mul_zero, sub_zero]

theorem right_inverse {L : ℕ} (hq : q = 2^L) (hl : 0 < L)
    (ha : Function.Surjective (LeftoverHash.binarySubsetSum (rows.symm A))) :
    A * compute A n = 1 := by
  have he : remMat A (compute A n) = 0 := by
    ext u v
    exact (invariant A hq hl ha n le_rfl).1 u v u.isLt
  exact (sub_eq_zero.mp he).symm

def start (u v : Fin n) (W : ℕ) : Coeff r := fun t ↦
  Carry.lift (compute A n t.1 u) * Carry.lift ((W : ZMod q) * compute A n t.2 v)

theorem target (hi : A * compute A n = 1) (u v : Fin n) (W : ℕ) (i j : Fin n) :
    imageAt (rows.symm A) (start A u v W) i j =
      if i = u ∧ j = v then (W : ZMod q) else 0 := by
  refine start_of_solutions (rows.symm A) (fun a ↦ Carry.lift (compute A n a u))
    (fun b ↦ Carry.lift ((W : ZMod q) * compute A n b v)) u v W ?_ ?_ i j
  · intro a
    simp only [Carry.cast_lift]
    rw [← Matrix.one_apply, ← hi, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · intro b
    have hb := congrArg (fun M : Matrix (Fin n) (Fin n) (ZMod q) ↦ M b v) hi
    simp only [Matrix.mul_apply, Matrix.one_apply] at hb
    simp only [Carry.cast_lift, mul_assoc, ← Finset.mul_sum]
    have he : (∑ a, compute A n a v * rows.symm A a b) = if b = v then 1 else 0 :=
      (Finset.sum_congr rfl fun a _ ↦ mul_comm _ _).trans hb
    rw [he]
    split <;> simp

open WeakCompiler (candidate)
open IntervalCover Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

abbrev Input (k : ℕ) := Masks k (width k)
abbrev Square (k : ℕ) := Matrix (Index (width k)) (Index (width k)) ℤ

variable (H : ∀ k, Input k → Square k)

def proposal (k : ℕ) (M : Input k) :=
  fromMatrix (start M (first k) (second k) (2^levelAt k)) (H k M)

def fit (k : ℕ) (M : Input k) :=
  (H k M).det ≠ 0 ∧
  (∀ a i j, imageAt (rows.symm M) (fun t ↦ H k M t a) i j = 0) ∧
  cost (fromMatrix 0 (H k M)) * (narrowPrecision k * narrowPrecision k)
    + 1 + dimension k ≤ precision k

theorem sufficient (k : ℕ) (X : Columns k)
    (ha : Function.Surjective (LeftoverHash.binarySubsetSum X))
    (hf : fit H k (rows X)) :
    good (widthAt := width) (countAt := fun k ↦ width k * width k) (proposal H) k (rows X) := by
  have hi := right_inverse (rows X) (L := scale k ^ 2)
    (by unfold modulus; rfl) (by unfold scale; positivity) ha
  exact ⟨fromMatrix_positive _ _ hf.1, fromMatrix_span _ _,
    fun a ↦ hf.2.1 (finProdFinEquiv.symm a), target _ hi _ _ _, hf.2.2⟩

noncomputable def success (k : ℕ) := Pr[fit H k | $ᵗ Input k].toReal

theorem comparison (k : ℕ) : success H k ≤
    rate (widthAt := width) (countAt := fun k ↦ width k * width k) (proposal H) k +
      ((2:ℝ)^k)⁻¹ := by
  let F := good (widthAt := width) (countAt := fun k ↦ width k * width k) (proposal H) k
  let Bad := fun X : Columns k ↦ fit H k (rows X) ∧ ¬ F (rows X)
  have hbnd : Pr[Bad | $ᵗ Columns k].toReal ≤ ((2:ℝ)^k)⁻¹ := by
    refine (failure_bound Bad (fun X ha h ↦ h.2 (sufficient H k X ha h.1))).trans ?_
    simp only [Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow,
      width, modulus, Nat.cast_ofNat, ← pow_mul]
    exact scaled_loss _ _
  have he (P : Input k → Prop) : Pr[P | $ᵗ Input k] =
      Pr[fun X ↦ P (rows X) | $ᵗ Columns k] := by
    have hh := evalDist_map_bijective_uniform_cross (α := Columns k) (β := Input k)
      rows rows.bijective
    rw [← probEvent_congr' (p := P) (q := P) (fun _ _ ↦ Iff.rfl) hh, probEvent_map]
  unfold success rate
  rw [he, he]
  have hu := probEvent_or_le ($ᵗ Columns k) (fun X ↦ F (rows X)) Bad
  refine le_trans ?_ (add_le_add le_rfl hbnd)
  rw [← ENNReal.toReal_add probEvent_ne_top probEvent_ne_top]
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨probEvent_ne_top,probEvent_ne_top⟩)
  refine le_trans ?_ hu
  apply probEvent_mono
  intro X _ h
  exact or_iff_not_imp_left.mpr (fun hn ↦ ⟨h,hn⟩)

theorem circular_of_relations (P : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop, 2 ≤ ((P.eval k:ℕ):ℝ) * success H k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (binaryGap
      (IntervalCover.plan (r := fun u ↦ trials P u * width u)
        (IntervalCover.solve (r := width) (compile (widthAt := width)
          (countAt := fun k ↦ width k * width k) (proposal H)) P)) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine circular (widthAt := width) (countAt := fun k ↦ width k * width k)
    (proposal H) P D ?_ hz hc
  filter_upwards [hp, eventually_polynomial_lt P] with k hh ht
  have hsmall : ((P.eval k:ℕ):ℝ) * ((2:ℝ)^k)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast ht.le
  have h := mul_le_mul_of_nonneg_left (comparison H k) (Nat.cast_nonneg (α := ℝ) (P.eval k))
  linarith

end FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame.Pivot
