import FormalProof4FHE.LWE.GSWOneCircularHintGramDivisorFamily

/-! # Turning an exposed diagonal into the desired cross term by a public row operation -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram.Moment.Divisor.Shear

variable {d n r : ℕ} [NeZero d] (A : Masks d n r) (H : Coeff r) (u v : Fin n)

def shift (c : ZMod d) (M : Masks d n r) : Masks d n r :=
  Matrix.of fun i a ↦ M i a + if i = v then c * M u a else 0

omit [NeZero d] in
theorem undo (hu : u ≠ v) (c : ZMod d) : shift u v (-c) (shift u v c A) = A := by
  ext i a
  by_cases h : i = v <;> simp [shift,hu,h]

def perm (hu : u ≠ v) (c : ZMod d) : Equiv.Perm (Masks d n r) where
  toFun := shift u v c
  invFun := shift u v (-c)
  left_inv M := undo M u v hu c
  right_inv M := by simpa using undo M u v hu (-c)

def product (i j : Fin n) :=
  ∑ t, (H t : ZMod d) * (A i t.1 * A j t.2)

def sym (i j : Fin n) := product A H i j + product A H j i

omit [NeZero d] in
theorem change (c : ZMod d) (i j : Fin n) (hij : i ≠ j) :
    sym (shift u v c A) H i j = sym A H i j +
      (if i = v then c * sym A H u j else 0) +
      (if j = v then c * sym A H u i else 0) := by
  by_cases hi : i = v
  · have hj : j ≠ v := fun h ↦ hij (hi.trans h.symm)
    simp only [sym,product,shift,Matrix.of_apply,ite_eq_left hi,ite_eq_right hj,
      add_zero,add_mul,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  by_cases hj : j = v
  · simp only [sym,product,shift,Matrix.of_apply,ite_eq_left hj,ite_eq_right hi,
      add_zero,add_mul,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp [sym,product,shift,hi,hj]

def ready (c : ZMod d) (w : ℕ) :=
  ∀ i, c * sym A H u i = if i = u then (w : ZMod d) else 0

omit [NeZero d] in
theorem unchanged (c : ZMod d) (w : ℕ) (h : ready A H u c w) (i j : Fin n) :
    mismatch (shift u v c A) H u v w i j = mismatch A H u v 0 i j := by
  by_cases hij : i < j
  · rw [mismatch,mismatch,ite_eq_left hij,ite_eq_left hij]
    have he := change A H u v c i j hij.ne
    rw [h i,h j] at he
    simp only [deviation,Nat.cast_zero,ite_self,sub_zero]
    unfold sym product at he
    apply congrArg LatticeCrypto.centeredRepr
    by_cases hi : i = v <;> by_cases hj : j = v <;>
      simp only [hi,hj,ite_true,ite_false,and_true,and_false] at he ⊢ <;>
      linear_combination he
  simp [mismatch,hij]

omit [NeZero d] in
theorem convert (c : ZMod d) (w E T : ℕ) (h : ready A H u c w)
    (hp : hit A H u v 0 E T) : hit (shift u v c A) H u v w E T := by
  simp only [hit,unchanged A H u v c w h]
  exact hp

variable (G : Masks d n r → Coeff r) (w E T : ℕ)

def exposed (M : Masks d n r) :=
  hit M (G M) u v 0 E T ∧ ∃ c, ready M (G M) u c w

def candidate (M : Masks d n r) (i : ℕ) := G (shift u v (-(i : ZMod d)) M)

instance (M : Masks d n r) (K : Coeff r) : Decidable (hit M K u v w E T) := by
  unfold hit
  infer_instance

def test (M : Masks d n r) (i : ℕ) : Bool :=
  decide (hit M (candidate u v G M i) u v w E T)

def choose (M : Masks d n r) :=
  match (List.range d).find? (test u v G w E T M) with
  | some i => candidate u v G M i
  | none => G M

def accepted (M : Masks d n r) :=
  hit M (choose u v G w E T M) u v w E T

theorem picked (hu : u ≠ v) (c : ZMod d)
    (hp : hit A (G A) u v 0 E T) (h : ready A (G A) u c w) :
    accepted u v G w E T (shift u v c A) := by
  have hx : test u v G w E T (shift u v c A) c.val = true := by
    simp only [test,candidate,ZMod.natCast_zmod_val,undo A u v hu]
    exact decide_eq_true (convert A _ u v c w E T h hp)
  unfold accepted choose
  split
  next i he =>
    have hh := List.find?_some he
    unfold test at hh
    exact of_decide_eq_true hh
  next he =>
    have hh := List.find?_eq_none.mp he _ (List.mem_range.mpr c.val_lt)
    simp [hx] at hh

theorem probability (hu : u ≠ v) :
    Pr[exposed u v G w E T | $ᵗ Masks d n r] ≤
      d * Pr[accepted u v G w E T | $ᵗ Masks d n r] := by
  let P := accepted u v G w E T
  let B := fun c : ZMod d ↦ fun M ↦ P (shift u v c M)
  have he (c : ZMod d) : Pr[B c | $ᵗ Masks d n r] = Pr[P | $ᵗ Masks d n r] := by
    have hh := evalDist_map_bijective_uniform_cross (α := Masks d n r) (β := Masks d n r)
      (perm u v hu c) (perm u v hu c).bijective
    rw [← probEvent_congr' (p := P) (q := P) (fun _ _ ↦ Iff.rfl) hh,probEvent_map]
    rfl
  refine le_trans (b := ∑ c, Pr[B c | $ᵗ Masks d n r]) ?_ ?_
  · refine le_trans ?_ (probEvent_exists_finset_le_sum Finset.univ ($ᵗ Masks d n r) B)
    apply probEvent_mono''
    rintro M ⟨hp,c,hc⟩
    exact ⟨c,Finset.mem_univ _,picked M u v G w E T hu c hp hc⟩
  simp only [he,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,P,le_refl]


theorem reachable {l b : ℕ} (hd : d = 2^l) (hw : w = 2^b)
    (x : ZMod d) (hx : ¬ w ∣ x.val) :
    ∃ c : ZMod d, c * (x + x) = w := by
  have hg := Nat.gcd_dvd_right x.val d
  conv at hg => rhs; rw [hd]
  obtain ⟨j,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hg
  have hj : j < b := by
    by_contra! h
    apply hx
    rw [hw]
    refine (Nat.pow_dvd_pow 2 h).trans ?_
    rw [← he]
    exact Nat.gcd_dvd_left _ _
  have hs : 2 * Nat.gcd x.val d ∣ w := by
    rw [he,hw,← pow_succ']
    exact Nat.pow_dvd_pow 2 hj
  obtain ⟨z,hz⟩ := hs
  have hb := congrArg (fun t : ℤ ↦ (t : ZMod d)) (Nat.gcd_eq_gcd_ab x.val d)
  simp only [Int.cast_natCast,Int.cast_mul,Int.cast_add,ZMod.natCast_zmod_val,
    ZMod.natCast_self,zero_mul,add_zero] at hb
  refine ⟨(z : ZMod d) * (Nat.gcdA x.val d : ZMod d),?_⟩
  rw [hz,Nat.cast_mul,Nat.cast_mul,hb,Nat.cast_ofNat]
  ring

def diagonal (M : Masks d n r) (K : Coeff r) (w E T : ℕ) :=
  weightCost K E + (1+n) ≤ T ∧
    (∀ i j, i ≠ j → sym M K i j = 0) ∧
    ∃ i, ¬ w ∣ (product M K i i).val

def swap (a : Fin n) (M : Masks d n r) : Masks d n r :=
  Matrix.of fun i j ↦ M (Equiv.swap u a i) j

omit [NeZero d] in
theorem swap_swap (a : Fin n) : swap u a (swap u a A) = A := by
  ext i j
  simp [swap]

def transposeRows (a : Fin n) : Equiv.Perm (Masks d n r) where
  toFun := swap u a
  invFun := swap u a
  left_inv M := swap_swap M u a
  right_inv M := swap_swap M u a

theorem expose {l b : ℕ} (hd : d = 2^l) (hw : w = 2^b)
    (hp : diagonal A H w E T) :
    ∃ a, exposed u v (fun _ ↦ H) w E T (swap u a A) := by
  obtain ⟨hc,hs,a,ha⟩ := hp
  obtain ⟨c,he⟩ := reachable w hd hw (product A H a a) ha
  have hz (i j : Fin n) (h : i ≠ j) : sym (swap u a A) H i j = 0 :=
    hs _ _ ((Equiv.swap u a).injective.ne h)
  refine ⟨a,⟨hc,?_⟩,c,?_⟩
  · have h0 : LatticeCrypto.centeredRepr (0 : ZMod d) = 0 :=
      Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (by
        simpa using TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := d) 0))
    have hm (i j : Fin n) : mismatch (swap u a A) H u v 0 i j = 0 := by
      by_cases hij : i < j
      · simp only [mismatch,ite_eq_left hij,deviation,Nat.cast_zero,ite_self,sub_zero]
        exact (congrArg LatticeCrypto.centeredRepr (hz i j hij.ne)).trans h0
      simp [mismatch,hij]
    simp only [hm,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,mul_zero]
    exact sq_nonneg _
  · intro i
    by_cases hi : i = u
    · subst i
      have heq : product (swap u a A) H u u = product A H a a := by
        simp [product,swap]
      simp only [ite_true,sym,heq,he]
    rw [ite_eq_right hi,hz _ _ (Ne.symm hi),mul_zero]

def route (a : Fin n) (M : Masks d n r) := G (swap u a M)

def localTest (M : Masks d n r) (a : Fin n) : Bool :=
  decide (hit M (choose u v (route u G a) w E T M) u v w E T)

def search (M : Masks d n r) :=
  match (List.finRange n).find? (localTest u v G w E T M) with
  | some a => choose u v (route u G a) w E T M
  | none => G M

def success (M : Masks d n r) := hit M (search u v G w E T M) u v w E T

omit [NeZero d] in
theorem dominates (a : Fin n) (h : accepted u v (route u G a) w E T A) :
    success u v G w E T A := by
  have ht : localTest u v G w E T A a = true := decide_eq_true h
  unfold success search
  split
  next i he =>
    have hh := List.find?_some he
    unfold localTest at hh
    exact of_decide_eq_true hh
  next he =>
    have hh := List.find?_eq_none.mp he a (by simp)
    simp [ht] at hh

theorem reduction {l b : ℕ} (hd : d = 2^l) (hw : w = 2^b) (hu : u ≠ v) :
    Pr[fun M ↦ diagonal M (G M) w E T | $ᵗ Masks d n r] ≤
      (n:ℝ≥0∞) * (d * Pr[success u v G w E T | $ᵗ Masks d n r]) := by
  let P := fun a ↦ exposed u v (route u G a) w E T
  let B := fun a (M : Masks d n r) ↦ P a (swap u a M)
  have he (a : Fin n) : Pr[B a | $ᵗ Masks d n r] = Pr[P a | $ᵗ Masks d n r] := by
    have hh := evalDist_map_bijective_uniform_cross (α := Masks d n r) (β := Masks d n r)
      (transposeRows u a) (transposeRows u a).bijective
    rw [← probEvent_congr' (p := P a) (q := P a) (fun _ _ ↦ Iff.rfl) hh,probEvent_map]
    rfl
  refine le_trans (b := ∑ a, Pr[B a | $ᵗ Masks d n r]) ?_ ?_
  · refine le_trans ?_ (probEvent_exists_finset_le_sum Finset.univ ($ᵗ Masks d n r) B)
    apply probEvent_mono''
    intro M hm
    obtain ⟨a,ha⟩ := expose M (G M) u v w E T hd hw hm
    refine ⟨a,Finset.mem_univ _,?_⟩
    simpa only [B,P,exposed,route,swap_swap] using ha
  · refine le_trans (b := ∑ _ : Fin n, (d:ℝ≥0∞) *
        Pr[success u v G w E T | $ᵗ Masks d n r]) (Finset.sum_le_sum fun a _ ↦ ?_)
      (by simp [nsmul_eq_mul])
    rw [he]
    refine (probability u v (route u G a) w E T hu).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    apply probEvent_mono''
    intro M
    exact dominates M u v G w E T a

open Recycle

omit [NeZero d] in
theorem exists_diagonal (M : Recycle.Table (Vec d n) r)
    (hc : Tensor.Difference.coversAll M) (ht : r*r*(E*E) + (1+n) ≤ T)
    (hw : 1 < w) (hd : 1 < d) (u : Fin n) :
    ∃ K, diagonal (rows M) K w E T := by
  obtain ⟨K,hk,he⟩ := exists_exact u u 1 M hc E T ht
  have hp (i j : Fin n) : product (rows M) K i j =
      if i = u ∧ j = u then 1 else 0 := by
    simpa only [product,Nat.cast_one] using sub_eq_zero.mp (he i j)
  refine ⟨K,hk,?_,u,?_⟩
  · intro i j hij
    have h : ¬(i = u ∧ j = u) := fun h ↦ hij (h.1.trans h.2.symm)
    have h' : ¬(j = u ∧ i = u) := fun h ↦ hij (h.2.trans h.1.symm)
    simp [sym,hp,h,h']
  · have hv : (1 : ZMod d).val = 1 := by
      simpa using (ZMod.val_natCast_of_lt hd)
    simpa [hp,hv] using (not_le_of_gt hw : ¬w ≤ 1) ∘ (Nat.le_of_dvd (by decide : 0 < 1))

def missing (w E T : ℕ) (M : Masks d n r) := ¬ ∃ K, diagonal M K w E T

theorem available {b k : ℕ} (hd : d = 2^b) (hr : r = b*n + 2*k)
    (ht : r*r*(E*E) + (1+n) ≤ T) (hw : 1 < w) (hd' : 1 < d) (u : Fin n) :
    Pr[missing w E T | $ᵗ Masks d n r].toReal ≤ ((2:ℝ)^k)⁻¹ := by
  classical
  have hh := evalDist_map_bijective_uniform_cross (α := Recycle.Table (Vec d n) r)
    (β := Masks d n r) rows rows.bijective
  rw [← probEvent_congr' (p := missing w E T) (q := missing w E T)
    (fun _ _ ↦ Iff.rfl) hh,probEvent_map]
  refine (Tensor.Difference.failure (fun A : Recycle.Table (Vec d n) r ↦ missing w E T (rows A))
    (fun A ha hn ↦ hn (exists_diagonal w E T A ha ht hw hd' u))).trans ?_
  simp only [Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card,hd,Nat.cast_pow,
    Nat.cast_ofNat,← pow_mul,hr]
  rw [pow_add, ← div_div, div_self (by positivity), Real.sqrt_div (by norm_num), Real.sqrt_one]
  rw [Nat.mul_comm 2 k, pow_mul,Real.sqrt_sq (by positivity)]
  exact le_of_eq (one_div _)

open IntervalCover GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem abundance : ∀ᶠ k in Filter.atTop,
    Pr[missing (target k) (narrowPrecision k) (allowance k) | $ᵗ Input k].toReal ≤
      ((2:ℝ)^k)⁻¹ := by
  filter_upwards [eventually_fits] with k hk
  have he : 0 < extra k := Nat.clog_pos (by decide) (by unfold Mixed.Normal.base; omega)
  exact available _ _ _ (b := exponent k) rfl rfl (budget hk)
    (one_lt_pow₀ (by decide) (by omega : 2 * bits k + extra k ≠ 0))
    (one_lt_pow₀ (by decide) (by unfold exponent; omega : exponent k ≠ 0)) (first k)

attribute [local irreducible] small samples target allowance

variable (F : ∀ k, Propose k)

def works (k : ℕ) (M : Input k) :=
  diagonal M (F k M) (target k) (narrowPrecision k) (allowance k)

set_option maxHeartbeats 700000 in
def algorithm (k : ℕ) : Propose k :=
  search (first k) (second k) (F k) (target k) (narrowPrecision k) (allowance k)

noncomputable def loss (P : Polynomial ℕ) :=
  P * (2 * (Polynomial.X + 1)^5) * auxPoly

theorem rate (k : ℕ) (P : Polynomial ℕ) :
    ((P.eval k:ℕ):ℝ) * Pr[works F k | $ᵗ Input k].toReal ≤
      (((loss P).eval k:ℕ):ℝ) * Pr[solves (algorithm F) k | $ᵗ Input k].toReal := by
  have hh := reduction (first k) (second k) (F k) (target k) (narrowPrecision k) (allowance k)
    (l := exponent k) (b := 2 * bits k + extra k) (by unfold small; rfl)
    (by unfold target; rfl) (distinct k)
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) probEvent_ne_top)) hh
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast] at hm
  refine (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (P.eval k))).trans ?_
  have he : (loss P).eval k = P.eval k * dimension k * auxPoly.eval k := by
    simp only [loss,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,Tensor.dim_eq,scale]
  rw [he,Nat.cast_mul (P.eval k * dimension k) (auxPoly.eval k),
    Nat.cast_mul (P.eval k) (dimension k),← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Nat.cast_le.mpr (polynomial k)

theorem circular (P : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop,
      1 ≤ ((P.eval k:ℕ):ℝ) * Pr[works F k | $ᵗ Input k].toReal)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (binaryGap
      (IntervalCover.plan (r := fun a ↦ trials (loss P) a * samples a)
        (solver (r := samples) (build (algorithm F)) (loss P))) (WeakCompiler.candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine Divisor.circular (algorithm F) (loss P) D ?_ hz hc
  filter_upwards [hp] with k hk
  exact hk.trans (rate F k P)

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram.Moment.Divisor.Shear
