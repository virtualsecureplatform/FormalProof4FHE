import FormalProof4FHE.LWE.GSWOneCircularHintGramShear

/-! # Public row corrections with a squared error allowance -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram.Moment.Divisor.Row
open Shear

variable {d n r : ℕ} [NeZero d] (A : Masks d n r) (H : Coeff r)
  (u v : Fin n) (w E T : ℕ)

def factor (s : (ZMod d)ˣ) (i : Fin n) : ZMod d := if i = v then s.val else 1

def scaleRows (s : (ZMod d)ˣ) (nCols : ℕ) : Equiv.Perm (Masks d n nCols) where
  toFun M := Matrix.of fun i j ↦ factor v s i * M i j
  invFun M := Matrix.of fun i j ↦ factor v s⁻¹ i * M i j
  left_inv M := by
    ext i j
    by_cases h : i = v <;> simp [factor,h,← mul_assoc]
  right_inv M := by
    ext i j
    by_cases h : i = v <;> simp [factor,h,← mul_assoc]

def discrepancy (s : (ZMod d)ˣ) (c : ZMod d) (i j : Fin n) :=
  factor v s i * factor v s j * sym A H i j +
    (if i = v then c * sym A H u j - (if j = u then (w:ZMod d) else 0) else 0) +
    (if j = v then c * sym A H u i - (if i = u then (w:ZMod d) else 0) else 0)

def energy (s : (ZMod d)ˣ) (c : ZMod d) :=
  ∑ i, ∑ j, if i = j then (0:ℤ) else
    LatticeCrypto.centeredRepr (discrepancy A H u v w s c i j) ^ 2

def fits (s : (ZMod d)ˣ) (c : ZMod d) :=
  weightCost H E + (1+n) ≤ T ∧
    9 * n * energy A H u v w s c ≤ ((4 * (T - (weightCost H E + (1+n))) : ℕ) : ℤ)^2

variable (s : (ZMod d)ˣ) (c : ZMod d)

omit [NeZero d] in
theorem scaled (i j : Fin n) :
    sym (scaleRows v s r A) H i j = factor v s i * factor v s j * sym A H i j := by
  have hp (a b : Fin n) : product (scaleRows v s r A) H a b =
      factor v s a * factor v s b * product A H a b := by
    simp only [product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change (H t : ZMod d) * (factor v s a * A a t.1 * (factor v s b * A b t.2)) = _
    ring
  rw [sym,hp,hp,sym]
  ring

omit [NeZero d] in
theorem matched (hu : u ≠ v) (i j : Fin n) (h : i ≠ j) :
    let M := shift u v c (scaleRows v s r A)
    deviation M H u v w i j + deviation M H u v w j i = discrepancy A H u v w s c i j := by
  have he := change (scaleRows v s r A) H u v c i j h
  rw [scaled,scaled,scaled] at he
  simp only [discrepancy,deviation]
  unfold sym product at he ⊢
  by_cases hi : i = v
  · have hj : j ≠ v := fun hj ↦ h (hi.trans hj.symm)
    simp only [factor,hi,hu,hj,ite_true,ite_false,and_true,and_false,one_mul] at he ⊢
    linear_combination he
  by_cases hj : j = v
  · simp only [factor,hi,hu,hj,ite_true,ite_false,and_true,and_false,one_mul] at he ⊢
    linear_combination he
  simp only [hi,hj,ite_false,and_false] at he ⊢
  linear_combination he

omit [NeZero d] in
theorem symmetric (i j : Fin n) :
    discrepancy A H u v w s c i j = discrepancy A H u v w s c j i := by
  unfold discrepancy sym
  rw [mul_comm (factor v s i),add_comm (product A H i j)]
  abel

omit [NeZero d] in
theorem twice (hu : u ≠ v) :
    energy A H u v w s c =
      2 * ∑ i, ∑ j, mismatch (shift u v c (scaleRows v s r A)) H u v w i j ^ 2 := by
  let f := fun i j ↦ mismatch (shift u v c (scaleRows v s r A)) H u v w i j ^ 2
  have hm (i j : Fin n) (h : i < j) : f i j + f j i =
      LatticeCrypto.centeredRepr (discrepancy A H u v w s c i j) ^ 2 := by
    simp only [f,mismatch,ite_eq_left h,ite_eq_right (not_lt.mpr h.le),matched A H u v w s c hu i j h.ne,
      zero_pow (by decide : 2 ≠ 0),add_zero]
  have ht (i j : Fin n) : (if i = j then (0:ℤ) else
      LatticeCrypto.centeredRepr (discrepancy A H u v w s c i j) ^ 2) = f i j + f j i := by
    rcases lt_trichotomy i j with h|h|h
    · rw [ite_eq_right h.ne,hm i j h]
    · subst j
      simp [f,mismatch]
    · rw [ite_eq_right h.ne',add_comm,hm j i h,symmetric]
  simp only [energy,ht,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ f j i),two_mul]

omit [NeZero d] in
theorem exact (hu : u ≠ v) :
    hit (shift u v c (scaleRows v s r A)) H u v w E T ↔ fits A H u v w E T s c := by
  rw [fits,twice A H u v w s c hu,hit]
  rw [show ∀ z : ℤ, 9*n*(2*z) = 18*n*z by intro z; ring]

omit [NeZero d] in
theorem exchange (i j : Fin n) (hu : u ≠ v) (hi : i ≠ j) :
    fits (Pair.rows (Pair.move u v i j) A) H u v w E T s c ↔
      fits A H i j w E T s c := by
  let σ := Pair.move u v i j
  have h1 : σ u = i := (Pair.move_apply _ _ _ _ hu hi).1
  have h2 : σ v = j := (Pair.move_apply _ _ _ _ hu hi).2
  have he : energy (Pair.rows σ A) H u v w s c = energy A H i j w s c := by
    unfold energy
    refine Fintype.sum_equiv σ _ _ fun a ↦ Fintype.sum_equiv σ _ _ fun b ↦ ?_
    rw [← h1,← h2]
    simp only [discrepancy,factor,Equiv.apply_eq_iff_eq]
    rfl
  unfold fits
  rw [he]

abbrev Tag (n d : ℕ) := Fin n × Fin n × Fin d × Fin d

def tags (n d : ℕ) :=
  (List.finRange n).flatMap fun i ↦ (List.finRange n).flatMap fun j ↦
    (List.finRange d).flatMap fun z ↦ (List.finRange d).map fun y ↦ (i,j,z,y)

def unitAt (i : Fin d) : (ZMod d)ˣ :=
  if h : Nat.Coprime i.val d then ZMod.unitOfCoprime i.val h else 1

theorem recover (t : (ZMod d)ˣ) : unitAt ⟨t.val.val,t.val.val_lt⟩ = t := by
  apply Units.ext
  have h := (ZMod.isUnit_iff_coprime t.val.val d).mp (by rw [ZMod.natCast_zmod_val]; exact t.isUnit)
  rw [unitAt,dite_eq_left h,ZMod.coe_unitOfCoprime,ZMod.natCast_zmod_val]

def action (hu : u ≠ v) (r : ℕ) (t : Tag n d) : Equiv.Perm (Masks d n r) :=
  ((Pair.rows (Pair.move u v t.1 t.2.1)).trans
    (scaleRows v (unitAt t.2.2.1) r)).trans (perm u v hu t.2.2.2.val)

def possible :=
  ∃ i j : Fin n, i ≠ j ∧ ∃ (t : (ZMod d)ˣ) (z : ZMod d), fits A H i j w E T t z

theorem witness (hu : u ≠ v) (hp : possible A H w E T) :
    ∃ t : Tag n d, hit (action u v hu r t A) H u v w E T := by
  obtain ⟨i,j,hi,t,z,h⟩ := hp
  refine ⟨(i,j,⟨t.val.val,t.val.val_lt⟩,⟨z.val,z.val_lt⟩),?_⟩
  change hit (shift u v (z.val : ZMod d)
    (scaleRows v (unitAt ⟨t.val.val,t.val.val_lt⟩) r (Pair.rows (Pair.move u v i j) A)))
    H u v w E T
  rw [ZMod.natCast_zmod_val,recover,exact _ _ _ _ _ _ _ _ _ hu,exchange _ _ _ _ _ _ _ _ _ _ _ hu hi]
  exact h

variable (hu : u ≠ v) (G : Masks d n r → Coeff r)

def propose (M : Masks d n r) (t : Tag n d) :=
  G ((action u v hu r t).symm M)

def passes (M : Masks d n r) (t : Tag n d) :=
  decide (hit M (propose u v hu G M t) u v w E T)

def select (M : Masks d n r) :=
  match (tags n d).find? (passes u v w E T hu G M) with
  | some t => propose u v hu G M t
  | none => G M

def success (M : Masks d n r) :=
  hit M (select u v w E T hu G M) u v w E T

omit [NeZero d] in
theorem selected (t : Tag n d) (ht : hit (action u v hu r t A) (G A) u v w E T) :
    success u v w E T hu G (action u v hu r t A) := by
  let M := action u v hu r t A
  have hx : passes u v w E T hu G M t = true := by
    unfold passes propose M
    rw [Equiv.symm_apply_apply]
    exact decide_eq_true ht
  have hmem : t ∈ tags n d := by
    rcases t with ⟨i,j,z,y⟩
    simp [tags]
  unfold success select
  split
  next a ha =>
    have hs := List.find?_some ha
    unfold passes at hs
    exact of_decide_eq_true hs
  next ha =>
    have hs := List.find?_eq_none.mp ha t hmem
    exact False.elim (by rw [hx] at hs; contradiction)

theorem probability :
    Pr[fun M ↦ possible M (G M) w E T | $ᵗ Masks d n r] ≤
      ((n*d)^2 : ℕ) * Pr[success u v w E T hu G | $ᵗ Masks d n r] := by
  let P := success u v w E T hu G
  let B := fun t : Tag n d ↦ fun M ↦ P (action u v hu r t M)
  have he (t : Tag n d) : Pr[B t | $ᵗ Masks d n r] = Pr[P | $ᵗ Masks d n r] := by
    let e := action u v hu r t
    have hh := evalDist_map_bijective_uniform_cross (α := Masks d n r) (β := Masks d n r)
      e e.bijective
    rw [← probEvent_congr' (p := P) (q := P) (fun _ _ ↦ Iff.rfl) hh,probEvent_map]
  refine le_trans (b := ∑ t, Pr[B t | $ᵗ Masks d n r]) ?_ ?_
  · refine le_trans ?_ (probEvent_exists_finset_le_sum Finset.univ ($ᵗ Masks d n r) B)
    apply probEvent_mono''
    intro M hm
    obtain ⟨t,ht⟩ := witness M (G M) u v w E T hu hm
    exact ⟨t,Finset.mem_univ _,selected M u v w E T hu G t ht⟩
  · simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Tag,
      Fintype.card_prod,Fintype.card_fin,show n*(n*(d*d)) = (n*d)^2 by ring,P,le_refl]

theorem extends_diagonal {l b : ℕ} (hd : d = 2^l) (hw : w = 2^b)
    (h : diagonal A H w E T) (hu : u ≠ v) : possible A H w E T := by
  obtain ⟨a,hp,c,hc⟩ := expose A H u v w E T hd hw h
  let j := Equiv.swap u a v
  have hne : a ≠ j := by
    have hx := (Equiv.swap u a).injective.ne hu
    rwa [Equiv.swap_apply_left] at hx
  have he : Pair.move u v a j = Equiv.swap u a := by simp [Pair.move,j]
  refine ⟨a,j,hne,1,c,?_⟩
  rw [← exchange A H u v w E T 1 c a j hu hne, ← exact _ _ _ _ _ _ _ _ _ hu,he]
  have hs (X : Masks d n r) : scaleRows v 1 r X = X := by
    ext i k
    change factor v (1 : (ZMod d)ˣ) i * X i k = X i k
    simp [factor]
  rw [hs]
  exact Shear.convert (swap u a A) H u v c w E T hc hp

open IntervalCover GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

attribute [local irreducible] small samples target allowance

variable (F : ∀ k, Propose k)

def works (k : ℕ) (M : Input k) :=
  possible M (F k M) (target k) (narrowPrecision k) (allowance k)

set_option maxHeartbeats 750000 in
def algorithm (k : ℕ) : Propose k :=
  select (first k) (second k) (target k) (narrowPrecision k) (allowance k) (distinct k) (F k)

noncomputable def loss (P : Polynomial ℕ) :=
  P * ((2 * (Polynomial.X + 1)^5) * auxPoly)^2

theorem rate (k : ℕ) (P : Polynomial ℕ) :
    ((P.eval k:ℕ):ℝ) * Pr[works F k | $ᵗ Input k].toReal ≤
      (((loss P).eval k:ℕ):ℝ) * Pr[solves (algorithm F) k | $ᵗ Input k].toReal := by
  have hh := probability (first k) (second k) (target k) (narrowPrecision k) (allowance k)
    (distinct k) (F k)
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    probEvent_ne_top) hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at hm
  refine (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (P.eval k))).trans ?_
  have he : (loss P).eval k = P.eval k * (dimension k * auxPoly.eval k)^2 := by
    simp only [loss,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,Tensor.dim_eq,scale]
  rw [he,Nat.cast_mul (P.eval k) ((dimension k * auxPoly.eval k)^2),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Nat.cast_le.mpr (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (polynomial k)) 2)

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

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Gram.Moment.Divisor.Row
