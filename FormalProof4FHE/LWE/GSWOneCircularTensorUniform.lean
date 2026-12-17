import FormalProof4FHE.LWE.GSWOneCircularTensorAssemble

/-! # From independent uniform masks to the remixed relation search -/

open Matrix OracleComp
open scoped BigOperators FormalProof4FHE ENNReal Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame.Uniform
open Recycle Fraction Remix Assemble LeftoverHash

variable {q n r m : ℕ} [NeZero q] (A : Recycle.Table (Vec q n) r)

def fiber (v : Vec q n) := Finset.univ.filter fun b ↦ binarySubsetSum A b = v

def dense (a : ℕ) := ∀ v, a * 2^r ≤ (a+1) * Fintype.card (Vec q n) * (fiber A v).card

theorem dense_of_loss (a : ℕ)
    (hl : 2 * ((a:ℝ)+1) * Fintype.card (Vec q n) * loss A < 1) : dense A a := by
  intro v
  have h : |Pr[= v | binarySubsetSum A <$> ($ᵗ (Fin r → Bool))].toReal -
      Pr[= v | $ᵗ Vec q n].toReal| ≤ 2 * loss A := by
    rw [loss, tvDist_eq_half_sum_abs, ← mul_assoc, show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
    exact Finset.single_le_sum (f := fun z ↦
      |Pr[= z | binarySubsetSum A <$> ($ᵗ (Fin r → Bool))].toReal -
        Pr[= z | $ᵗ Vec q n].toReal|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ v)
  rw [probOutput_map_uniform_eq_fiberCard, probOutput_uniformSample, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h
  have hd := (abs_le.mp h).1
  have hpos : 0 < (Fintype.card (Vec q n):ℝ) := by positivity
  change -(2 * loss A) ≤ _ * ((fiber A v).card:ℝ) - _ at hd
  field_simp at hd
  have he := mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ a+1 by positivity)
  have hh := mul_lt_mul_of_pos_right hl (show (0:ℝ) < ((2^r:ℕ):ℝ) by positivity)
  push_cast at he hh
  exact_mod_cast (show (a:ℝ)*2^r ≤ (a+1:ℝ)*Fintype.card (Vec q n)*(fiber A v).card by
    linarith only [he,hh])

def joinBits (X : Rect r m) (b : Fin m → Fin r → Bool) : Rect r m :=
  Matrix.of fun i j ↦ 2 * X i j + Carry.bit (b j) i

theorem decode {X Y : Rect r m} {b c : Fin m → Fin r → Bool}
    (h : joinBits X b = joinBits Y c) : X = Y ∧ b = c := by
  have he (i j) : X i j = Y i j ∧ b j i = c j i := by
    have hv := congrArg (fun U : Rect r m ↦ U i j) h
    simp only [joinBits, Matrix.of_apply, Carry.bit] at hv
    cases e : b j i <;> cases g : c j i <;> simp [e,g] at hv ⊢ <;> omega
  exact ⟨Matrix.ext fun i j ↦ (he i j).1, funext fun j ↦ funext fun i ↦ (he i j).2⟩

omit [NeZero q] in
theorem join_eq (X : Rect r m) (b : Fin m → Fin r → Bool) (i : Fin n) (j : Fin m) :
    combine A (joinBits X b) i j = 2 * combine A X i j + binarySubsetSum A (b j) i := by
  simp only [combine, Matrix.mul_apply, joinBits, Matrix.map_apply, Matrix.of_apply,
    Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_ofNat, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, binarySubsetSum, Finset.sum_apply]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    change A a i * _ = _
    cases e : b j a <;> simp [Carry.bit,e]

omit [NeZero q] in
theorem one_batch (C : Mask q n m) (D s : ℕ) (h : ∀ v, D ≤ (fiber A v).card) :
    (box r m s).card * D^m ≤ ((box r m (2*s)).filter fun X ↦ combine A X = C).card := by
  let target (X : ↥(box r m s)) (j : Fin m) : Vec q n :=
    fun i ↦ C i j - 2 * combine A X.val i j
  let Y (X : ↥(box r m s)) := ∀ j, ↥(fiber A (target X j))
  let Z := (box r m (2*s)).filter fun X ↦ combine A X = C
  let f (p : Σ X, Y X) := joinBits p.1.val (fun j ↦ (p.2 j).val)
  have mem (p : Σ X, Y X) : f p ∈ Z := by
    refine Finset.mem_filter.mpr ⟨(in_box _ _).mpr ?_,?_⟩
    · intro i j
      have := (in_box _ _).mp p.1.property i j
      simp only [f,joinBits,Matrix.of_apply,Carry.bit]
      split <;> omega
    · ext i j
      have he := (Finset.mem_filter.mp (p.2 j).property).2
      unfold f
      rw [join_eq,he]
      exact add_sub_cancel _ _
  have hi : Function.Injective (fun p ↦ (⟨f p,mem p⟩ : ↥Z)) := by
    rintro ⟨X,b⟩ ⟨Y',c⟩ he
    obtain ⟨hx,hb⟩ := decode (congrArg Subtype.val he)
    have : X = Y' := Subtype.ext hx
    subst Y'
    exact congrArg (Sigma.mk X) (funext fun j ↦ Subtype.ext (congrFun hb j))
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe, Fintype.card_sigma] at hc
  refine le_trans ?_ hc
  refine le_trans (b := ∑ _ : ↥(box r m s), D^m) (by simp) (Finset.sum_le_sum fun X _ ↦ ?_)
  unfold Y
  rw [Fintype.card_pi]
  simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin m ↦ D)
    (g := fun j ↦ (fiber A (target X j)).card) (fun j _ ↦ h _)

abbrev Pair (q n m : ℕ) := Mask q n m × Mask q n m

theorem two_batches (C : Pair q n m) (s : ℕ) (hd : dense A (4*m+1)) :
    (pool r m (2*s)).card ≤ 2 * Fintype.card (Pair q n m) *
      ((pool r m (2*s)).filter fun p ↦ key A p = C).card := by
  obtain ⟨v,_,hv⟩ := Finset.exists_min_image Finset.univ (fun v ↦ (fiber A v).card)
    Finset.univ_nonempty
  let D := (fiber A v).card
  let a := 4*m+1
  let N := Fintype.card (Vec q n)
  have he : (2^r)^(m*2) ≤ 2 * N^(m*2) * D^(m*2) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a^(m*2) by unfold a; positivity)
    rw [← mul_pow]
    have h : a * 2^r ≤ (a+1) * N * D := hd v
    refine (Nat.pow_le_pow_left h (m*2)).trans ?_
    rw [mul_pow, mul_pow]
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (expand a 1 (m*2) (by
      unfold a; omega)))).trans (le_of_eq (by ring))
  have hf : ((pool r m (2*s)).filter fun p ↦ key A p = C) =
      ((box r m (2*s)).filter fun X ↦ combine A X = C.1) ×ˢ
      ((box r m (2*s)).filter fun Y ↦ combine A Y = C.2) := by
    ext p
    simp [pool,key, Prod.ext_iff, and_left_comm, and_assoc]
  have hn : Fintype.card (Pair q n m) = N^(m*2) := by
    rw [Fintype.card_prod, ← sq, pow_mul]
    congr 1
    exact (Fintype.card_congr (rows (q := q) (n := n) (r := m))).symm.trans
      (by simp [Recycle.Table,N])
  rw [hf, Finset.card_product,hn]
  have hh := fun W ↦ one_batch A (m := m) W D s (fun z ↦ hv z (Finset.mem_univ _))
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (hh C.1) (hh C.2)))
  simp only [pool,Finset.card_product,box_card, mul_pow, pow_mul]
  have h := Nat.mul_le_mul_right ((s^r)^m * (s^r)^m) he
  rw [pow_mul, pow_mul N, pow_mul D] at h
  convert h using 1 <;> ring

def frequent (F : Solver q n m) (L P : ℕ) :=
  Fintype.card (Pair q n m) ≤ P * (Finset.univ.filter fun C ↦ hit C (F C) L).card

theorem transfer (F : Solver q n m) (L P s : ℕ)
    (h : frequent F L P) (ha : dense A (4*m+1)) :
    rich F L (2*s) (rows A) (2*P+1) := by
  have hu : Function.Surjective (binarySubsetSum A) := by
    intro v
    have hv := ha v
    by_contra hn
    have he : fiber A v = ∅ := by
      ext b
      simp [fiber, show binarySubsetSum A b ≠ v from fun hh ↦ hn ⟨b,hh⟩]
    rw [he,Finset.card_empty,mul_zero] at hv
    exact (not_lt.mpr hv) (by positivity)
  refine ⟨hu,?_⟩
  let T := pool r m (2*s)
  let S := Finset.univ.filter fun C ↦ hit C (F C) L
  let _ : DecidablePred (solves F L (rows A)) := fun _ ↦ Classical.propDecidable _
  let R := T.filter (solves F L (rows A))
  have hr : R.card = ∑ C ∈ S, (T.filter fun p ↦ key A p = C).card := by
    have hm : (R : Set (Draw r m)).MapsTo (key A) S := by
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩
    rw [Finset.card_eq_sum_card_fiberwise hm]
    refine Finset.sum_congr rfl fun C hc ↦ ?_
    congr 1
    ext p
    simp only [R,Finset.mem_filter,solves,Equiv.symm_apply_apply]
    exact ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,by rw [h.2]; exact (Finset.mem_filter.mp hc).2⟩,h.2⟩⟩
  let N := Fintype.card (Pair q n m)
  have hb : S.card * T.card ≤ 2 * N * R.card := by
    rw [hr,Finset.mul_sum]
    simpa only [Finset.sum_const,smul_eq_mul] using
      (Finset.sum_le_sum (s := S) fun C _ ↦ two_batches A C s ha)
  have hn : 0 < N := by unfold N; positivity
  change T.card ≤ (2*P+1)*R.card
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ ≤ P*S.card*T.card := Nat.mul_le_mul_right _ h
    _ = P*(S.card*T.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hb
    _ ≤ N*((2*P+1)*R.card) := by nlinarith [Nat.zero_le (N*R.card)]

theorem thin (a : ℕ) (bad : Recycle.Table (Vec q n) r → Prop)
    (hb : ∀ X, dense X a → ¬bad X) :
    Pr[bad | $ᵗ Recycle.Table (Vec q n) r].toReal ≤
      ((a:ℝ)+1) * (Fintype.card (Vec q n) * Real.sqrt (Fintype.card (Vec q n) / (2:ℝ)^r)) := by
  rw [probEvent_eq_sum_fintype_ite, ENNReal.toReal_sum]
  · refine le_trans (b := 2*((a:ℝ)+1)*Fintype.card (Vec q n) *
      ∑ X : Recycle.Table (Vec q n) r, Pr[= X | $ᵗ Recycle.Table (Vec q n) r].toReal * loss X) ?_ ?_
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro X _
      have hl : 0 ≤ loss X := tvDist_nonneg _ _
      split
      next h =>
        have he : 1 ≤ 2*((a:ℝ)+1)*Fintype.card (Vec q n)*loss X :=
          le_of_not_gt fun he ↦ hb X (dense_of_loss X a he) h
        linarith only [mul_le_mul_of_nonneg_left he
          (show 0 ≤ Pr[= X | $ᵗ Recycle.Table (Vec q n) r].toReal from ENNReal.toReal_nonneg)]
      next => simp only [ENNReal.toReal_zero]; positivity
    · have h := mul_le_mul_of_nonneg_left (average_loss (G := Vec q n) r)
        (show 0 ≤ 2*((a:ℝ)+1)*Fintype.card (Vec q n) by positivity)
      linarith
  · intro x _
    split
    · exact probOutput_ne_top
    · simp

open IntervalCover Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open WeakCompiler (candidate)

variable (M P : Polynomial ℕ)
  (F : ∀ k, Solver (modulus k) (dimension k) (M.eval k))

def halfSide (r d : ℕ) := r*d*2*(r+2)+1

def searchAt (capAt : ℕ → ℕ) : Search where
  size k := M.eval k
  cap := capAt
  side k := 2 * halfSide (width k) (M.eval k)
  factor k := 2*P.eval k+1
  solver := F
  positive _ := by omega
  nonempty _ := by unfold halfSide; omega
  wide _ := by unfold halfSide; nlinarith

theorem share_bound_at (capAt : ℕ → ℕ) (k : ℕ) (h : frequent (F k) (capAt k) (P.eval k)) :
    1 ≤ share (searchAt M P F capAt) k + ((4*((M.eval k:ℕ):ℝ)+2) * ((2:ℝ)^k)⁻¹) := by
  let E := eligible (searchAt M P F capAt) k
  let a := 4*M.eval k+1
  have hu := evalDist_map_bijective_uniform_cross (α := Columns k) (β := Pivot.Input k)
      rows rows.bijective
  have ht := congrArg ENNReal.toReal (probEvent_compl ($ᵗ Pivot.Input k) E)
  rw [ENNReal.toReal_add probEvent_ne_top probEvent_ne_top] at ht
  simp only [probFailure_eq_zero, tsub_zero, ENNReal.toReal_one] at ht
  have hb : Pr[fun X ↦ ¬ E X | $ᵗ Pivot.Input k].toReal ≤
      (4*((M.eval k:ℕ):ℝ)+2) * ((2:ℝ)^k)⁻¹ := by
    rw [← probEvent_congr' (p := fun X ↦ ¬ E X) (q := fun X ↦ ¬ E X)
      (fun _ _ ↦ Iff.rfl) hu, probEvent_map]
    refine (thin a _ (fun X hd hn ↦ hn (transfer X (F k) _ _
      (halfSide (width k) (M.eval k)) h hd))).trans ?_
    rw [show (a:ℝ)+1 = 4*((M.eval k:ℕ):ℝ)+2 by unfold a; push_cast; ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow,
      width, modulus, Nat.cast_ofNat, ← pow_mul]
    exact scaled_loss _ _
  change 1 ≤ Pr[E | $ᵗ Pivot.Input k].toReal + _
  linarith

def search := searchAt M P F (fun k ↦ 2^(k*k))

theorem share_bound (k : ℕ) (h : frequent (F k) (2^(k*k)) (P.eval k)) :
    1 ≤ share (search M P F) k + ((4*((M.eval k:ℕ):ℝ)+2) * ((2:ℝ)^k)⁻¹) := by
  exact share_bound_at M P F _ k h

theorem budget : ∀ᶠ k in Filter.atTop, fits (search M P F) k := by
  let t : Polynomial ℕ := Polynomial.X + 1
  let w := widthPoly
  let b := 2 * (w*M*2*(w+2)+1) + (w+2)
  filter_upwards [eventually_ready, eventually_polynomial_lt
    (w*w*(w*(w*(b*b))) * (t^4 * t^4) + 1 + 2*t^5)] with k hk hp
  let v := 2 * halfSide (width k) (M.eval k) + (width k+2)
  let r := width k
  have hb : r*r*(r*(r*(v*v))) * (narrowPrecision k * narrowPrecision k) +
      1 + dimension k ≤ 2^k := by
    simpa only [v,r,halfSide,b,t,w,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,width_eval,
      narrowPrecision,dim_eq,scale] using hp.le
  have he : 2^(k*k) * 2^k ≤ precision k := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have ht := hk.2
    unfold scale at *
    exact Nat.le_sub_of_add_le (by nlinarith)
  refine le_trans ?_ ((Nat.mul_le_mul_left _ hb).trans he)
  change r*r*(r*(r*(v*v*2^(k*k)))) * (narrowPrecision k * narrowPrecision k) +
      1 + dimension k ≤ _
  have h1 : 1 ≤ 2^(k*k) := Nat.one_le_pow _ _ (by decide)
  nlinarith [Nat.mul_le_mul_right (dimension k) h1]

theorem circular_at (capAt : ℕ → ℕ) (D : ∀ k, ViewObserver k)
    (hf : ∀ᶠ k in Filter.atTop, fits (searchAt M P F capAt) k)
    (hp : ∀ᶠ k in Filter.atTop, frequent (F k) (capAt k) (P.eval k))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (binaryGap
      (IntervalCover.plan (r := fun u ↦ trials 8 u * width u)
        (IntervalCover.solve (r := width) (compile (widthAt := width)
          (countAt := fun k ↦ width k * width k) (Pivot.proposal (buildMatrix (searchAt M P F capAt)))) 8))
        (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine circular_of_hits (searchAt M P F capAt) 8 D hf ?_ hz hc
  filter_upwards [hp, eventually_polynomial_lt (2*(4*M+2))] with k h ht
  have he : (2:ℝ)*(4*((M.eval k:ℕ):ℝ)+2) ≤ 2^k := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat] at ht
    exact_mod_cast ht.le
  have hl : (4*((M.eval k:ℕ):ℝ)+2)*((2:ℝ)^k)⁻¹ ≤ 1/2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  simp only [Polynomial.eval_ofNat,Nat.cast_ofNat]
  linarith [share_bound_at M P F capAt k h]

theorem circular (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop, frequent (F k) (2^(k*k)) (P.eval k))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (binaryGap
      (IntervalCover.plan (r := fun u ↦ trials 8 u * width u)
        (IntervalCover.solve (r := width) (compile (widthAt := width)
          (countAt := fun k ↦ width k * width k) (Pivot.proposal (buildMatrix (search M P F)))) 8))
        (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  exact circular_at M P F _ D (budget M P F) hp hz hc

end FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame.Uniform
