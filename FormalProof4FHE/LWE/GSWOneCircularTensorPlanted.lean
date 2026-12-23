import FormalProof4FHE.LWE.GSWOneCircularTensorTarget

/-! # Short witnesses and planted public targets for the full GSW reduction -/

open Matrix OracleComp
open scoped Classical BigOperators FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame.Target.Planted
open Recycle Remix Frame.Uniform Assemble Leading Systematic Divisor LeftoverHash

variable {q n m : ℕ} [NeZero q]

abbrev Seed (q n m : ℕ) := Recycle.Table (Vec q n) m

def bits (b : Coins m n) : Rect m n :=
  Matrix.of fun i j ↦ Carry.bit (b j) i

def sample (A : Seed q n m) (D : Mask q n m) (b : Coins m n) : Input q n m :=
  (-rows (mix A b),rows A,D)

omit [NeZero q] in
theorem product (A : Seed q n m) (b : Coins m n) :
    rows A * castM q (bits b) = rows (mix A b) := by
  ext i j
  change _ = binarySubsetSum A (b j) i
  rw [Matrix.mul_apply,binarySubsetSum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change A l i * _ = _
  cases e : b j l <;> simp [bits,castM,Carry.bit,e]

theorem short (b : Coins m n) : size (bits b) ≤ m*n := by
  refine le_trans (b := ∑ _ : Fin m, ∑ _ : Fin n, 1) ?_ (by simp)
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  cases e : b j i <;> simp [bits,Carry.bit,e]

theorem witness (A : Seed q n m) (D : Mask q n m) (b : Coins m n) :
    errorCost (sample A D b) ⟨0,bits b,0⟩ ≤ m*n := by
  have hz {i j : ℕ} : castM q (0 : Rect i j) = 0 := by ext; simp [castM]
  have he : (0 : Sq q n).map LatticeCrypto.centeredRepr = (0 : Rect n n) := by
    ext i j
    have hp := NeZero.pos q
    simpa using (LatticeCrypto.centeredRepr_intCast_eq (q := q) (0:ℤ) (by omega) (by omega))
  simp only [errorCost,sample,value,hz,Matrix.mul_zero,Matrix.zero_mul,add_zero,
    product,neg_add_cancel,neg_zero,he]
  simpa [size] using short b

def missingAll (A : Seed q n m) : Prop :=
  ¬ ∀ (T : Sq q n) (D : Mask q n m), ∃ b : Coins m n,
    errorCost (T,rows A,D) ⟨0,bits b,0⟩ ≤ m*n

theorem all_targets : Pr[missingAll | $ᵗ Seed q n m].toReal ≤
    Fintype.card (Vec q n) * Real.sqrt (Fintype.card (Vec q n) / (2:ℝ)^m) := by
  apply failure_bound
  intro A ha h
  apply h
  intro T D
  choose b hb using fun j ↦ ha (rows.symm (-T) j)
  have ht : -rows (mix A b) = T := by
    rw [show mix A b = rows.symm (-T) from funext hb,Equiv.apply_symm_apply,neg_neg]
  exact ⟨b,by simpa only [sample,ht] using witness A D b⟩

def bundle : Seed q n m × (Seed q n n × Mask q n m) ≃ Input q n m where
  toFun z := (-rows z.2.1,rows z.1,z.2.2)
  invFun a := (rows.symm a.2.1,rows.symm (-a.1),a.2.2)
  left_inv _ := by simp
  right_inv _ := by simp

def experiment {B : Type} (K : Input q n m → ProbComp B) : ProbComp B := do
  let A ← $ᵗ Seed q n m
  let b ← $ᵗ Coins m n
  let D ← $ᵗ Mask q n m
  K (sample A D b)

theorem close {B : Type} (K : Input q n m → ProbComp B) :
    tvDist (experiment K) (($ᵗ Input q n m) >>= K) ≤
      Recycle.cost m n (Fintype.card (Vec q n)) := by
  unfold tvDist
  rw [← evalDist_bind_bijective_uniform_cross bundle bundle.bijective,
    evalDist_bind ($ᵗ (_ × _)),← FiniteProduct.evalDist_independent_uniform_product,
    ← evalDist_bind]
  simp only [bind_assoc,pure_bind]
  have he (A : Seed q n m) := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (FiniteProduct.evalDist_independent_uniform_product
      (first := Seed q n n) (second := Mask q n m))
    (fun z ↦ K (bundle (A,z)))
  simp only [bind_assoc,pure_bind] at he
  have hl := Recycle.hash (fun (A : Seed q n m) (U : Seed q n n) ↦ do
    let D ← $ᵗ Mask q n m
    K (bundle (A,U,D)))
  unfold tvDist at hl
  simp only [experiment,evalDist_bind ($ᵗ Seed q n m),he] at hl ⊢
  exact hl

variable (F : Input q n m → Proposal n m)

def check (B : ℕ) (a : Input q n m) : ProbComp Bool :=
  pure (decide (errorCost a (F a) ≤ B))

theorem from_planted (B P : ℕ)
    (hp : 1 + (P:ℝ) * Recycle.cost m n (Fintype.card (Vec q n)) ≤
      (P:ℝ) * Pr[= true | experiment (check F B)].toReal) :
    Target.solves F B P := by
  have h := (abs_probOutput_toReal_sub_le_tvDist (experiment (check F B))
    (($ᵗ Input q n m) >>= check F B)).trans (close (check F B))
  have hu : 1 ≤ (P:ℝ) * Pr[= true | ($ᵗ Input q n m) >>= check F B].toReal := by
    linarith only [hp,mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) h)
      (Nat.cast_nonneg P : (0:ℝ) ≤ P)]
  have he : (($ᵗ Input q n m) >>= check F B) =
      (fun a ↦ decide (errorCost a (F a) ≤ B)) <$> ($ᵗ Input q n m) := by
    rw [map_eq_bind_pure_comp]; rfl
  rw [he,probOutput_map] at hu
  simp only [decide_eq_true_eq] at hu
  rw [probEvent_uniformSample,ENNReal.toReal_div,ENNReal.toReal_natCast,
      ENNReal.toReal_natCast,← mul_div_assoc] at hu
  have ht := (one_le_div (by positivity : (0:ℝ) < Fintype.card (Input q n m))).mp hu
  unfold Target.solves
  exact_mod_cast ht

open IntervalCover Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open WeakCompiler (candidate)

noncomputable def budget := widthPoly * dimPoly
noncomputable def d (k : ℕ) := aux (dimPoly+widthPoly) (dimPoly+budget) k

instance (k : ℕ) : NeZero (d k) := by unfold d; infer_instance

theorem bound (k : ℕ) :
    let N : ℝ := Fintype.card (Vec (d k) (dimension k))
    N * Real.sqrt (N / 2^(widthPoly.eval k)) ≤ ((2:ℝ)^k)⁻¹ := by
  have hq : d k ≤ modulus k := Nat.le_of_dvd (NeZero.pos _) (divisor _ _ k)
  have hl : (Fintype.card (Vec (d k) (dimension k)) : ℝ) ≤
      (2:ℝ)^(scale k ^ 2 * dimension k) := by
    simp only [Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow]
    rw [pow_mul (2:ℝ)]
    unfold modulus at hq
    have hh : (d k : ℝ) ≤ (2:ℝ)^(scale k ^ 2) := by exact_mod_cast hq
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hh (dimension k)
  rw [width_eval]
  exact (mul_le_mul hl (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hl (by positivity)))
    (by positivity) (by positivity)).trans (scaled_loss _ k)

theorem simultaneous (k : ℕ) :
    Pr[missingAll | $ᵗ Seed (d k) (dimension k) (widthPoly.eval k)].toReal ≤
      ((2:ℝ)^k)⁻¹ := all_targets.trans (bound k)

theorem cost_le (k : ℕ) : Recycle.cost (widthPoly.eval k) (dimension k)
    (Fintype.card (Vec (d k) (dimension k))) ≤ ((2:ℝ)^k)⁻¹ := by
  have hd : 2 ≤ d k :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ exponent
      (dimPoly+(dimPoly+widthPoly)) (dimPoly+budget) k from Divisor.positive _ _ _)
  have hl : (dimension k : ℝ) ≤ Fintype.card (Vec (d k) (dimension k)) := by
    simp only [Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact_mod_cast (Nat.lt_two_pow_self (n := dimension k)).le.trans
      (Nat.pow_le_pow_left hd _)
  unfold Recycle.cost
  refine le_trans ?_ (bound k)
  exact mul_le_mul hl (by apply half_le_self; positivity) (by positivity) (by positivity)

variable (P : Polynomial ℕ)
  (A : ∀ k, Input (d k) (dimension k) (widthPoly.eval k) →
    Proposal (dimension k) (widthPoly.eval k))

theorem success (hp : ∀ᶠ k in Filter.atTop,
    2 ≤ ((P.eval k : ℕ) : ℝ) * Pr[= true | experiment (check (A k) (budget.eval k))].toReal) :
    ∀ᶠ k in Filter.atTop, Target.solves (A k) (budget.eval k) (P.eval k) := by
  filter_upwards [hp,eventually_polynomial_lt P] with k hk he
  apply from_planted
  refine le_trans ?_ hk
  have hs : ((P.eval k : ℕ) : ℝ) ≤ (2:ℝ)^k := by exact_mod_cast he.le
  have ht := mul_le_mul hs (cost_le k) (by unfold Recycle.cost; positivity) (by positivity)
  rw [mul_inv_cancel₀ (by positivity)] at ht
  linarith only [ht]

theorem circular (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop, 2 ≤ ((P.eval k : ℕ) : ℝ) * Pr[= true | experiment (check (A k) (budget.eval k))].toReal)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (binaryGap
      (IntervalCover.plan (r := fun u ↦ trials 8 u * width u)
        (IntervalCover.solve (r := width) (compile (widthAt := width)
          (countAt := fun k ↦ width k * width k) (Pivot.proposal (buildMatrix
            (searchAt (dimPoly+(dimPoly+widthPoly)) (penalty P) (liftedAt (dimPoly+(dimPoly+widthPoly)) (dimPoly+budget)
              (solverAt (dimPoly+widthPoly) (dimPoly+budget) (proposalAt widthPoly budget A)))
              (cap (dimPoly+(dimPoly+widthPoly)) (dimPoly+budget)))))) 8))
        (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  exact Target.circular widthPoly budget P A D (success P A hp) hz hc

end FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame.Target.Planted
