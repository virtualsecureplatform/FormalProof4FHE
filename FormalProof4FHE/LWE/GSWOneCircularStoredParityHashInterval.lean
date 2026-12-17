import FormalProof4FHE.LWE.GSWOneCircularStoredParityHashRow

/-! # Hiding a body by random multiples of twice the fresh radius -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Lossy.Interval
open UniformInterval

variable {q : ℕ} [NeZero q] (r : ℕ)
local notation "T" => Fin (2*r+1)
local notation "R" => ZMod q

def permute [NeZero (2*r)] (x : R) : Equiv.Perm T :=
  finSuccEquivLast.trans ((Equiv.optionCongr
    (Equiv.addLeft (⟨x.val % (2*r),Nat.mod_lt _ (NeZero.pos _)⟩ : Fin (2*r)))).trans
      finSuccEquivLast.symm)

theorem wrap [NeZero (2*r)] (x : R) (t : T) (ht : t ≠ Fin.last (2*r)) :
    ∃ y : R, x + value q r t = value q r (permute r x t) + ((2*r : ℕ) : R)*y := by
  have ht' : ∃ i : Fin (2*r), i.castSucc = t := ⟨t.castPred ht,by simp⟩
  obtain ⟨i,rfl⟩ := ht'
  refine ⟨((x.val+i.val)/(2*r) : ℕ),?_⟩
  have he : (permute r x i.castSucc).val = (x.val+i.val) % (2*r) := by
    simp only [permute,Equiv.trans_apply,finSuccEquivLast_castSucc,Equiv.optionCongr_apply,
      Option.map_some,finSuccEquivLast_symm_some,Fin.val_castSucc,Equiv.coe_addLeft,
      Fin.val_add,Nat.mod_add_mod]
  have h := congrArg (fun n : ℕ ↦ (n : R)) (Nat.mod_add_div (x.val+i.val) (2*r))
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] at h
  unfold value
  rw [he,Fin.val_castSucc]
  push_cast at *
  linear_combination -h

def blur (P : ProbComp R) := do
  let e ← P
  let y ← $ᵗ R
  return e + ((2*r : ℕ) : R)*y

theorem flat [NeZero (2*r)] :
    tvDist (blur r (UniformInterval.draw q r)) ($ᵗ R) ≤ 1 / (2*r+1 : ℝ) := by
  apply FiniteProduct.tvDist_uniform_le_of_addShiftDistance_le _ (by simp)
  intro x
  let L := fun t : T ↦ do
    let y ← $ᵗ R
    return x + (value q r t + ((2*r : ℕ) : R)*y)
  let K := fun t : T ↦ do
    let y ← $ᵗ R
    return value q r t + ((2*r : ℕ) : R)*y
  have he : FiniteProduct.addShiftDistance (blur r (UniformInterval.draw q r)) x =
      tvDist (($ᵗ T) >>= L) (($ᵗ T) >>= (K ∘ permute r x)) := by
    unfold FiniteProduct.addShiftDistance tvDist
    simp only [Function.comp_def]
    rw [evalDist_bind_bijective_uniform_cross (permute r x) (permute r x).bijective K]
    simp only [L,K,blur,UniformInterval.draw,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  rw [he]
  refine (tvDist_bind_left_le _ _ _).trans ?_
  rw [tsum_fintype]
  refine le_trans (b := ∑ t : T, Pr[= t | $ᵗ T].toReal *
      (if t = Fin.last (2*r) then 1 else 0)) ?_ ?_
  · refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    split
    · exact tvDist_le_one _ _
    rename_i ht
    obtain ⟨z,hz⟩ := wrap r x t ht
    have h : evalDist (L t) = evalDist (K (permute r x t)) := by
      unfold L K
      conv_rhs => rw [← evalDist_bind_bijective_uniform_cross _ (AddGroup.addLeft_bijective z)]
      simp only [← add_assoc,hz,mul_add]
    unfold tvDist
    rw [Function.comp_apply,h]
    exact (tvDist_self _).le
  · simp [probOutput_uniformSample,ENNReal.toReal_inv]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul]
    norm_num

theorem sampled [NeZero (2*r)] (l : ℕ) :
    tvDist (blur r (sample q r l)) ($ᵗ R) ≤ 1 / (2*r+1 : ℝ) + (1/2:ℝ)^l := by
  rw [add_comm]
  refine (tvDist_triangle _ (blur r (UniformInterval.draw q r)) _).trans
    (add_le_add ?_ (flat r))
  exact (tvDist_bind_right_le _ _ _).trans (sample_tvDist_le _ _ _)

variable (m : ℕ)
local notation "V" => Fin m → R

def batch (P : ProbComp R) := do
  let e ← ProbComp.sampleIID m P
  let y ← $ᵗ V
  return e + ((2*r : ℕ) : R) • y

theorem batch_eq (P : ProbComp R) :
    evalDist (batch r m P) = evalDist (ProbComp.sampleIID m (blur r P)) := by
  unfold batch
  refine Eq.trans ?_ (FiniteProduct.evalDist_presample_fin_mOfFn m (fun _ ↦ P)
    (fun _ e ↦ do
      let y ← $ᵗ R
      return e + ((2*r : ℕ) : R)*y))
  refine evalDist_bind_congr' _ fun e ↦ ?_
  rw [evalDist_bind,← FiniteProduct.evalDist_sampleIID_uniform,← evalDist_bind]
  have h := FiniteProduct.map_fin_mOfFn m (fun _ ↦ $ᵗ R)
    (fun i y ↦ e i + ((2*r : ℕ) : R)*y)
  simp only [map_eq_bind_pure_comp,Function.comp_def] at h
  rw [← h]
  rfl

theorem distance [NeZero (2*r)] (l : ℕ) :
    tvDist (batch r m (sample q r l)) ($ᵗ V) ≤ Reduction.loss m r l 1 := by
  unfold tvDist
  rw [batch_eq,← FiniteProduct.evalDist_sampleIID_uniform]
  refine (FiniteProduct.tvDist_fin_mOfFn_le_sum m _ _).trans ?_
  unfold Reduction.loss
  refine le_trans (b := ∑ _ : Fin m, ((1:ℝ) / (2*r+1) + 2*(1/2:ℝ)^l)) ?_
    (by simp [mul_add])
  refine Finset.sum_le_sum fun _ _ ↦ (sampled r l).trans ?_
  linarith [show 0 ≤ (1/2:ℝ)^l by positivity]

def mask (h : Fin m → Bool) (y : V) : V :=
  fun j ↦ if h j then ((2*r : ℕ) : R)*y j else 0

def localDraw (P : ProbComp R) (b : Bool) (c : R) := do
  let e ← P
  let y ← $ᵗ R
  return e + (if b then ((2*r : ℕ) : R)*y else 0) + c

def localBatch (P : ProbComp R) (h : Fin m → Bool) (c : V) := do
  let e ← ProbComp.sampleIID m P
  let y ← $ᵗ V
  return e + mask r m h y + c

theorem local_eq (P : ProbComp R) (h : Fin m → Bool) (c : V) :
    evalDist (localBatch r m P h c) =
    evalDist (Fin.mOfFn m fun j ↦ localDraw r P (h j) (c j)) := by
  unfold localBatch
  refine Eq.trans ?_ (FiniteProduct.evalDist_presample_fin_mOfFn m (fun _ ↦ P)
    (fun j e ↦ do
      let y ← $ᵗ R
      return e + (if h j then ((2*r : ℕ) : R)*y else 0) + c j))
  refine evalDist_bind_congr' _ fun e ↦ ?_
  rw [evalDist_bind,← FiniteProduct.evalDist_sampleIID_uniform,← evalDist_bind]
  have hmap := FiniteProduct.map_fin_mOfFn m (fun _ ↦ $ᵗ R)
    (fun i y ↦ e i + (if h i then ((2*r : ℕ) : R)*y else 0) + c i)
  simp only [map_eq_bind_pure_comp,Function.comp_def] at hmap
  rw [← hmap]
  rfl

theorem local_close [NeZero (2*r)] (l : ℕ) (c : R) :
    tvDist (localDraw r (sample q r l) true c) ($ᵗ R) ≤ 1 / (2*r+1 : ℝ) + (1/2:ℝ)^l := by
  have h := (tvDist_map_le (fun x ↦ x + c) _ _).trans (sampled r l)
  have he := evalDist_map_bijective_uniform_cross R _ (AddGroup.addRight_bijective c)
  unfold tvDist at *
  rw [he] at h
  simp only [blur,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind] at h
  exact h

theorem local_bound [NeZero (2*r)] (l : ℕ) (h : Fin m → Bool) (c : V)
    (hc : ∀ j, h j = false → c j = 0) :
    tvDist (localBatch r m (sample q r l) h c) (localBatch r m (sample q r l) h 0) ≤
      Reduction.loss m r l 1 + Reduction.loss m r l 1 := by
  unfold tvDist
  rw [local_eq,local_eq]
  refine (FiniteProduct.tvDist_fin_mOfFn_le_sum m _ _).trans ?_
  let u := (1:ℝ) / (2*r+1) + 2*(1/2:ℝ)^l
  refine le_trans (b := ∑ _ : Fin m, (u+u)) ?_ (by simp [u,Reduction.loss,mul_add])
  refine Finset.sum_le_sum fun j _ ↦ ?_
  cases hj : h j with
  | false =>
    rw [hc j hj,Pi.zero_apply,tvDist_self]
    unfold u
    positivity
  | true =>
    have hu : 1 / (2*r+1 : ℝ) + (1/2:ℝ)^l ≤ u := by
      unfold u
      linarith [show 0 ≤ (1/2:ℝ)^l by positivity]
    refine (tvDist_triangle _ ($ᵗ R) _).trans (add_le_add ((local_close r l _).trans hu) ?_)
    rw [tvDist_comm]
    exact (local_close r l _).trans hu

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Lossy.Interval
