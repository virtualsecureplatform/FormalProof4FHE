import FormalProof4FHE.LWE.GSWOneCircularNativeRadixSecurity

/-! # A multiscale expansion along a path through the secrets -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativePath
open Prediction

section

variable {l : ℕ}
local notation "Limit" => 2^l

noncomputable def variation (f : ℕ → ℝ) (r : ℕ) :=
  ∑ i ∈ Finset.range r, |f (i+1) - f i|

theorem monotone (f : ℕ → ℝ) : Monotone (variation f) := by
  intro i j h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (by intros; positivity)

theorem bound (f : ℕ → ℝ) {i j : ℕ} (h : i ≤ j) :
    |f j - f i| ≤ variation f j - variation f i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    rw [show variation f (j+1) = variation f j + |f (j+1) - f j| by
      rw [variation,Finset.sum_range_succ]; rfl]
    linarith [abs_sub_le (f (j+1)) (f j) (f i)]

/-- The change from a coarser grid to a finer one. -/
noncomputable def change (l : ℕ) (f : ℕ → ℝ) (j r : ℕ) :=
  if r*2^j < 2^l then f (r*2^j) - f (r/2*2^(j+1)) else 0

theorem edge (f : ℕ → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (j r : ℕ) :
    (change l f j (r+1))^2 ≤
      variation f (min ((r+1)*2^j) Limit) - variation f (min (r*2^j) Limit) := by
  have h := monotone f (min_le_min_right Limit (Nat.mul_le_mul_right (2^j) (Nat.le_succ r)))
  unfold change
  split
  · rename_i hr
    have hl : r*2^j ≤ (r+1)/2*2^(j+1) := by
      rw [pow_succ',← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have hu : (r+1)/2*2^(j+1) ≤ (r+1)*2^j := by
      rw [pow_succ',← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have ha (x y : ℕ) : |f x - f y| ≤ 1 := by
      obtain ⟨h1,h2⟩ := hf x
      obtain ⟨h3,h4⟩ := hf y
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [min_eq_left hr.le,← sq_abs,sq]
    exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (ha _ _))
      ((bound f hu).trans (sub_le_sub_left (monotone f ((min_le_left _ _).trans hl)) _))
  simpa using h

theorem level (f : ℕ → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (j : ℕ) :
    ∑ r : Fin Limit, (change l f j r.val)^2 ≤ variation f Limit := by
  have he (i : ℕ) : ∑ r ∈ Finset.range (i+1), (change l f j r)^2 ≤
      variation f (min (i*2^j) Limit) := by
    induction i with
    | zero => simp [change,variation]
    | succ i ih =>
      rw [Finset.sum_range_succ]
      exact le_trans (add_le_add ih (edge (l := l) f hf j i)) (by linarith)
  rw [← Finset.sum_range (fun r ↦ (change l f j r)^2)]
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ Limit))
    (fun _ _ _ ↦ sq_nonneg _)) ((he _).trans (monotone f (min_le_right _ _)))

end

/-! ## A multiscale expansion with one selected term at each depth -/

section

variable {l : ℕ}
local notation "Limit" => 2^l
local notation "IndexSet" => Option (Fin l × Fin (2^l))

noncomputable def coeff (f : ℕ → ℝ) : IndexSet → ℝ
  | none => f 0
  | some (j,r) => change l f j.val r.val

def slot (x : Fin Limit) (j : ℕ) : Fin Limit :=
  ⟨x.val / 2^j,lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt⟩

noncomputable def useAt (x : Fin Limit) : IndexSet → ℝ
  | none => 1
  | some (j,r) => if slot x j.val = r then 1 else 0

theorem coeff_sq (f : ℕ → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) :
    ∑ u : IndexSet, (coeff f u)^2 ≤ 1 + l * variation f Limit := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  apply add_le_add
  · change (f 0)^2 ≤ 1
    exact (pow_le_one₀ (hf 0).1 (hf 0).2)
  simpa only [coeff,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    using Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j ∈ (Finset.univ : Finset (Fin l))) ↦
      level (l := l) f hf j.val)

theorem use_sq (x : Fin Limit) : ∑ u, (useAt x u)^2 = (l:ℝ)+1 := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  have he (j : Fin l) : ∑ r : Fin Limit, (useAt x (some (j,r)))^2 = 1 := by
    simp only [useAt,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0)]
    simp
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp [useAt,add_comm]

theorem level_value (x : Fin Limit) (f : ℕ → ℝ) (j : Fin l) :
    ∑ r : Fin Limit, coeff f (some (j,r)) * useAt x (some (j,r)) =
      f (x.val / 2^j.val * 2^j.val) - f (x.val / 2^(j.val+1) * 2^(j.val+1)) := by
  have ht : x.val / 2^j.val * 2^j.val < Limit :=
    lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt
  simp only [useAt,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [coeff,slot,change,ht,ite_true,Nat.div_div_eq_div_mul,← pow_succ]

theorem evaluate (x : Fin Limit) (f : ℕ → ℝ) :
    f x.val = ∑ u, coeff f u * useAt x u := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [level_value]
  let F := fun j ↦ f (x.val / 2^j * 2^j)
  change _ = f 0 * 1 + ∑ j : Fin l, (F j.val - F (j.val+1))
  rw [← Finset.sum_range (fun j ↦ F j - F (j+1)),Finset.sum_range_sub']
  simp [F,Nat.div_eq_of_lt x.isLt]

end

/-! ## A factor bound from average variation of the conditional responses -/

section

open NativeSpan (Factored factorCost)
variable {n l : ℕ} {G : Type} [Fintype G]
local notation "C" => Fin n → G
local notation "Tab" => Bits n → (Fin n → G) → G → ℝ
local notation "IndexSet" => Option (Fin l × Fin (2^l))

/-- A path may visit a secret repeatedly. It is shared by all
conditional acceptance tests. -/
structure Path (n l : ℕ) where
  atStep : ℕ → Bits n
  address : Bits n → Fin (2^l)
  hit : ∀ s, atStep (address s).val = s

noncomputable def amount (p : Path n l) (J : Tab) :=
  𝔼 T, 𝔼 z, variation (fun i ↦ J (p.atStep i) T z) (2^l)

noncomputable def price (l : ℕ) (L : ℝ) := (1+l*L)*((l:ℝ)+1)

noncomputable def energy (p : Path n l) (J : Tab) :=
  𝔼 T, 𝔼 z, ∑ u : IndexSet, (coeff (fun i ↦ J (p.atStep i) T z) u)^2

theorem factor (p : Path n l) (J : Tab) :
    Factored J (energy p J * ((l:ℝ)+1)) := by
  refine ⟨IndexSet,inferInstance,
    fun u T z ↦ coeff (fun i ↦ J (p.atStep i) T z) u,
    fun u s ↦ useAt (p.address s) u,?_,?_⟩
  · funext s T z
    simpa only [p.hit,NativeSpan.productScore] using
      evaluate (p.address s) (fun i ↦ J (p.atStep i) T z)
  simp only [factorCost,energy,use_sq,Finset.expect_const Finset.univ_nonempty,le_refl]

theorem via_changes [Nonempty G] (p : Path n l) (J : Tab)
    (hv : ∀ t T z, J t T z ∈ Set.Icc (0:ℝ) 1) :
    Factored J (price l (amount p J)) := by
  obtain ⟨I,hI,u,v,he,hf⟩ := factor p J
  refine ⟨I,hI,u,v,he,hf.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  let f := fun (T : C) (z : G) i ↦ J (p.atStep i) T z
  calc
    _ ≤ 𝔼 T, 𝔼 z, (1 + l * variation (f T z) (2^l)) :=
      Finset.expect_le_expect fun T _ ↦ Finset.expect_le_expect fun z _ ↦
        coeff_sq (l := l) (f T z) (fun i ↦ hv _ _ _)
    _ = _ := by
      simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
        ← Finset.mul_expect,f,amount]

open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal

theorem average_variation {X : Type} [Fintype X] (μ : ProbComp X)
    (F : X → ℕ → ℝ) (r : ℕ) :
    variation (fun i ↦ expectation μ (fun x ↦ F x i)) r ≤
      expectation μ (fun x ↦ variation (F x) r) := by
  unfold variation
  refine (Finset.sum_le_sum (fun i _ ↦
    NativeAux.abs_average μ (fun x ↦ F x (i+1)) (fun x ↦ F x i))).trans_eq ?_
  unfold expectation
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem average_mem {X : Type} [Fintype X] (μ : ProbComp X)
    (F : X → ℝ) (hF : ∀ x, F x ∈ Set.Icc (0:ℝ) 1) :
    expectation μ F ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(expectation_const μ 0).symm.le.trans (Span.mono_E μ (fun x ↦ (hF x).1)),
    (Span.mono_E μ (fun x ↦ (hF x).2)).trans (expectation_const μ 1).le⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.NativePath
