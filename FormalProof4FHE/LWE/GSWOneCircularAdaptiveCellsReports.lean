import FormalProof4FHE.LWE.GSWOneCircularAdaptiveCodingTransfer

/-! # Averaging on the classes of an adaptive report -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AdaptiveCells
open Prediction NativeLevel NativeMoment
open NativeCube (Balanced)
open LeftoverHash (binarySubsetSum)
open NativeSparse (flag_bound)

/-! ## Averaging over a cell of an arbitrary report -/

section

variable {X Q : Type} [Fintype X]
local notation "Fn" => X → ℝ
local notation "Cell" => X → Prop

noncomputable def average (C : Cell) (F : Fn) :=
  (𝔼 y, flag (C y) * F y) / density C

def part (L : X → Q) (x : X) := fun y ↦ L y = L x

theorem density_part (L : X → Q) (x : X) : 0 < density (part L x) := by
  rw [density,Fintype.expect_eq_sum_div_card]
  have : Nonempty X := ⟨x⟩
  refine div_pos ?_ (by positivity)
  apply Finset.sum_pos'
  · exact fun i _ ↦ by unfold flag; split <;> norm_num
  exact ⟨x,Finset.mem_univ _,by simp [flag,part]⟩

theorem average_bound (C : Cell) (F : Fn) (hf : ∀ x, |F x| ≤ 1) :
    |average C F| ≤ 1 := by
  rw [average,abs_div,abs_of_nonneg (density_nonneg C)]
  refine div_le_one_of_le₀ ?_ (density_nonneg C)
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun x _ ↦ ?_)
  rw [abs_mul,abs_of_nonneg (show 0 ≤ flag (C x) by unfold flag; split <;> norm_num)]
  exact mul_le_of_le_one_right (by unfold flag; split <;> norm_num) (hf x)

theorem swap (L : X → Q) (J F : Fn) (h : ∀ x y, L y = L x → J y = J x) :
    (𝔼 x, F x * J x) = 𝔼 x, average (part L x) F * J x := by
  let V := fun x y ↦ flag (part L x y) * F y / density (part L x) * J x
  have he (x y) : V x y = flag (part L y x) * (F y / density (part L y) * J y) := by
    by_cases hy : L y = L x
    · have hc : part L y = part L x := by unfold part; rw [hy]
      simp [V,← hc,h x y hy,part,hy,flag]
    simp [V,part,hy,Ne.symm hy,flag]
  have hg (x) : average (part L x) F * J x = 𝔼 y, V x y := by
    simp only [average,V,div_eq_mul_inv,Finset.expect_mul]
  simp only [hg,he]
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro y _
  rw [← Finset.expect_mul]
  change F y * J y = density (part L y) * _
  have ht := density_part L y
  field_simp

theorem small_cells [Fintype Q] (L : X → Q) {θ : ℝ} (ht : 0 ≤ θ) :
    (𝔼 x, flag (density (part L x) < θ)) ≤ Fintype.card Q * θ := by
  let C := fun q : Q ↦ fun x ↦ L x = q
  have he (x) : flag (density (part L x) < θ) =
      ∑ q, flag (C q x) * flag (density (C q) < θ) := by
    rw [Finset.sum_eq_single (L x)]
    · change _ = flag (L x = L x) * flag (density (part L x) < θ)
      simp [flag]
    · intro q _ hq
      simp [C,flag,Ne.symm hq]
    simp
  simp only [he,Finset.expect_sum_comm,← Finset.expect_mul]
  refine le_trans (Finset.sum_le_sum (g := fun _ ↦ θ) (fun q _ ↦ ?_)) ?_
  · change density (C q) * flag (density (C q) < θ) ≤ θ
    unfold flag
    split
    · rw [mul_one]; exact le_of_lt ‹_›
    rw [mul_zero]; exact ht
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end

/-! ## A finite cost for the reports that identify too many bits -/

section

variable {X Q : Type} [Fintype X]
local notation "Fn" => X → ℝ
local notation "Cell" => X → Prop

variable {I : Type} [Fintype I]
local notation "Menu" => I → X → X → Prop

/-- At a fixed input x, each report class containing x belongs to the
given menu. The index can be different at other points in the class. -/
def Reports (C : Menu) (v : ℕ) (J : Fn) :=
  (∀ x, |J x| ≤ 1) ∧ ∃ (Q : Type) (_ : Fintype Q) (L : X → Q),
    Fintype.card Q ≤ 2^v ∧ (∀ x y, L y = L x → J y = J x) ∧
    ∀ x, ∃ i, part L x = C i x

/-- For a linear test it suffices that one such report gives an upper bound.
This permits a mixture of different partitions. -/
def Dominated (C : Menu) (v : ℕ) (J : Fn) :=
  ∀ F : Fn, ∃ H, Reports C v H ∧ (𝔼 x, F x * J x) ≤ 𝔼 x, F x * H x

noncomputable def retained (θ : ℝ) (C : Cell) (F : Fn) : ℝ :=
  if density C < θ then 0 else |average C F|

theorem retained_nonneg (θ : ℝ) (C : Cell) (F : Fn) : 0 ≤ retained θ C F := by
  unfold retained
  split <;> simp

theorem point {F J : Fn} (hf : ∀ x, |F x| ≤ 1) (hj : ∀ x, |J x| ≤ 1)
    (θ : ℝ) (C : Cell) (x : X) :
    average C F * J x ≤ flag (density C < θ) + retained θ C F := by
  have hu := (le_abs_self (average C F * J x)).trans_eq (abs_mul _ _)
  refine hu.trans ((mul_le_of_le_one_right (abs_nonneg _) (hj x)).trans ?_)
  unfold retained flag
  split
  · simpa using average_bound C F hf
  simp

omit [Fintype I] in
theorem report_bound {C : Menu} {v : ℕ} {θ : ℝ} (ht : 0 ≤ θ)
    {F J : Fn} (hf : ∀ x, |F x| ≤ 1) (h : Dominated C v J) :
    ∃ p : X → I, (𝔼 x, F x * J x) ≤ 2^v * θ + 𝔼 x, retained θ (C (p x) x) F := by
  obtain ⟨H,⟨hj,Q,hQ,L,hc,hl,hp⟩,he⟩ := h F
  choose p hi using hp
  refine ⟨p,he.trans ?_⟩
  rw [swap L H F hl]
  have hu := Finset.expect_le_expect (s := Finset.univ) fun x _ ↦
    point hf hj θ (part L x) x
  rw [Finset.expect_add_distrib] at hu
  refine hu.trans (add_le_add ((small_cells L ht).trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ht
  simp only [hi,le_refl]

theorem excess [Nonempty X] {C : Menu} {v : ℕ} {θ : ℝ} (ht : 0 ≤ θ)
    {F J : Fn} (hf : ∀ x, |F x| ≤ 1) (h : Dominated C v J) (r : ℕ) :
    (max 0 ((𝔼 x, F x * J x) - 2^v * θ))^(2^r) ≤
      ∑ i, 𝔼 x, (retained θ (C i x) F)^(2^r) := by
  obtain ⟨p,hp⟩ := report_bound ht hf h
  have hn := Finset.expect_nonneg (s := Finset.univ) fun x _ ↦ retained_nonneg θ (C (p x) x) F
  rw [add_comm] at hp
  refine (pow_le_pow_left₀ (le_max_left _ _) (max_le hn (sub_le_iff_le_add.mpr hp)) _).trans
    ((NativeCube.mean_power _ _).trans ?_)
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  exact Finset.single_le_sum (f := fun i ↦ (retained θ (C i x) F)^(2^r))
    (fun i _ ↦ pow_nonneg (retained_nonneg _ _ _) _) (Finset.mem_univ (p x))

end

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveCells
