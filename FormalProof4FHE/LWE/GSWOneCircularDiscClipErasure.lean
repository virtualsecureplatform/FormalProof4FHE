import FormalProof4FHE.LWE.GSWOneCircularDiscClipGeometry

/-! # Variable radii for a finite set of separated phases -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DiscClip
open scoped ComplexConjugate

/-! ## An entrywise cost for retaining one of several phases -/

section
variable {U : Type}

/-- Separation of a finite set of unit phases by small open arcs. -/
structure Arc (φ : U → ℂ) (θ : ℝ) : Prop where
  nonneg : 0 ≤ θ
  lt : θ < 1
  unit : ∀ x, ‖φ x‖ = 1
  pair : ∀ x y, x ≠ y → ‖φ x + φ y‖ ≤ 2*θ

theorem available {J : Type} [Fintype J] [Fintype U] (φ : J → U → ℂ)
    (hu : ∀ j x, ‖φ j x‖ = 1) (hi : ∀ j, Function.Injective (φ j)) :
    ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ ∀ j, Arc (φ j) θ := by
  let f : Option (J × U × U) → ℝ
    | none => 0
    | some (j,x,y) => if x = y then 0 else ‖φ j x + φ j y‖ / 2
  have hf (t) : f t < 1 := by
    rcases t with _|⟨j,x,y⟩
    · exact zero_lt_one
    dsimp only [f]
    split
    · exact zero_lt_one
    rename_i h
    have he : 0 < ‖φ j x - φ j y‖^2 :=
      sq_pos_of_pos (norm_sub_pos_iff.mpr ((hi j).ne h))
    have hs : ‖φ j x + φ j y‖^2 + ‖φ j x - φ j y‖^2 = 4 := by
      rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_add,Complex.normSq_sub]
      simp only [Complex.normSq_eq_norm_sq,hu]
      ring
    nlinarith only [he,hs]
  obtain ⟨t,_,ht⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have h₀ : 0 ≤ f t := ht none (Finset.mem_univ _)
  refine ⟨f t,h₀,hf t,fun j ↦ ⟨h₀,hf t,hu j,?_⟩⟩
  intro x y h
  have hh := ht (some (j,x,y)) (Finset.mem_univ _)
  simp only [f,ite_eq_right h] at hh
  linarith

variable {φ : U → ℂ} {θ : ℝ} (ha : Arc φ θ)
noncomputable def excess (φ : U → ℂ) (θ : ℝ) (p : ℂ) (x : U) :=
  max (dot p (φ x) - θ * ‖p‖) 0

include ha in
theorem unique (p : ℂ) {x y : U} (hx : 0 < excess φ θ p x) (hy : 0 < excess φ θ p y) :
    x = y := by
  simp only [excess,lt_max_iff,lt_self_iff_false,or_false] at hx hy
  by_contra h
  have hh := (upper p _).trans (mul_le_mul_of_nonneg_left (ha.pair x y h) (norm_nonneg _))
  rw [flip,add,flip (φ x),flip (φ y)] at hh
  linarith

include ha in
theorem height (p : ℂ) (x : U) : excess φ θ p x ≤ (1-θ)*‖p‖ := by
  have he := upper p (φ x)
  rw [ha.unit] at he
  exact max_le (by linarith) (mul_nonneg (sub_nonneg.mpr ha.lt.le) (norm_nonneg p))

noncomputable def slack (Q : ℕ) (θ : ℝ) := (1-θ)/(Q:ℝ)

variable [Fintype U] [Nonempty U]
local notation "Q" => Fintype.card U

omit [Nonempty U] in
include ha in
theorem average (p : ℂ) : (𝔼 x, excess φ θ p x) ≤ slack Q θ * ‖p‖ := by
  rw [Finset.expect_eq_sum_div_card,Finset.card_univ,slack,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  by_cases h : ∃ x, 0 < excess φ θ p x
  · obtain ⟨x,hx⟩ := h
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · exact height ha p x
    intro y _ hy
    exact le_antisymm (le_of_not_gt (fun h ↦ hy (unique ha p h hx))) (le_max_right _ _)
  refine (Finset.sum_nonpos (fun x _ ↦ le_of_not_gt (fun hx ↦ h ⟨x,hx⟩))).trans ?_
  exact mul_nonneg (sub_nonneg.mpr ha.lt.le) (norm_nonneg _)

noncomputable def cap (φ : U → ℂ) (θ : ℝ) (p : ℂ) (x : U) :=
  excess φ θ p x - 𝔼 y, excess φ θ p y

theorem cap_mean (φ : U → ℂ) (θ : ℝ) (p : ℂ) : (𝔼 x, cap φ θ p x) = 0 := by
  simp [cap,Finset.expect_sub_distrib]

include ha in
theorem cap_bound (p : ℂ) (x : U) : |cap φ θ p x| ≤ ‖p‖ := by
  have h (y) : excess φ θ p y ≤ ‖p‖ := (height ha p y).trans
    (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ha.nonneg]))
  have h₁ : 0 ≤ 𝔼 y, excess φ θ p y := Finset.expect_nonneg fun _ _ ↦ le_max_right _ _
  have h₂ := Finset.expect_le Finset.univ_nonempty fun y _ ↦ h y
  have h₃ : 0 ≤ excess φ θ p x := le_max_right _ _
  rw [cap,abs_le]
  constructor <;> linarith [h x]

omit [Nonempty U] in
include ha in
theorem dominates (p : ℂ) (x : U) {v : ℂ} {g : ℝ}
    (hv : v = 0 ∧ g = 0 ∨ v = φ x ∧ g = 1) :
    dot p v - (slack Q θ + θ*g)*‖p‖ ≤ cap φ θ p x := by
  unfold cap
  rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h : 0 ≤ excess φ θ p x := le_max_right _ _
    have he : dot p 0 = 0 := by simp [dot]
    linarith [average ha p]
  have h : dot p (φ x) - θ*‖p‖ ≤ excess φ θ p x := le_max_left _ _
  linarith [average ha p]

end

/-! ## A common exceptional set for all choices of erased positions -/

section
open PhaseClipping (flag cost loss tail union_bound)

variable {I J U : Type} [Fintype I] [Fintype U] [Nonempty U]
local notation "Q" => Fintype.card U

def Safe (φ : U → ℂ) (θ : ℝ) (D : ℕ) (w : J → I → ℂ) (x : I → U) :=
  ∀ s : Fin (D^2) → Bool × Bool × J,
    (𝔼 i, cap φ θ (plan w s i) (x i)) ≤ (D:ℝ)/4

variable [Nonempty I] {φ : U → ℂ} {θ : ℝ} (ha : Arc φ θ)

include ha in
theorem fixed [DecidableEq I] {D : ℕ} (hD : 0 < D) (p : I → ℂ)
    (hp : ∀ i, ‖p i‖ ≤ (D:ℝ)^2 * 2) :
    (𝔼 x : I → U, flag ((D:ℝ)/4 < 𝔼 i, cap φ θ (p i) (x i))) ≤
      loss (Fintype.card I) D := by
  let d : ℝ := D
  have hd : 1 ≤ d := by
    unfold d
    exact_mod_cast Nat.succ_le_of_lt hD
  have hd' : 0 < d := by linarith
  let t := 1/(1800*d^3)
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : t * (15*d^2) ≤ 1 := by
    unfold t
    field_simp
    nlinarith
  have hb (i : I) (x : U) : |cap φ θ (p i) x| ≤ 15*d^2 := by
    refine (cap_bound ha _ _).trans ?_
    change ‖p i‖ ≤ 15*(D:ℝ)^2
    linarith only [hp i,sq_nonneg (D:ℝ)]
  refine (tail (fun i ↦ cap φ θ (p i)) ht hu hb (fun i ↦ cap_mean _ _ _) (d/4)).trans ?_
  unfold loss t
  apply le_of_eq
  congr 1
  change _ = -(Fintype.card I:ℝ) / (14400 * d^2)
  field_simp
  ring

include ha in
theorem failure [Fintype J] [DecidableEq I] {D : ℕ} (hD : 0 < D)
    {w : J → I → ℂ} (hw : ∀ j i, ‖w j i‖ ≤ 2) :
    (𝔼 x, flag (¬Safe φ θ D w x)) ≤ cost (Fintype.card I) D (2*Fintype.card J) := by
  let p := fun (x : I → U) (s : Fin (D^2) → Bool × Bool × J) ↦
    (D:ℝ)/4 < 𝔼 i, cap φ θ (plan w s i) (x i)
  have he (x : I → U) : (¬Safe φ θ D w x) = (∃ j, p x j) := by
    simp only [Safe,not_forall,not_le,p]
  have h (s : Fin (D^2) → Bool × Bool × J) : (𝔼 x, flag (p x s)) ≤
      loss (Fintype.card I) D := by
    exact fixed ha hD _ fun i ↦ by simpa using length_bound hw s i
  simp only [he]
  refine (union_bound h).trans ?_
  simp only [cost,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold loss; positivity)
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

theorem slack_range {n : ℕ} (hq : 0 < n) {t : ℝ} (ht : t ≤ 1) :
    0 ≤ slack n t ∧ slack n t + t ≤ 1 := by
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hq
  have he : 0 ≤ 1-t := sub_nonneg.mpr ht
  unfold slack
  exact ⟨by positivity,by linarith [div_le_self he h]⟩

include ha in
theorem erase {D : ℕ} (hD : 0 < D) {w : J → I → ℂ} (hw : ∀ j i, ‖w j i‖ ≤ 2)
    {x : I → U} (hs : Safe φ θ D w x) {v : I → ℂ} {g : I → ℝ}
    (hv : ∀ i, v i = 0 ∧ g i = 0 ∨ v i = φ (x i) ∧ g i = 1) :
    ∃ b, Matches (D:ℝ) (fun i ↦ slack Q θ + θ*g i) w v b := by
  obtain ⟨h₁,h₂⟩ := slack_range (Fintype.card_pos (α := U)) ha.lt.le
  have ht := ha.nonneg
  refine approximate ?_ hw D hD ?_ (fun s ↦ le_trans ?_ (hs s))
  · intro i
    rcases hv i with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] <;> positivity
  · intro i
    rcases hv i with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] <;> linarith
  exact Finset.expect_le_expect fun i _ ↦ dominates ha _ _ (hv i)

end

end FormalProof4FHE.LWE.GSWOneCircular.DiscClip
