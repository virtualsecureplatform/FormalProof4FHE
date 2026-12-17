import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackInterpolationBound

/-! # Random subspaces hitting all classes of an unknown affine map -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.ParitySpace
open Prediction

variable {n : ℕ}

def plus (x y : Bits n) := mix x y (origin n)

theorem commute (x y : Bits n) : plus x y = plus y x := by
  funext i
  simp [plus,mix,origin,Bool.xor_comm]

@[simp] theorem zero (x : Bits n) : plus x (origin n) = x := by
  funext i
  simp [plus,mix,origin]

@[simp] theorem twice (x : Bits n) : plus x x = origin n := by
  funext i
  simp [plus,mix,origin]

@[simp] theorem cancel (x y : Bits n) : plus x (plus x y) = y := by
  funext i
  simp [plus,mix,origin]

theorem assoc (x y z : Bits n) : plus (plus x y) z = plus x (plus y z) := by
  funext i
  simp [plus,mix,origin]

structure Space (D : Finset (Bits n)) : Prop where
  base : origin n ∈ D
  add : ∀ x ∈ D, ∀ y ∈ D, plus x y ∈ D

def extend (D : Finset (Bits n)) (z : Bits n) := D ∪ D.image (plus z)

variable {D : Finset (Bits n)} (hd : Space D)
include hd

theorem space (z : Bits n) : Space (extend D z) := by
  refine ⟨Finset.mem_union_left _ hd.base,?_⟩
  intro x hx y hy
  simp only [extend,Finset.mem_union,Finset.mem_image] at hx hy ⊢
  rcases hx with hx | ⟨a,ha,rfl⟩ <;> rcases hy with hy | ⟨b,hb,rfl⟩
  · exact Or.inl (hd.add _ hx _ hy)
  · exact Or.inr ⟨_,hd.add _ hb _ hx,by rw [commute x,assoc]⟩
  · exact Or.inr ⟨_,hd.add _ ha _ hy,(assoc _ _ _).symm⟩
  · left
    rw [← assoc,commute (plus z a) z,cancel]
    exact hd.add _ ha _ hb

variable {P : Map n} (hp : Flat P)
include hp

def Hits (P : Map n) (D : Finset (Bits n)) := ∀ x, ∃ y ∈ D, P y = P x

theorem shift {z : Bits n} (hz : ¬∃ y ∈ D, P y = P z) (x : Bits n)
    (hx : ∃ a ∈ D, P a = P x) : ¬∃ y ∈ D, P y = P (plus z x) := by
  obtain ⟨a,ha,he⟩ := hx
  rintro ⟨y,hy,hy'⟩
  apply hz
  refine ⟨_,hd.add _ ha _ hy,?_⟩
  unfold plus at *
  rw [hp a y _,he,hy',← hp x _ _]
  change P (plus x (plus z x)) = _
  rw [commute z x,cancel]

theorem growth {z : Bits n} (hz : ¬∃ y ∈ D, P y = P z) :
    (extend D z |>.image P).card = 2 * (D.image P).card := by
  let t := fun u ↦ mix (P z) u (P (origin n))
  have ht : Function.Injective t := by
    intro a b h
    funext i
    have hh := congrFun h i
    simp only [t,mix] at hh
    cases hx : P z i <;> cases hy : P (origin n) i <;> simp_all
  have he : P ∘ plus z = t ∘ P := by
    funext x
    exact hp z x _
  have hsep : Disjoint (D.image P) ((D.image (plus z)).image P) := by
    rw [Finset.disjoint_left]
    intro y hy h
    obtain ⟨_,hx,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨x,hxd,rfl⟩ := Finset.mem_image.mp hx
    exact shift hd hp hz x ⟨x,hxd,rfl⟩ (Finset.mem_image.mp hy)
  rw [extend,Finset.image_union,Finset.card_union_of_disjoint hsep,Finset.image_image,he,
    ← Finset.image_image,Finset.card_image_of_injective _ ht,two_mul]

omit hd hp

noncomputable def trial : ℕ → (Finset (Bits n) → ℝ) → ℝ
  | 0, F => F {origin n}
  | d+1, F => trial d fun D ↦ 𝔼 z, F (extend D z)

theorem mono (d : ℕ) {F G : Finset (Bits n) → ℝ}
    (h : ∀ D, Space D → D.card ≤ 2^d → F D ≤ G D) : trial d F ≤ trial d G := by
  induction d generalizing F G with
  | zero =>
    exact h _ ⟨by simp,by simp⟩ (by simp)
  | succ d ih =>
    apply ih
    intro D hd hc
    refine Finset.expect_le_expect fun z _ ↦ h _ (space hd z) ?_
    apply (Finset.card_union_le _ _).trans
    rw [pow_succ,mul_two]
    exact Nat.add_le_add hc (Finset.card_image_le.trans hc)

theorem scalar (d : ℕ) (r : ℝ) (F : Finset (Bits n) → ℝ) :
    trial d (fun D ↦ r * F D) = r * trial d F := by
  induction d generalizing F with
  | zero => rfl
  | succ d ih => simp only [trial,← Finset.mul_expect,ih]

theorem const (d : ℕ) (r : ℝ) : trial (n := n) d (fun _ ↦ r) = r := by
  induction d with
  | zero => rfl
  | succ d ih => simp [trial,ih]

noncomputable def progress (P : Map n) (d : ℕ) (D : Finset (Bits n)) : ℝ :=
  if Hits P D ∨ 2^d ≤ (D.image P).card then 1 else 0

include hp in
theorem step_bound (d : ℕ) (D : Finset (Bits n)) (hd : Space D) :
    progress P d D ≤ 2 * 𝔼 x, progress P (d+1) (extend D x) := by
  by_cases h : Hits P D
  · have ht (x) : Hits P (extend D x) := by
      intro y
      obtain ⟨a,ha,he⟩ := h y
      exact ⟨a,Finset.mem_union_left _ ha,he⟩
    simp [progress,h,ht]
  unfold Hits at h
  push Not at h
  obtain ⟨z,hz⟩ := h
  let f := fun x ↦ progress P (d+1) (extend D x)
  have he : (𝔼 x, f (plus z x)) = 𝔼 x, f x :=
    Fintype.expect_equiv (exchange z (origin n)) _ _
      (fun x ↦ congrArg f (commute z x))
  change _ ≤ 2 * 𝔼 x, f x
  rw [two_mul]
  have he' : (𝔼 x, f x) + (𝔼 x, f x) = 𝔼 x, (f x + f (plus z x)) := by
    rw [Finset.expect_add_distrib,he]
  rw [he']
  apply Finset.le_expect Finset.univ_nonempty
  intro x _
  have hn (y) : 0 ≤ f y := by unfold f progress; split <;> norm_num
  have hh (y) (hy : ¬∃ a ∈ D, P a = P y) : progress P d D ≤ f y := by
    have hn' : ¬Hits P D := fun h ↦ hy (h y)
    simp only [f,progress,hn',false_or,growth hd hp hy,pow_succ',Nat.ofNat_pos,
      Nat.mul_le_mul_left_iff]
    split_ifs <;> first | norm_num; done | tauto
  by_cases hx : ∃ a ∈ D, P a = P x
  · exact (hh _ (shift hd hp (by simpa using hz) x hx)).trans (le_add_of_nonneg_left (hn x))
  exact (hh _ hx).trans (le_add_of_nonneg_right (hn _))

include hp in
theorem chance (d : ℕ) : 1 ≤ ((2:ℝ)^d) * trial d (progress P d) := by
  induction d with
  | zero => simp [trial,progress]
  | succ d ih =>
    rw [trial,pow_succ,mul_assoc,← scalar]
    exact ih.trans (mul_le_mul_of_nonneg_left (mono d (fun D hd _ ↦ step_bound hp d D hd))
      (by positivity))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.ParitySpace
