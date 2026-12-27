import FormalProof4FHE.LWE.GSWOneCircularPairWalkResample

/-! # Detecting an active queried pair by short walks -/

open Filter
open scoped BigOperators Classical FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.PairWalk

open WalkFilter (mass pairing Contracts)
open Function (update)

/-! ## Lists containing a specified first endpoint -/

section

variable {r h : ℕ} [NeZero r] [NeZero h]
local notation "Letter" => Fin r
local notation "Place" => Fin h
local notation "State" => Fin h → Fin r
local notation "FieldA" => (Fin h → Fin r) → ℝ

def contains (x : State) (i : Letter) := ∃ u, x u = i

def vanishes (f : FieldA) (i j : Letter) :=
  ∀ x, contains x i → contains x j → f x = 0

noncomputable def part (f : FieldA) (i : Letter) (x : State) :=
  if contains x i then (f x)^2 else 0

omit [NeZero h] in
theorem fixed (f : FieldA) (x : State) (a : Letter) :
    (𝔼 u, move f x u a) ≤ (r:ℝ) * cost f x := by
  have hr : (r:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  rw [cost,Finset.mul_expect]
  refine Finset.expect_le_expect fun u _ ↦ ?_
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,mul_div_cancel₀ _ hr]
  exact Finset.single_le_sum (f := move f x u) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)

omit [NeZero h] in
theorem at_most_one (hh : 2 ≤ h) (u : Place) (a : ℝ) (ha : 0 ≤ a)
    (F : Place → ℝ) (hf : 0 ≤ F u) (he : ∀ v, v ≠ u → a ≤ F v) :
    a ≤ 2 * 𝔼 v, F v := by
  have hn : 2 ≤ (h:ℝ) := by exact_mod_cast hh
  have hs : ∑ v : Place, (if u = v then 0 else a) ≤ ∑ v, F v := by
    apply Finset.sum_le_sum
    intro v _
    by_cases hv : v = u
    · simpa [hv] using hf
    simpa [Ne.symm hv] using he v hv
  have heq (v : Place) : (if u = v then 0 else a) = a - (if u = v then a else 0) := by
    split <;> simp
  simp only [heq,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at hs
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,← mul_div_assoc,
    le_div_iff₀ (by linarith : (0:ℝ) < h)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) ha]

omit [NeZero h] in
theorem present {f : FieldA} {i j : Letter} (hh : 2 ≤ h) (hv : vanishes f i j) (x : State) :
    part f i x ≤ 2 * ((r:ℝ) * cost f x) := by
  rw [part]
  split
  next hx =>
    obtain ⟨u,hu⟩ := hx
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (fixed f x j) (by norm_num : (0:ℝ) ≤ 2))
    refine at_most_one hh u _ (sq_nonneg _) _ (sq_nonneg _) ?_
    intro v hne
    have hz := hv (update x v j) ⟨u,by rw [Function.update_apply,ite_eq_right hne.symm,hu]⟩
      ⟨v,Function.update_self _ _ _⟩
    simp [move,hz]
  have := nonneg f x
  positivity

end

/-! ## Accounting for the unique occurrence after insertion -/

section

variable {r h : ℕ} [NeZero r] [NeZero h]
local notation "Letter" => Fin r
local notation "Place" => Fin h
local notation "State" => Fin h → Fin r
local notation "FieldA" => (Fin h → Fin r) → ℝ

noncomputable def insert (f : FieldA) (i : Letter) (x : State) (u : Place) :=
  if contains x i then 0 else (f (update x u i))^2

def sole (x : State) (i : Letter) (u : Place) := x u = i ∧ ∀ v, x v = i → v = u

noncomputable def weight (f : FieldA) (i : Letter) (x : State) (u : Place) :=
  if sole x i u then (f x)^2 else 0

omit [NeZero r] [NeZero h] in
theorem total (f : FieldA) (i : Letter) (x : State) :
    ∑ u, weight f i x u ≤ part f i x := by
  by_cases he : ∃ u, sole x i u
  · obtain ⟨u,hu⟩ := he
    rw [Finset.sum_eq_single u,weight,part,ite_eq_left hu,
      ite_eq_left (show contains x i from ⟨u,hu.1⟩)]
    · intro v _ hv
      exact ite_eq_right (fun h ↦ hv (hu.2 _ h.1))
    · simp
  have hn (u : Place) : ¬ sole x i u := fun h ↦ he ⟨_,h⟩
  simp only [weight,ite_eq_right (hn _),Finset.sum_const_zero,part]
  split <;> positivity

omit [NeZero r] [NeZero h] in
theorem single (f : FieldA) (i : Letter) (u : Place) (x : State) (a : Letter) :
    (if i = x u then insert f i (update x u a) u else 0) ≤ weight f i x u := by
  have hz : 0 ≤ weight f i x u := by unfold weight; split <;> positivity
  by_cases hi : i = x u
  · rw [ite_eq_left hi,insert]
    split
    · exact hz
    next he =>
      have hs : sole x i u := by
        refine ⟨hi.symm,fun v hv ↦ ?_⟩
        by_contra h
        exact he ⟨v,by rw [Function.update_apply,ite_eq_right h,hv]⟩
      rw [weight,ite_eq_left hs,Function.update_idem,hi,Function.update_eq_self]
  rw [ite_eq_right hi]
  exact hz

omit [NeZero h] in
theorem entering (f : FieldA) (i : Letter) (u : Place) :
    (𝔼 x, insert f i x u) ≤ (r:ℝ) * 𝔼 x, weight f i x u := by
  have hr : (r:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  let w (x : State) (a : Letter) := if i = a then insert f i x u else 0
  have he (x : State) : insert f i x u = (r:ℝ) * 𝔼 a, w x a := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,mul_div_cancel₀ _ hr]
    simp [w]
  simp_rw [he]
  rw [← Finset.mul_expect,exchange u w]
  refine mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun x _ ↦ ?_) (by positivity)
  exact Finset.expect_le Finset.univ_nonempty fun a _ ↦ single _ _ _ _ _

theorem inserted (f : FieldA) (i : Letter) :
    (h:ℝ) * (𝔼 x, 𝔼 u, insert f i x u) ≤ (r:ℝ) * 𝔼 x, part f i x := by
  have hh : (h:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne h
  rw [Finset.expect_comm,Fintype.expect_eq_sum_div_card,Fintype.card_fin,mul_div_cancel₀ _ hh]
  refine (Finset.sum_le_sum (fun u _ ↦ entering f i u)).trans ?_
  rw [← Finset.mul_sum,← Finset.expect_sum_comm]
  exact mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun _ _ ↦ total _ _ _) (by positivity)

end

/-! ## Contraction from one pair on which the function vanishes -/

section

variable {r h : ℕ} [NeZero r] [NeZero h]
local notation "Letter" => Fin r
local notation "Place" => Fin h
local notation "State" => Fin h → Fin r
local notation "FieldA" => (Fin h → Fin r) → ℝ

theorem point (f : FieldA) (i : Letter) (x : State) :
    (f x)^2 ≤ part f i x + 2 * ((r:ℝ) * cost f x) + 2 * (𝔼 u, insert f i x u) := by
  refine le_trans ?_ (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (fixed f x i) (by norm_num : (0:ℝ) ≤ 2))) le_rfl)
  rw [Finset.mul_expect,Finset.mul_expect,
    ← Finset.expect_const (Finset.univ_nonempty (α := Place)) (part f i x),
    ← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  refine Finset.le_expect Finset.univ_nonempty fun u _ ↦ ?_
  by_cases hh : contains x i
  · simp only [part,insert,ite_eq_left hh,move]
    nlinarith [sq_nonneg (f (update x u i) - f x)]
  simp only [part,insert,ite_eq_right hh,move]
  nlinarith [sq_nonneg (2*f (update x u i) - f x)]

theorem gap {f : FieldA} {i j : Letter} (hh : 2 ≤ h) (hr : h ≤ r)
    (hv : vanishes f i j) :
    (h:ℝ) * mass f ≤ 8 * r^2 * bill f := by
  have hn : 0 ≤ bill f := Finset.expect_nonneg fun x _ ↦ nonneg f x
  have hp : (𝔼 x, part f i x) ≤ 2 * ((r:ℝ) * bill f) := by
    rw [bill,Finset.mul_expect,Finset.mul_expect]
    exact Finset.expect_le_expect fun x _ ↦ present hh hv x
  have hu := Finset.expect_le_expect (s := Finset.univ) (fun x _ ↦ point f i x)
  simp only [Finset.expect_add_distrib,← Finset.mul_expect] at hu
  change mass f ≤ (𝔼 x, part f i x) + 2 * ((r:ℝ)*bill f) +
    2 * (𝔼 x, 𝔼 u, insert f i x u) at hu
  have hc : (h:ℝ) ≤ r := by exact_mod_cast hr
  have hx := mul_le_mul_of_nonneg_right hc (show 0 ≤ (r:ℝ) * bill f by positivity)
  have hz := mul_le_mul_of_nonneg_left hp (show 0 ≤ (r:ℝ) by positivity)
  have hw := mul_le_mul_of_nonneg_left hp (show 0 ≤ (h:ℝ) by positivity)
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ (h:ℝ) by positivity),
    inserted f i,hz,hw,hx]

theorem contracts {f : FieldA} {i j : Letter} {m : ℕ} (hh : 2 ≤ h) (hr : h ≤ r)
    (hv : vanishes f i j) (hm : 48*r^2 ≤ m^2*h) :
    (m:ℝ)^2 * mass (walk f) ≤ ((m:ℝ)^2 - 3) * mass f := by
  have hn : 0 ≤ mass f := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have hc : 48*(r:ℝ)^2 ≤ (m:ℝ)^2*h := by exact_mod_cast hm
  have : 0 < r := by omega
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)^2 by positivity)
  have h1 := mul_le_mul_of_nonneg_right hc hn
  have h2 := mul_le_mul_of_nonneg_left (gap hh hr hv) (show 0 ≤ (m:ℝ)^2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left (loss f) (show 0 ≤ (m:ℝ)^2*(r:ℝ)^2 by positivity)
  linarith only [h1,h2,h3]

end

/-! ## A uniform approximation to absence of any marked pair -/

section

variable {r h : ℕ} [NeZero r] [NeZero h]
local notation "State" => Fin h → Fin r
local notation "FieldA" => (Fin h → Fin r) → ℝ

variable (R : Fin r → Fin r → Prop)

def clear (x : State) := ∀ u v, ¬ R (x u) (x v)

def empty := ∀ i j, ¬ R i j

noncomputable def mask (f : FieldA) (x : State) := if clear R x then f x else 0

noncomputable def killed (f : FieldA) := mask R (walk (mask R f))

noncomputable def estimate (h m j : ℕ) := WalkFilter.output (killed (h := h) R) m j

omit [NeZero r] [NeZero h] in
theorem mask_le (f : FieldA) : mass (mask R f) ≤ mass f := by
  refine Finset.expect_le_expect fun x _ ↦ ?_
  rw [mask]
  split <;> simp [sq_nonneg]

omit [NeZero r] [NeZero h] in
theorem mask_pair (f g : FieldA) : pairing (mask R f) g = pairing f (mask R g) := by
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [mask,mask]
  split <;> simp

omit [NeZero r] [NeZero h] in
theorem symmetric : WalkFilter.Symmetric (killed (h := h) R) := by
  intro f g
  rw [killed,killed,mask_pair,mask_pair]
  exact symm _ _

theorem constant (he : empty R) (c : ℝ) :
    killed (h := h) R (fun _ ↦ c) = fun _ ↦ c := by
  have ha (x : State) : clear R x := fun _ _ ↦ he _ _
  funext x
  simp only [killed,mask,ha,ite_true,walk,atSite,Finset.expect_const Finset.univ_nonempty]

theorem contraction {m : ℕ} (hh : 2 ≤ h) (hr : h ≤ r) (hm : 48*r^2 ≤ m^2*h)
    (he : ¬ empty R) (f : FieldA) :
    (m:ℝ)^2 * mass (killed R f) ≤ ((m:ℝ)^2-3) * mass f := by
  unfold empty at he
  push Not at he
  obtain ⟨i,j,hij⟩ := he
  have hv : vanishes (mask R f) i j := by
    rintro x ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ite_eq_right (fun hx ↦ hx u v hij)
  have hl : 3 ≤ (m:ℝ)^2 := by
    have h3 : 3 ≤ m^2 := by
      by_contra! hlt
      nlinarith [Nat.mul_le_mul_right h (show m^2 ≤ 2 by omega)]
    exact_mod_cast h3
  refine (mul_le_mul_of_nonneg_left (mask_le R (walk (mask R f))) (sq_nonneg _)).trans ?_
  exact (contracts hh hr hv hm).trans (mul_le_mul_of_nonneg_left
    (mask_le R f) (sub_nonneg.mpr hl))

theorem accuracy {m : ℕ} (hh : 2 ≤ h) (hr : h ≤ r) (hm : 48*r^2 ≤ m^2*h) (j : ℕ) :
    |estimate R h m j - (if empty R then 1 else 0)| ≤ WalkFilter.toll m j := by
  by_cases he : empty R
  · rw [estimate,ite_eq_left he,WalkFilter.one (constant R he),sub_self,abs_zero]
    unfold WalkFilter.toll
    positivity
  rw [ite_eq_right he,sub_zero]
  have hm' : 0 < m := by
    by_contra! h0
    have heq : m = 0 := by omega
    simp [heq] at hm
    omega
  exact WalkFilter.small hm' (symmetric R) (contraction R hh hr hm he) j

end

end FormalProof4FHE.LWE.GSWOneCircular.PairWalk
