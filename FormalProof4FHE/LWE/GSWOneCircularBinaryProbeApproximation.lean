import FormalProof4FHE.LWE.GSWOneCircularPolynomialStoredSecurity

/-! # Approximating an unbounded NOR gate over the binary field -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BinaryProbe
open Finset
open MajorityBasis (Degree)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Signals)

/-! ## Uniform binary projections of a nonzero vector -/

section
variable {X : Type} {n r d : ℕ} {S : Signals X}
local notation "K" => ZMod 2
local notation "Vec" => Fin n → ZMod 2

noncomputable def zeroAt (v u : Vec) : ℝ := if v ⬝ᵥ u = 0 then 1 else 0

theorem half (v : Vec) (hv : v ≠ 0) :
    (𝔼 u : Vec, zeroAt v u) = 1/2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  have hi' : v i = 1 := (show ∀ a : K, a ≠ 0 → a = 1 by decide) (v i) hi
  let y : Vec := Pi.single i 1
  have ht (u : Vec) : zeroAt v u + zeroAt v (u+y) = 1 := by
    simp only [zeroAt,y,dotProduct_add,dotProduct_single,hi',one_mul]
    exact (show ∀ a : K, (if a = 0 then (1:ℝ) else 0) +
        (if a+1 = 0 then 1 else 0) = 1 by
      intro a
      rcases (show ∀ z : K, z = 0 ∨ z = 1 by decide) a with rfl|rfl <;>
        simp [show (1:K)+1 = 0 by decide]) _
  have he : (𝔼 u, zeroAt v (u+y)) = 𝔼 u, zeroAt v u :=
    Fintype.expect_equiv (Equiv.addRight y) _ _ fun _ ↦ rfl
  have hh : (𝔼 u, zeroAt v u) + (𝔼 u, zeroAt v (u+y)) = 1 := by
    rw [← expect_add_distrib]
    simp only [ht,expect_const univ_nonempty]
  rw [he] at hh
  linarith

theorem repeat_half (r : ℕ) (v : Vec) (hv : v ≠ 0) :
    (𝔼 U : Fin r → Fin n → K, ∏ j, zeroAt v (U j)) = (1/2:ℝ)^r := by
  rw [← half v hv,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_pow,Fintype.sum_pow]

end

/-! ## A binary polynomial for an unbounded NOR gate -/

section
variable {X : Type} {n r d : ℕ} {S : Signals X}
local notation "K" => ZMod 2
local notation "Vec" => Fin n → ZMod 2
local notation "Tape" => Fin r → Fin n → ZMod 2

def norGate (v : Vec) : K := if v = 0 then 1 else 0
def trial (U : Tape) (v : Vec) : K := ∏ j, (1 + v ⬝ᵥ U j)

theorem trial_eq (U : Tape) (v : Vec) :
    trial U v = if ∀ j, v ⬝ᵥ U j = 0 then 1 else 0 := by
  have he : ∀ z : K, 1 + z = if z = 0 then 1 else 0 := by decide
  unfold trial
  simp only [he,MajorityBasis.every]

noncomputable def miss (a b : K) : ℝ := if a = b then 0 else 1

theorem miss_nonneg (a b : K) : 0 ≤ miss a b := by
  unfold miss
  split <;> norm_num

theorem miss_le (a b : K) : miss a b ≤ 1 := by
  unfold miss
  split <;> norm_num

theorem triangle (a b c : K) : miss a c ≤ miss a b + miss b c := by
  unfold miss
  split_ifs <;> norm_num
  grind

theorem point (v : Vec) :
    (𝔼 U : Tape, miss (norGate v) (trial U v)) ≤ (1/2:ℝ)^r := by
  by_cases hv : v = 0
  · subst v
    have hz (U : Tape) : trial U 0 = 1 := by simp [trial]
    simp only [hz,norGate,miss,↓reduceIte,expect_const univ_nonempty]
    positivity
  refine le_trans ?_ (repeat_half r v hv).le
  refine expect_le_expect fun U _ ↦ ?_
  simp only [trial_eq,norGate,ite_eq_right hv,zeroAt,prod_boole,mem_univ,forall_true_left]
  split <;> simp [miss]

end

/-! ## Degree behaves multiplicatively under NOR approximation -/

section
variable {X : Type} {n r d : ℕ} {S : Signals X}
local notation "Vec" => Fin n → ZMod 2
local notation "Tape" => Fin r → Fin n → ZMod 2

variable {V : Set (X → ZMod 2)} {P : Fin n → X → ZMod 2}

theorem sum_degree (hp : ∀ i, Degree V d (P i)) (s : Finset (Fin n)) :
    Degree V d (fun x ↦ ∑ i ∈ s, P i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .const d 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact .plus (hp i) ih

theorem dot_degree (hp : ∀ i, Degree V d (P i)) (u : Vec) :
    Degree V d (fun x ↦ (fun i ↦ P i x) ⬝ᵥ u) := by
  refine sum_degree (P := fun i x ↦ P i x * u i) ?_ univ
  exact fun i ↦ .times (hp i) (.const 0 (u i))

theorem trial_degree (hp : ∀ i, Degree V d (P i)) (U : Tape) :
    Degree V (r*d) (fun x ↦ trial U (fun i ↦ P i x)) := by
  have he (j : Fin r) :
      Degree V d (fun x ↦ 1 + ((fun i ↦ P i x) ⬝ᵥ U j)) :=
    .plus (.const d 1) (dot_degree hp (U j))
  simpa only [card_univ,Fintype.card_fin,trial] using MajorityBasis.product univ he

end

/-! ## Fixing projections under any nonnegative input weights -/

section
variable {X : Type} {n r d : ℕ} {S : Signals X}
local notation "K" => ZMod 2
local notation "Vec" => Fin n → ZMod 2
variable [Fintype X] {w : X → ℝ}

noncomputable def err (w : X → ℝ) (f g : X → K) := ∑ x, w x * miss (f x) (g x)

theorem self (w : X → ℝ) (f : X → K) : err w f f = 0 := by simp [err, miss]

theorem trans (hw : ∀ x, 0 ≤ w x) (f g h : X → K) :
    err w f h ≤ err w f g + err w g h := by
  unfold err
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (triangle _ _ _) (hw x)

theorem one_gate (hw : ∀ x, 0 ≤ w x) (G : (Vec) → K) (f g : Fin n → X → K) :
    err w (fun x ↦ G (fun i ↦ f i x)) (fun x ↦ G (fun i ↦ g i x)) ≤
      ∑ i, err w (f i) (g i) := by
  unfold err
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw x)
  by_cases he : ∀ i, f i x = g i x
  · simp [miss,he]
  push Not at he
  obtain ⟨i,hi⟩ := he
  refine (miss_le _ _).trans ?_
  have hh := single_le_sum (s := univ) (f := fun j ↦ miss (f j x) (g j x))
    (fun j _ ↦ miss_nonneg _ _) (mem_univ i)
  rwa [show miss (f i x) (g i x) = 1 from ite_eq_right hi] at hh

theorem choose (r : ℕ) (hw : ∀ x, 0 ≤ w x) (f : X → Vec) :
    ∃ U : Fin r → Fin n → K, err w (norGate ∘ f) (trial U ∘ f) ≤ (∑ x, w x)*(1/2:ℝ)^r := by
  obtain ⟨U,_,hU⟩ := exists_min_image univ
    (fun U : Fin r → Fin n → K ↦ err w (norGate ∘ f) (trial U ∘ f)) univ_nonempty
  refine ⟨U,(le_expect univ_nonempty hU).trans ?_⟩
  unfold err
  rw [expect_sum_comm,sum_mul]
  refine sum_le_sum fun x _ ↦ ?_
  rw [← mul_expect]
  exact mul_le_mul_of_nonneg_left (point _) (hw x)

end

end FormalProof4FHE.LWE.GSWOneCircular.BinaryProbe
