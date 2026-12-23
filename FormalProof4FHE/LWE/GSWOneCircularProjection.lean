import FormalProof4FHE.LWE.GSWOneCircularColorTest

/-! # Sampling a signed color projection from two tests -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Projection
open Color Interaction Extrapolate

variable {α : Type} (S U : ProbComp α)

def gate (m : ℕ) (A B : α → ProbComp Bool) :=
  draw fun i : Fin (m+1) ↦ if i = 0 then A else B

theorem gate_delta (m : ℕ) (A B : α → ProbComp Bool) :
    (m+1 : ℝ) * delta S U (gate m A B) = delta S U A + m * delta S U B := by
  rw [gate, delta_draw, Fin.sum_univ_succ, Nat.cast_add, Nat.cast_one,
    mul_div_cancel₀ _ (by positivity)]
  simp

def thin (m : ℕ) [NeZero m] (A : α → ProbComp Bool) :=
  draw fun i : Fin m ↦ if i = 0 then A else fun _ ↦ pure false

theorem thin_delta (m : ℕ) [NeZero m] (A : α → ProbComp Bool) :
    (m:ℝ) * delta S U (thin m A) = delta S U A := by
  rw [thin, delta_draw, mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne m)]
  have hz : delta S U (fun _ ↦ pure false) = 0 := by simp [delta, score]
  simp [apply_ite (delta S U), hz]

variable {n r : ℕ} (A B : Labels r → α → ProbComp Bool)

def choose (V W : Labels r) : α → ProbComp Bool :=
  if W ⊆ V then signed W.card (A (V \ W)) (B (V \ W)) else fun _ ↦ pure false

def bucket (V : Labels r) : α → ProbComp Bool :=
  if V.card ≤ r then drawSet (choose A B V) else fun _ ↦ pure false

def project := drawSet (bucket A B)

variable (F : Groups n → ℝ) (c : ℝ)
  (h : ∀ X : Labels r, X.card ≤ r →
    c * (delta S U (A X) - delta S U (B X)) = Color.response F X)

include h in
theorem bucket_delta (V : Labels r) :
    c * delta S U (bucket A B V) =
      (if V.card ≤ r then mass F V else 0) / 2 / 4^r := by
  have hz : delta S U (fun _ ↦ pure false) = 0 := by simp [delta, score]
  by_cases hv : V.card ≤ r
  · rw [bucket, ite_eq_left hv, ite_eq_left hv, set_delta, ← mul_div_assoc,
      Finset.mul_sum, inversion]
    conv_rhs => lhs; rw [Finset.sum_div]
    have he : V.powerset = Finset.univ.filter (fun W ↦ W ⊆ V) := by ext; simp
    rw [he, Finset.sum_filter]
    congr 1
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    by_cases hw : W ⊆ V
    · rw [choose, ite_eq_left hw, ite_eq_left hw, delta_signed, ← mul_div_assoc,
        mul_left_comm, h _ ((Finset.card_le_card Finset.sdiff_subset).trans hv)]
    · simp [choose, hw, hz]
  · simp [bucket, hv, hz]

include h in
theorem project_delta [NeZero r] :
    (2 * 16^r) * (c * delta S U (project A B)) = F Finset.univ - tail F r := by
  have hf : F Finset.univ = Color.response F (Finset.univ : Labels r) := by
    simp [Color.response, retain]
  rw [hf, decompose, Finset.powerset_univ, tail,
    ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun V : Labels r ↦ r < V.card) (f := mass F), add_sub_cancel_left,
    project, set_delta, ← mul_div_assoc, Finset.mul_sum]
  simp_rw [bucket_delta S U A B F c h]
  rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_filter]
  simp only [not_lt]
  rw [show (16:ℝ) = 4 * 4 by norm_num, mul_pow]
  field_simp

end FormalProof4FHE.LWE.GSWOneCircular.Projection
