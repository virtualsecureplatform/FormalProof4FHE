import FormalProof4FHE.LWE.GSWOneCircularCornerList

/-! # Sharp coefficient loss for exact linear combinations of product table laws -/

open scoped FormalProof4FHE BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Corner
open Orbit

variable {q d : ℕ} (hq : 2 ∣ q)

def parity (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

theorem four (a b c e : ZMod 2) (h : a+b+c+e = 1) :
    |parity a + parity b + parity c + parity e| = 2 := by
  have hb : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hb a with rfl|rfl <;> rcases hb b with rfl|rfl <;>
    rcases hb c with rfl|rfl <;> rcases hb e with rfl|rfl <;>
    first | exact absurd h (by decide) | norm_num [parity]

def witness (S : Finset (Triangle.Index d)) (z : Pivots q d) :=
  ∏ i ∈ S, parity (ZMod.castHom hq (ZMod 2) (z i))

theorem row_bias (T : Table q d) (h : Valid T) (i : Triangle.Index d) :
    |𝔼 t, parity (ZMod.castHom hq (ZMod 2) (T i t))| = 1/2 := by
  have hh := congrArg (ZMod.castHom hq (ZMod 2)) (h i)
  simp only [map_add, map_one] at hh
  have hv := four _ _ _ _ hh
  rw [Fintype.expect_eq_sum_div_card, abs_div]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_prod, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_ofNat, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  convert congrArg (fun x : ℝ ↦ x / (2*2)) hv using 1
  · dsimp; congr 2; ring
  · norm_num

theorem product_bias (T : Table q d) (h : Valid T) (S : Finset (Triangle.Index d)) :
    |avg (witness hq S) T| = (1/2)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [avg, witness]
  | @insert i S hi ih =>
    have he (w : Tape d) (t : Word) :
        witness hq (insert i S) (Function.update (base T w) i (T i t)) =
          witness hq S (base T w) * parity (ZMod.castHom hq (ZMod 2) (T i t)) := by
      unfold witness
      rw [Finset.prod_insert hi, Function.update_self, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (show j ≠ i from fun e ↦ hi (e ▸ hj))]
    have hr := refresh (witness hq (insert i S)) T i (T i)
    rw [Function.update_eq_self] at hr
    simp_rw [he, ← Finset.mul_expect] at hr
    rw [← Finset.expect_mul] at hr
    rw [hr, abs_mul, row_bias hq T h, Finset.card_insert_of_notMem hi, pow_succ]
    rw [avg] at ih
    rw [ih]

include hq in
theorem necessary {ι : Type} [Fintype ι] (S : Finset (Triangle.Index d))
    (T : ι → Table q d) (h : ∀ i, Valid (T i)) (c : ι → ℝ)
    (R : Table q d) (hz : ∀ i ∈ S, R i = 0)
    (hex : ∀ f, avg f R = ∑ i, c i * avg f (T i)) :
    2^S.card ≤ ∑ i, |c i| := by
  have ha : avg (witness hq S) R = 1 := by
    have hw (w : Tape d) : witness hq S (base R w) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      simp [base, hz i hi, parity]
    simp [avg, hw]
  rw [hex] at ha
  have hb := Finset.abs_sum_le_sum_abs (fun i ↦ c i * avg (witness hq S) (T i)) Finset.univ
  rw [ha, abs_one] at hb
  simp_rw [abs_mul, fun i ↦ product_bias hq (T i) (h i) S] at hb
  rw [← Finset.sum_mul, one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul] at hb
  exact hb

end FormalProof4FHE.LWE.GSWOneCircular.Corner
