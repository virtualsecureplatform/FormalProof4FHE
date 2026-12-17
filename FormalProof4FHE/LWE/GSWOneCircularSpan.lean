import FormalProof4FHE.LWE.GSWOneCircularQueryGame

/-! # Pairwise independent queries with a short list of guessed labels -/

open OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.Span

variable {m : ℕ} {G : Type} [AddCommGroup G]

abbrev Seed (G : Type) (m : ℕ) := G × (Fin m → G)

def atIndex (R : Seed G m) (i : Fin (2^m)) : G :=
  R.1 + ∑ j, if i.val.testBit j.val then R.2 j else 0

theorem linear (R S : Seed G m) (i : Fin (2^m)) :
    atIndex (R + S) i = atIndex R i + atIndex S i := by
  have h (j : Fin m) : (if i.val.testBit j.val then (R+S).2 j else 0) =
      (if i.val.testBit j.val then R.2 j else 0) + (if i.val.testBit j.val then S.2 j else 0) := by
    split <;> simp
  unfold atIndex
  rw [Finset.sum_congr rfl (fun j _ ↦ h j), Finset.sum_add_distrib, Prod.fst_add]
  abel

theorem map_label {H : Type} [AddCommGroup H] (f : G →+ H) (R : Seed G m) (i : Fin (2^m)) :
    atIndex (f R.1, fun j ↦ f (R.2 j)) i = f (atIndex R i) := by
  simp [atIndex, map_sum, apply_ite f]

theorem separate (i j : Fin (2^m)) (h : i ≠ j) :
    ∃ t : Fin m, i.val.testBit t.val ≠ j.val.testBit t.val := by
  by_contra! he
  apply h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < m
  · exact he ⟨k,hk⟩
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hk)
  rw [Nat.testBit_lt_two_pow (i.isLt.trans_le hp), Nat.testBit_lt_two_pow (j.isLt.trans_le hp)]

theorem spike (t : Fin m) (x y : G) (i : Fin (2^m)) :
    atIndex (x, fun k ↦ if k = t then y - x else 0) i =
      if i.val.testBit t.val then y else x := by
  unfold atIndex
  rw [Finset.sum_eq_single t]
  · split_ifs <;> simp_all
  · intro k _ hk
    simp [hk]
  · simp

theorem onto (i j : Fin (2^m)) (h : i ≠ j) (x y : G) :
    ∃ R : Seed G m, atIndex R i = x ∧ atIndex R j = y := by
  obtain ⟨t,ht⟩ := separate i j h
  cases hi : i.val.testBit t.val
  · refine ⟨(x,fun k ↦ if k = t then y-x else 0), ?_⟩
    rw [spike, spike]
    cases hj : j.val.testBit t.val <;> simp_all
  · refine ⟨(y,fun k ↦ if k = t then x-y else 0), ?_⟩
    rw [spike, spike]
    cases hj : j.val.testBit t.val <;> simp_all

variable [Fintype G] [SampleableType G]

theorem single {B : Type} (i : Fin (2^m)) (K : G → ProbComp B) :
    evalDist (($ᵗ Seed G m) >>= fun R ↦ K (atIndex R i)) =
      evalDist (($ᵗ G) >>= K) := by
  have h := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (FiniteProduct.evalDist_independent_uniform_product (first := G) (second := Fin m → G))
    (fun R ↦ K (atIndex R i))
  simp only [bind_assoc, pure_bind] at h
  refine h.symm.trans ?_
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ (Fin m → G)) (by simp)]
  refine evalDist_bind_congr' _ fun S ↦ ?_
  let E := Equiv.addRight (∑ j, if i.val.testBit j.val then S j else 0)
  exact evalDist_bind_bijective_uniform_cross E E.bijective K

omit [Fintype G] in
theorem pair {B : Type} (i j : Fin (2^m)) (h : i ≠ j) (K : G → G → ProbComp B) :
    evalDist (($ᵗ Seed G m) >>= fun R ↦ K (atIndex R i) (atIndex R j)) =
      evalDist (do let x ← $ᵗ G; let y ← $ᵗ G; K x y) := by
  trans evalDist (do
    let x ← $ᵗ G
    let y ← $ᵗ G
    let R ← $ᵗ Seed G m
    K (atIndex R i + x) (atIndex R j + y))
  · conv_lhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero ($ᵗ G) (by simp)]
    refine evalDist_bind_congr' _ fun x ↦ ?_
    conv_lhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero ($ᵗ G) (by simp)]
    refine evalDist_bind_congr' _ fun y ↦ ?_
    obtain ⟨S,hi,hj⟩ := onto i j h x y
    let E := Equiv.addRight S
    conv_lhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
    refine evalDist_bind_congr' _ fun R ↦ ?_
    rw [show E R = R + S from rfl, linear, linear, hi, hj]
  trans evalDist (do
    let R ← $ᵗ Seed G m
    let x ← $ᵗ G
    let y ← $ᵗ G
    K (atIndex R i + x) (atIndex R j + y))
  · conv_rhs => rw [evalDist_bind_bind_swap]
    exact evalDist_bind_congr' _ fun _ ↦ evalDist_bind_bind_swap _ _ _
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Seed G m) (by simp)]
  refine evalDist_bind_congr' _ fun R ↦ ?_
  let E := Equiv.addLeft (atIndex R i)
  let F := Equiv.addLeft (atIndex R j)
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun x ↦ ?_
  exact evalDist_bind_bijective_uniform_cross F F.bijective (K (E x))

end FormalProof4FHE.LWE.GSWOneCircular.Span
