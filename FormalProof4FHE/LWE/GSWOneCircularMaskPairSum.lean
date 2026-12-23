import FormalProof4FHE.LWE.GSWOneCircularMaskPairMoment

/-! # Summing local changes while retaining the actual exterior and all other products -/

open Matrix OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Block.PairRank
open Restriction Prediction GSWSampling GSWSelfKey Tangent.Clique

variable {q d n : ℕ} [NeZero q] (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
  (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Mat" => Masks q n M
local notation "V" => (Fin M → ZMod q)
local notation "Edge" => Triangle.Index d

def phase (S : Finset Edge) (s : Bits n) :=
  exterior e g p s + ∑ u ∈ S, if gate e u s then step e g p u else 0

theorem complete (s : Bits n) : phase e g p Finset.univ s = Direct.signal g p s ∅ := by
  let a := ((join e Bool).symm s).1
  let f : Orbit.Pivots q d →+ V :=
    ⟨⟨Orbit.spread e g p, Orbit.spread_zero e g p⟩, Orbit.spread_add e g p⟩
  have he : (Triangle.signal 0 a : Orbit.Pivots q d) =
      ∑ u : Edge, if gate e u s then Triangle.signal 0 (Orbit.two u) else 0 := by
    funext v
    rw [Finset.sum_apply, Finset.sum_eq_single v]
    · rw [ite_apply, Orbit.unit_signal, ite_eq_left rfl]
      obtain ⟨i,j,h,rfl⟩ := Triangle.covers v
      rw [Triangle.signal_rank, gate, Half.pair_rank]
      change _ = if a i && a j then _ else _
      cases hi : a i <;> cases hj : a j <;> simp [binaryEmbed, hi, hj]
    · intro u _ hu
      rw [ite_apply, Orbit.unit_signal, ite_eq_right (Ne.symm hu)]
      simp
    · simp
  have hi : inside e g p s = ∑ u : Edge, if gate e u s then step e g p u else 0 := by
    change internal e g p a = _
    rw [← Orbit.phase, he]
    change f _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split
    · exact Orbit.phase _ _ _ _
    exact map_zero f
  rw [phase, ← hi, exterior, sub_add_cancel]

noncomputable def stage (S : Finset Edge) :=
  𝔼 A : Mat, 𝔼 s, smooth g p χ D A (vecMul (binaryEmbed s) A + phase e g p S s)

noncomputable def loss (u : Edge) :=
  Real.sqrt ((localRank e g p χ D u : ℝ) * size e g p χ D u / 2^n)

theorem add_one (S : Finset Edge) (u : Edge) (hu : u ∉ S) :
    |stage e g p χ D (insert u S) - stage e g p χ D S| ≤ loss e g p χ D u := by
  have he : stage e g p χ D (insert u S) - stage e g p χ D S =
      𝔼 A, eval e g p χ D u (phase e g p S) A (point e g p χ D u A) := by
    rw [stage, stage, ← Finset.expect_sub_distrib]
    refine Finset.expect_congr rfl fun A _ ↦ ?_
    change _ = 𝔼 s, read e g p χ D u (phase e g p S) (point e g p χ D u A) s A
    rw [← Finset.expect_sub_distrib]
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    have hp : phase e g p (insert u S) s = phase e g p S s +
        (if gate e u s then step e g p u else 0) := by
      rw [phase, phase, Finset.sum_insert hu]
      abel
    rw [hp]
    unfold read
    split
    · rw [← add_assoc]
      rfl
    simp
  rw [he, loss]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact weighted e g p χ D u (phase e g p S)

theorem sum_bound (S : Finset Edge) :
    |stage e g p χ D S - stage e g p χ D ∅| ≤ ∑ u ∈ S, loss e g p χ D u := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert u S hu ih =>
    rw [Finset.sum_insert hu]
    exact (abs_sub_le _ (stage e g p χ D S) _).trans (add_le_add (add_one e g p χ D S u hu) ih)

theorem bound :
    |Direct.curve g p χ D ∅ - 2 * gap e g p χ D| ≤ ∑ u, loss e g p χ D u := by
  have he := sum_bound e g p χ D Finset.univ
  have hz (s : Bits n) : phase e g p ∅ s = exterior e g p s := by simp [phase]
  simp only [stage, complete, hz] at he
  rw [Mask.signed, gap_eq]
  simp only [offsetMean, contrast, Finset.expect_sub_distrib, sub_sub_sub_cancel_right]
  exact he

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Block.PairRank
