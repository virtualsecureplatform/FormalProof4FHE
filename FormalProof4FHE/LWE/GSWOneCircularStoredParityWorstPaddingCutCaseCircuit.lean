import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSaturation

/-! # A polynomial circuit for arbitrary case refutations -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n : ℕ} {F : System k → Bool} (C : CutCases k F n)

theorem pass_gates (u : Fin n → System k → Bool) :
    Builds (Set.range u) (Set.range (casePass k C u)) (n*(n*n*(1+1))) := by
  have h (i : Fin n) :
      Builds (Set.range u) {casePass k C u i} (n*n*(1+1)) := by
    let P := fun (z : Fin n × Fin n) X ↦
      caseSplit k C i z.1 z.2 ∧ u z.1 X = true ∧ u z.2 X = true
    have hp (z : Fin n × Fin n) :
        Builds (Set.range u) {fun X ↦ decide (P z X)} 1 := by
      by_cases hs : caseSplit k C i z.1 z.2
      · simpa [P,hs] using (Builds.gate (Set.mem_range_self (f := u) z.1)
          (Set.mem_range_self (f := u) z.2) (· && ·))
      simpa [P,hs] using (Builds.constant (Set.range u) false).budget (Nat.zero_le 1)
    simpa only [Fintype.card_prod,Fintype.card_fin] using! table_or P hp
  simpa only [Fintype.card_fin] using bank _ h

theorem round_gates (d : ℕ) :
    Builds (systemWires k) (Set.range (caseRound k C d)) (n + d*(n*(n*n*(1+1)))) := by
  induction d with
  | zero => simpa only [Fintype.card_fin,mul_one,zero_mul,add_zero,caseRound] using bank _ C.publicStart
  | succ d ih =>
    rw [Nat.succ_mul,← add_assoc,caseRound]
    exact ih.series (pass_gates k C _)

noncomputable def caseCover (X : System k) := !(caseRound k C n C.root X)

theorem case_cover : coversCuts k F (caseCover k C) := by
  intro X t ht
  have hn := fun h ↦ exclusion_sound k C X t ht (i := C.root) h (C.total X t ht)
  have he := (saturated_cases k C X C.root).not.mpr hn
  simp [caseCover,Bool.eq_false_iff.mpr he]

noncomputable def closureCost (L : Polynomial ℕ) := L + L*(L*(L*L*(1+1))) + 1

theorem case_gates (L : Polynomial ℕ) (h : n = L.eval k) :
    Builds (systemWires k) {caseCover k C} ((closureCost L).eval k) := by
  simp only [closureCost,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,← h]
  exact (round_gates k C n).series (.gate (Set.mem_range_self C.root)
    (Set.mem_range_self C.root) (fun a _ ↦ !a))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
