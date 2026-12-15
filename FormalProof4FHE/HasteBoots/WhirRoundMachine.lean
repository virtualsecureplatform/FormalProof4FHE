module
public import FormalProof4FHE.HasteBoots.WhirRoundCertificate

@[expose] public section
/-! Simultaneous agreement guarantees for authenticated auxiliary checks.
A reader takes the full input and the cache at first exposure. Selection
among the covered readers can use the final execution. -/
namespace FormalProof4FHE.HasteBoots.WhirRoundMachine
open InputIndexedOracle MeasureTheory
open WhirRoundBinding (Claim)
open WhirRoundExposure (Pick)
open WhirRoundCertificate (valid cost)
open WhirRoundGuarantee (Limits fits narrow narrow_fit)
open WhirMultiProof (Cache)
noncomputable section

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S) (q : ℕ)

structure Policy (S A : Type) where
  out : Fin 4 → Pick S A Input
  reader : (i : Fin 4) → Input → Cache → Claim i

variable (p : Policy S A)

def sound (limits : Limits) (w : World) :=
  ∀ i, valid step start q (p.out i) i (p.reader i) (limits i) w

def budget (n : ℕ) := (2^46 + 1 : ENNReal) * (cost (2^46) + 1 / 2^n)

theorem monotone (hq : q ≤ 2^46) (n : ℕ) :
    ((q+1 : ℕ) : ENNReal) * (cost q + 1 / 2^n) ≤ budget n := by
  have le : (q : ENNReal) ≤ 2^46 := by exact_mod_cast hq
  have h : cost q ≤ cost (2^46) := by
    exact mul_le_mul' (Nat.cast_le.mpr hq) (ENNReal.div_le_div_right
      (Nat.cast_le.mpr (max_le_max hq le_rfl)) _)
  rw [Nat.cast_add,Nat.cast_one]
  exact mul_le_mul' (add_le_add le le_rfl) (add_le_add h le_rfl)

theorem four (hq : q ≤ 2^46) (limits charges : Limits) (ok : fits limits charges) :
    law {w | ¬ sound step start q p limits w} ≤ ∑ i, budget (charges i) := by
  let fail (i : Fin 4) :=
    {w | ¬ valid step start q (p.out i) i (p.reader i) (limits i) w}
  refine (measure_mono (t := ⋃ i, fail i) ?_).trans
    ((measure_iUnion_fintype_le law fail).trans (Finset.sum_le_sum ?_))
  · exact fun _ h => Set.mem_iUnion.mpr (not_forall.mp h)
  intro i _
  exact (WhirRoundCertificate.bound step start q _ _ _ _ _ (ok i)).trans (monotone q hq _)

def larger : Limits := ![2107,676,174,158]

theorem fits_larger : fits larger (fun _ => 177) := by
  intro i
  fin_cases i <;> decide +kernel

set_option exponentiation.threshold 600 in
theorem numeric (a b n : ℕ)
    (h : let price := fun t : ℕ =>
            (2^46 + 1 : ℚ) * (2^46 * (2^46 / 2^512) + 1 / 2^t)
         price a + price a + price a + price b ≤ 1 / 2^n) :
    budget a + budget a + budget a + budget b ≤ 1 / 2^n := by
  have r := (Rat.cast_le (K := ℝ)).mpr h
  dsimp only at r
  push_cast at r
  unfold budget cost
  rw [max_eq_left (by decide : 5 * 2^16 ≤ 2^46)]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simpa (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_div,ENNReal.toReal_ofNat,ENNReal.toReal_one,
    ENNReal.toReal_natCast,Nat.cast_pow,Nat.cast_ofNat] using r

theorem narrow_bound (hq : q ≤ 2^46) :
    law {w | ¬ sound step start q p narrow w} ≤ 1 / 2^137 := by
  refine (four step start q p hq _ _ narrow_fit).trans ?_
  rw [Fin.sum_univ_four]
  exact numeric 186 184 137 (by decide +kernel)

theorem larger_bound (hq : q ≤ 2^46) :
    law {w | ¬ sound step start q p larger w} ≤ 1 / 2^128 := by
  refine (four step start q p hq _ _ fits_larger).trans ?_
  rw [Fin.sum_univ_four]
  exact numeric 177 177 128 (by decide +kernel)

theorem simultaneous (hq : q ≤ 2^46) (policies : Fin 512 → Policy S A) :
    law {w | ∃ k, ¬ sound step start q (policies k) narrow w} ≤ 1 / 2^128 := by
  let fail (k : Fin 512) := {w | ¬ sound step start q (policies k) narrow w}
  refine (measure_mono (t := ⋃ k, fail k) (fun _ h => Set.mem_iUnion.mpr h)).trans
    ((measure_iUnion_fintype_le law fail).trans ?_)
  refine (Finset.sum_le_sum (g := fun _ => (1 : ENNReal) / 2^137)
    (fun k _ => narrow_bound step start q (policies k) hq)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

open WhirJointQueries (Seed Nonce queryInput positions)
open WhirRoundFold (bits queries)
open WhirRoundCertificate (certified eligible)
open WhirStoppedCache (frozenCache)
open WhirMerkleCache (cache)

/-- Choose a different reader for every input, even after seeing all
answers. No nonce success hypothesis or independent hash tape is used. -/
theorem selected (hq : q ≤ 2^46) (policies : Fin 512 → Policy S A)
    (choose : World → Fin 4 → Input → Fin 512) :
    ∃ exc : Set World, law exc ≤ 1 / 2^128 ∧
      ∀ w ∉ exc, ∀ (i : Fin 4) (s : Seed) (n : Nonce),
        let x := queryInput s n (queries i)
        let policy := policies (choose w i x)
        let old := frozenCache step start q x w
        eligible step start q (policy.out i) x w →
          certified i (narrow i) (policy.reader i x old) old (cache step start q w)
            (positions s n (bits i) (queries i) w).mergeSort.dedup := by
  refine ⟨_,simultaneous step start q hq policies,?_⟩
  intro w outside i s n x policy old hx
  have ok : sound step start q policy narrow w :=
    Classical.byContradiction fun no => outside ⟨choose w i x,no⟩
  rw [← WhirRoundExposure.positions]
  exact ok i x hx

/-- A designated verifier request is covered even when the machine
never read it. It can be computed from the final log and cache. -/
theorem returned (hq : q ≤ 2^46)
    (request : Fin 4 → Pick S A (Seed × Nonce))
    (readers : Fin 512 → (i : Fin 4) → Input → Cache → Claim i) :
    ∃ exc : Set World, law exc ≤ 1 / 2^128 ∧
      ∀ w ∉ exc, ∀ (i : Fin 4) (k : Fin 512),
        let a := WhirRoundExposure.pick step start q (request i) w
        let x := queryInput a.1 a.2 (queries i)
        let old := frozenCache step start q x w
        certified i (narrow i) (readers k i x old) old (cache step start q w)
          (positions a.1 a.2 (bits i) (queries i) w).mergeSort.dedup := by
  let out : Fin 4 → Pick S A Input := fun i h c =>
    let a := request i h c
    queryInput a.1 a.2 (queries i)
  let ps : Fin 512 → Policy S A := fun k => ⟨out,readers k⟩
  refine ⟨_,simultaneous step start q hq ps,?_⟩
  intro w outside i k a x old
  have ok : sound step start q (ps k) narrow w :=
    Classical.byContradiction fun no => outside ⟨k,no⟩
  rw [← WhirRoundExposure.positions]
  exact ok i x (.inr rfl)

end
end FormalProof4FHE.HasteBoots.WhirRoundMachine
