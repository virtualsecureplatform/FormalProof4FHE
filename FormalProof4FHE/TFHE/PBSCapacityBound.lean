module
public import FormalProof4FHE.TFHE.PBSCapacityPass
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Capacity
open Double Triple.Dormant Fiber

variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (v : Batch (n+1))

theorem suffix_units (ys xs : List Op) :
    count Free (answers bits t v xs) ≤ count Free (answers bits t v (ys ++ xs)) := by
  induction ys with
  | nil => exact le_rfl
  | cons o ys ih =>
    rw [List.cons_append,answers,answers,prior,count]
    exact ih.trans (Nat.le_add_left _ _)

theorem weighted_pass (ys xs : List Op) (h : linked (ys ++ xs))
    (hx : History.independent (answers bits t v xs)) :
    14 * passed bits t v (ys ++ xs) + 2 * xs.length ≤ 88256 := by
  have hu := suffix_units bits t v ys xs
  rw [units _ hx,answers,prior_length] at hu
  exact (Nat.add_le_add (Nat.mul_le_mul_left 14 (passed_le bits t v _ h))
    (Nat.mul_le_mul_left 2 hu)).trans (weighted _)

theorem too_many (ys xs : List Op) (h : linked (ys ++ xs)) (hn : xs.length = 847)
    (hp : 6183 < passed bits t v (ys ++ xs)) : broke bits t xs v := by
  intro hi
  have hh := weighted_pass bits t v ys xs h hi
  omega

theorem suffix_linked (ys xs : List Op) (h : linked (ys ++ xs)) : linked xs := by
  induction ys with
  | nil => exact h
  | cons o ys ih => exact ih h.2

variable (rows : RowLaws stock)

set_option maxRecDepth 4096 in
theorem likely (os : List Op) (h : linked os) (hn : 847 ≤ os.length) :
    (stockLaw rows (n+1)).real {v | 6183 < passed bits t v os} ≤ 847/2^50 := by
  let xs := os.drop (os.length-847)
  let ys := os.take (os.length-847)
  have he : ys ++ xs = os := List.take_append_drop _ _
  have hx : xs.length = 847 := by unfold xs;rw [List.length_drop];omega
  have hh : linked (ys ++ xs) := by rw [he];exact h
  have hl := Fiber.rank_bound bits rows t xs (suffix_linked ys xs hh) (by omega)
  rw [hx,Nat.cast_ofNat] at hl
  rw [← he]
  exact (measureReal_mono fun v hv => too_many bits t v ys xs hh hx hv).trans
    (hl.trans (le_of_eq (by ring)))

theorem certain (os : List Op) (hn : 6304 < os.length) :
    (stockLaw rows (n+1)).real (Set.ofPred (Signed.interrupted bits t os)) = 1 := by
  have h : Set.ofPred (Signed.interrupted bits t os) = Set.univ :=
    Set.eq_univ_of_forall fun _ hv => (not_lt_of_ge (limit _ _ _ _ _ hv)) hn
  simp [h]

end Circuit.Capacity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
