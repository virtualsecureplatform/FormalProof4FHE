module
public import FormalProof4FHE.TFHE.PBSLifetimeSum
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Lifetime
open Double Triple.Dormant Hybrid Visits
open Merge (Frame)
variable {n : ℕ} (t : Twiddles) (d : ℕ) (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable {D : Type} (g : View n D) (bad : D → Prop)
variable (os : List Op) (o : Op) (x : Hybrid.Base n) (W : SwitchMasks)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
variable (p q r : ℕ) (tail : List Op)
local notation "N" => (tail++os)


local notation "T" => Visits.rotation bits
local notation "I" => Visits.wrong t d
variable (a : ℕ)
local notation "w" => Backward.weight
local notation "ℍ" => Backward.harmonic

theorem harmonic_limit {m : ℕ} (hm : m ≤ 2^40) : ℍ m ≤ 29 := by
  cases m with
  | zero => simp [Backward.harmonic]
  | succ m =>
    have ht (k : ℕ) : ℍ (k+1) ≤ 1 + Real.log (k+1:ℕ) := by
      induction k with
      | zero => norm_num [Backward.harmonic,Backward.weight]
      | succ k ih =>
        rw [Backward.harmonic,Finset.sum_range_succ]
        refine (add_le_add ih (log_step (Nat.succ_pos _))).trans_eq ?_
        ring
    have h := Real.log_le_log (show (0:ℝ) < (m+1:ℕ) by positivity)
      (show ((m+1:ℕ):ℝ) ≤ 2^40 by exact_mod_cast hm)
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    exact (ht m).trans (by linarith only [h,Real.log_two_lt_d9])

local notation "V" => energy t d bits rows T os p q 41 tail a
local notation "Z" => cost a (fun _ _ => 1) os tail

set_option exponentiation.threshold 1024 in
theorem tiny : (99/100) * (1/2^40) + 29*Hybrid.initial ≤ 1/2^40 := by
  norm_num [Hybrid.initial]

theorem test (H : Hybrid.Budget d p q) (hr : 41 ≤ p)
    (hs : (V ≤ 1/(15*2^40) ∧ Z ≤ 29) ∨ (V ≤ 1/(10*2^40) ∧ Z ≤ 39/2)) :
    cost a (delta t d bits rows) os tail ≤ 1/2^40 := by
  rcases hs with ⟨hv,hz⟩|⟨hv,hz⟩
  · exact (compare t d bits rows T I os p q 41 tail a H hr (Visits.valid _ _ _) hv hz
      (by positivity : (0:ℝ) ≤ (99/100) * (1/2^40)) (by norm_num)).trans tiny
  exact (compare t d bits rows T I os p q 41 tail a H hr (Visits.valid _ _ _) hv hz
    (by positivity : (0:ℝ) ≤ (99/100) * (1/2^40)) (by norm_num)).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) Visits.cap.1)).trans tiny)

theorem small_sum (ha : 4096 ≤ os.length-a) (hm : (N).length ≤ 2^40) : Z ≤ 39/2 :=
  (dyadic os tail a (j:=12) ha hm).trans (by norm_num;linarith only [Real.log_two_lt_d9])

theorem big_sum (ha : a ≤ os.length) (hm : (N).length ≤ 2^40) : Z ≤ 29 := by
  have hp : 0 ≤ ℍ (os.length-a) := Finset.sum_nonneg fun i _ => (Backward.positive i).le
  exact (le_add_of_nonneg_right hp).trans ((paid_through os tail a ha).le.trans
    (harmonic_limit ((Nat.sub_le _ _).trans hm)))
end Circuit.Lifetime
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
