module
public import FormalProof4FHE.TFHE.PBSVisitsCompare
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Visits
open Double Triple.Dormant Hybrid
open Merge (Frame)
variable {n : ℕ} (t : Twiddles) (d : ℕ) (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable {D : Type} (g : View n D) (bad : D → Prop)
variable (os : List Op) (o : Op) (x : Hybrid.Base n) (W : SwitchMasks)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
variable (p q r : ℕ) (tail : List Op)
local notation "N" => (tail++os)


local notation "T" => rotation bits
local notation "I" => wrong t d
local notation "V" => score t d bits rows T os p q r tail
local notation "L" => (tail.length:ℝ)

theorem square_allowance {l v z i u : ℝ} (hl : 0 ≤ l) (hi : 0 ≤ i)
    (hu : 0 ≤ u) (hz : i ≤ z) (hv : v*l ≤ 4*z*(l+u)^2) :
    0 ≤ (l+u)*(2*z) - l*i ∧
    v*(l*z-l*i) ≤ ((l+u)*(2*z)-l*i)^2 := by
  have hz' := hi.trans hz
  constructor
  · exact sub_nonneg.mpr (mul_le_mul (le_add_of_nonneg_right hu) (by linarith) hi (by positivity))
  rw [←mul_sub,←mul_assoc]
  refine (mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hz)).trans ?_
  have h : ((l+u)*(2*z)-l*i)^2 =
      4*z*(l+u)^2*(z-i) + (l*i)^2 + 4*z*i*u*(l+u) := by ring
  rw [h]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

set_option exponentiation.threshold 1024 in
theorem cap : 0 ≤ Hybrid.initial ∧ Hybrid.initial ≤ 1/2^41 := by norm_num [Hybrid.initial]

local notation "C" => score t d bits rows T os p q 41 tail
/-- A cutoff with spare budget of u units. A later gate can use
that credit quadratically when the suffix is short. -/
theorem allowance (H : Hybrid.Budget d p q) (hr : 41 ≤ p) {u : ℝ} (hu : 0 ≤ u)
    (hc : C * L ≤ (L+u)^2 * (1/2^39)) :
    (F) N ≤ (F) os + (L+u) * (1/2^40) := by
  have hv : C * L ≤ 4 * (1/2^41) * (L+u)^2 := by
    refine hc.trans_eq ?_
    ring
  obtain ⟨ha,hb⟩ := square_allowance (Nat.cast_nonneg _) cap.1 hu cap.2 hv
  refine (optimized t d bits rows T I os p q 41 tail H hr (valid _ _ _) ha hb).trans_eq ?_
  ring

theorem continue_from (H : Hybrid.Budget d p q) (hr : 41 ≤ p) {a : ℕ}
    (ha : a ≤ os.length) (hf : (F) os ≤ a * (1/2^40))
    (hc : C * L ≤ (L + (os.length-a:ℕ))^2 * (1/2^39)) :
    (F) N ≤ (N).length * (1/2^40) := by
  refine (allowance t d bits rows os p q tail H hr (Nat.cast_nonneg _) hc).trans
    ((add_le_add hf le_rfl).trans_eq ?_)
  rw [List.length_append,Nat.cast_add,Nat.cast_sub ha]
  ring
end Circuit.Visits
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
