module
public import FormalProof4FHE.TFHE.PBSVisitsBit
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

theorem zero_score : score t d bits rows T os p q r [] = 0 := by
  simp [score,Occupancy.collisions,actual_nil,reference]

/-- Removing repeated labels and pooling the remaining uses can
only decrease the raw chronological quadratic cost. -/
theorem improved (hd : 42 ≤ d) :
    V / 4 ≤ Sieve.later os.length (Sieve.collision bits t d rows p q r) N := by
  induction tail with
  | nil => rw [List.nil_append,Sieve.cut _ le_rfl,zero_score,zero_div]
  | cons a l ih =>
    rw [List.cons_append,Sieve.later,ite_eq_right (by rw [List.length_append];omega)]
    have hv := subsum t d bits rows T os a p q r l hd
    rw [rotation_score] at hv
    refine (div_le_div_of_nonneg_right hv (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    rw [add_div,div_div,mul_comm _ (4:ℝ)]
    exact add_le_add ih le_rfl

theorem reach (H : Hybrid.Budget d p q) (hr : r ≤ p) :
    (F) N ≤ (F) os + allExcess t d bits rows T os p q r tail + L * (1/2^r) :=
  (interval t d bits rows T I os p q r tail H hr (valid _ _ _)).2.trans
    (add_le_add (add_le_add le_rfl (discard _ _ _ _ _ _ _ _ _ _ _)) le_rfl)

theorem check (H : Hybrid.Budget d p q) (hr : r ≤ p) :
    (F) N ≤ (F) os + V / 4 + L * (1/2^r) :=
  (reach t d bits rows os p q r tail H hr).trans
    (add_le_add (add_le_add le_rfl (quadratic _ _ _ _ _ _ _ _ _ _ H.low)) le_rfl)
end Circuit.Visits
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
