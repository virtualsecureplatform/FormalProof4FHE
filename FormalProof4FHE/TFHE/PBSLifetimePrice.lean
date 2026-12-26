module
public import FormalProof4FHE.TFHE.PBSVisitsStock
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


local notation "T" => rotation bits
local notation "I" => wrong t d
variable (a : ℕ)
local notation "w" => Backward.weight
local notation "ℍ" => Backward.harmonic

/-- Weight number j (starting at one) by 1/(j-a), where a is
the number of units already paid for an earlier block. -/
def rate (l : List Op) := w (l.length - a)

def cost (z : List Op → Op → ℝ) (os : List Op) : List Op → ℝ
  | [] => 0
  | b::l => cost z os l + rate a (l++os) * z (l++os) b

theorem rate_pos : 0 < rate a os := Backward.positive _

theorem cost_nonneg (z : List Op → Op → ℝ) (hz : ∀ l b, 0 ≤ z l b) :
    0 ≤ cost a z os tail := by
  induction tail with
  | nil => exact le_rfl
  | cons b l ih => exact add_nonneg ih (mul_nonneg (rate_pos _ _).le (hz _ _))

theorem cost_mono {v z : List Op → Op → ℝ} (hz : ∀ l b, v l b ≤ z l b) :
    cost a v os tail ≤ cost a z os tail := by
  induction tail with
  | nil => exact le_rfl
  | cons b l ih => exact add_le_add ih (mul_le_mul_of_nonneg_left (hz _ _) (rate_pos _ _).le)

theorem paid_through (ha : a ≤ os.length) :
    cost a (fun _ _ => 1) os tail + ℍ (os.length - a) = ℍ ((N).length - a) := by
  induction tail with
  | nil => simp [cost]
  | cons b l ih =>
    have he : (b::l++os).length - a = (l++os).length - a + 1 := by
      simp only [List.cons_append,List.length_cons,List.length_append]
      omega
    rw [cost,mul_one,add_right_comm,ih,he,Backward.harmonic,Backward.harmonic,Finset.sum_range_succ]
    rfl

theorem monotone (z : List Op → Op → ℝ) (hz : ∀ l b, 0 ≤ z l b)
    (extra : List Op) : cost a z os tail ≤ cost a z os (extra++tail) := by
  induction extra with
  | nil => exact le_rfl
  | cons b l ih => exact ih.trans (le_add_of_nonneg_right (mul_nonneg (rate_pos _ _).le (hz _ _)))
end Circuit.Lifetime
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
