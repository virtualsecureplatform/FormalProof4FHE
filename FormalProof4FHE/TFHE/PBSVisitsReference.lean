module
public import FormalProof4FHE.TFHE.PBSVisitsHit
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

local notation "R" => Occupancy.realMass t d bits rows os o (g os o)
local notation "S" => Occupancy.refMass t d bits rows os o (g os o)
local notation "c" => Occupancy.scale os o p q r
local notation "A" => actual t d bits rows g os tail

def credit (i : D) := c * S i

/-- The chronological reference weights are added before any
likelihood ratio or positive part is taken. -/
def reference (h : List Op) (i : D) : ℝ :=
  match h with
  | [] => 0
  | a::l => reference l i + credit t d bits rows g (l++os) a p q r i

theorem actual_pos (i : D) : 0 ≤ A i :=
  (Occupancy.mean_zero rows n).ge.trans (Hybrid.mean_le rows fun _ =>
    Finset.expect_nonneg fun _ _ => flag_nonneg _)

theorem added_pos (i : D) : 0 ≤ added t d bits rows g os o i :=
  Occupancy.prob_nonneg _ _ _ _ _

theorem discount (i : D) : added t d bits rows g os o i ≤ R i := by
  unfold added Occupancy.realMass Occupancy.prob Occupancy.mass
  refine Hybrid.mean_le rows ?_
  intro x
  exact Finset.expect_le_expect fun _ _ => monoFlag fun h => ⟨h.1.1,h.2⟩

theorem credit_pos (i : D) : 0 ≤ credit t d bits rows g os o p q r i :=
  mul_nonneg (Occupancy.scale_nonneg _ _ _ _ _) (Occupancy.prob_nonneg _ _ _ _ _)

theorem reference_pos (i : D) : 0 ≤ reference t d bits rows g os p q r tail i := by
  induction tail with
  | nil => exact le_rfl
  | cons a l ih => exact add_nonneg ih (credit_pos _ _ _ _ _ _ _ _ _ _ _)

theorem free (hd : 42 ≤ d) (i : D)
    (h : credit t d bits rows g os o p q r i = 0) : added t d bits rows g os o i = 0 := by
  have he : S i = 0 := (mul_eq_zero.mp h).resolve_left (Occupancy.scale_pos _ _ _ _ _).ne'
  exact le_antisymm ((discount t d bits rows g os o i).trans_eq
    (Occupancy.continuous _ _ _ _ _ _ _ hd i he)) (added_pos _ _ _ _ _ _ _ _)

theorem support (hd : 42 ≤ d) (i : D) (h : reference t d bits rows g os p q r tail i = 0) :
    A i = 0 := by
  induction tail with
  | nil => exact actual_nil _ _ _ _ _ _ _
  | cons a l ih =>
    rw [reference] at h
    obtain ⟨hh,he⟩ := (add_eq_zero_iff_of_nonneg (reference_pos _ _ _ _ _ _ _ _ _ _ _)
      (credit_pos _ _ _ _ _ _ _ _ _ _ _)).mp h
    rw [actual_step,ih hh,free _ _ _ _ _ _ _ _ _ _ hd i he,zero_add]
end Circuit.Visits
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
