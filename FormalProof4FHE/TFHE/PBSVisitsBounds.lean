module
public import FormalProof4FHE.TFHE.PBSVisitsTotal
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
local notation "B" => reference t d bits rows g os p q r tail
variable [Fintype D]

local notation "Y" => paid t d bits rows g bad os tail
local notation "Z" => priced t d bits rows g bad os p q r tail
local notation "L" => (tail.length : ℝ)

theorem bounds (hd : 42 ≤ d) (hg : accurate t d bits g bad) :
    (F) os + Y ≤ (F) N ∧ (F) N ≤ (F) os + Y + L * Hybrid.initial := by
  induction tail with
  | nil => simp [paid_zero]
  | cons a l ih =>
    simp only [List.cons_append,List.length_cons,Nat.cast_succ,paid_step _ _ _ _ _ _ _ _ _ hd hg]
    obtain ⟨ha,hb⟩ := Occupancy.increment t d bits rows (l++os) a hd
    constructor
    · rw [←add_assoc]
      exact (add_le_add ih.1 le_rfl).trans ha
    linarith only [ih.2,hb]

theorem prices (H : Hybrid.Budget d p q) (hr : r ≤ p) (hg : accurate t d bits g bad) :
    Z + L * Hybrid.initial ≤ L * (1/2^r) := by
  induction tail with
  | nil => simp [priced_zero]
  | cons a l ih =>
    rw [priced_step _ _ _ _ _ _ _ _ _ _ _ _ hg,List.length_cons,Nat.cast_succ]
    linarith only [ih,Occupancy.scaled t d bits rows (l++os) a p q r H hr]

theorem positive_reference : 0 ≤ Z :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (reference_pos _ _ _ _ _ _ _ _ _ _ _) (flag_nonneg _)

theorem exact_interval (H : Hybrid.Budget d p q) (hr : r ≤ p) (hg : accurate t d bits g bad) :
    (F) os + (Y-Z) ≤ (F) N ∧
    (F) N ≤ (F) os + (Y-Z) + L * (1/2^r) := by
  obtain ⟨ha,hb⟩ := bounds t d bits rows g bad os tail H.low hg
  exact ⟨(add_le_add le_rfl (sub_le_self _
      (positive_reference _ _ _ _ _ _ _ _ _ _ _))).trans ha,
    by linarith only [hb,prices t d bits rows g bad os p q r tail H hr hg]⟩
end Circuit.Visits
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
