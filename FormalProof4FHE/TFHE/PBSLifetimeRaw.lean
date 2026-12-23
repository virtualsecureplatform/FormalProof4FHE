module
public import FormalProof4FHE.TFHE.PBSLifetimeTime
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

def arrival (i : D) := Visits.average rows (fun y U => time t bits g os y U tail a i)

theorem arrival_le (i : D) : arrival t bits rows g os tail a i ≤
    rate a os * Visits.raw t bits rows g os tail i := by
  unfold Visits.raw
  rw [mul_comm,Visits.avg_mul]
  unfold arrival Visits.average
  exact Hybrid.mean_le rows fun y => Finset.expect_le_expect fun U _ =>
    (capped t bits g os y U tail a i).trans_eq (mul_comm _ _)

def chance (i : D) := Visits.average rows (fun y U => visit t bits g y U i os o)

theorem chance_le (i : D) : Visits.added t d bits rows g os o i ≤
    chance t bits rows g os o i := by
  unfold Visits.added Occupancy.prob Occupancy.mass chance Visits.average visit
  refine Hybrid.mean_le rows fun y => Finset.expect_le_expect fun U _ => monoFlag ?_
  intro h
  have he : Visits.mark t bits g os o y U = i := h.2
  exact ⟨fun hx => h.1.2 (he.symm ▸ hx),he⟩

theorem arrival_step (i : D) : arrival t bits rows g os (o::tail) a i =
    arrival t bits rows g os tail a i + rate a N * chance t bits rows g N o i := by
  simp only [arrival,chance,Visits.average,time,cost,Finset.expect_add_distrib,
    Finset.mul_expect,Hybrid.mean_add,← Hybrid.mean_mul]

theorem arrive (i : D) : first t d bits rows g os tail a i ≤
    arrival t bits rows g os tail a i := by
  induction tail with
  | nil =>
    unfold arrival Visits.average
    simp only [time,cost,Fintype.expect_const,Occupancy.mean_zero]
    exact le_rfl
  | cons b l ih =>
    rw [arrival_step]
    exact add_le_add ih (mul_le_mul_of_nonneg_left (chance_le t d bits rows g (l++os) b i)
      (rate_pos _ _).le)

variable [Fintype D]
local notation "B" => comparison t d bits rows g os p q r tail a

def overlap := Occupancy.collisions (arrival t bits rows g os tail a) B

theorem raw_upper : energy t d bits rows g os p q r tail a ≤
    overlap t d bits rows g os p q r tail a := by
  exact Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (first_nonneg _ _ _ _ _ _ _ _ _) (arrive _ _ _ _ _ _ _ _ _) 2)
    (comparison_nonneg _ _ _ _ _ _ _ _ _ _ _ _)
end Circuit.Lifetime
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
