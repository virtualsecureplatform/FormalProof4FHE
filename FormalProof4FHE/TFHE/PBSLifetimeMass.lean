module
public import FormalProof4FHE.TFHE.PBSLifetimeIncrement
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

def first (i : D) := cost a (fun l b => Visits.added t d bits rows g l b i) os tail
def comparison (i : D) := cost a (fun l b => Visits.credit t d bits rows g l b p q r i) os tail
local notation "A" => first t d bits rows g os tail a
local notation "B" => comparison t d bits rows g os p q r tail a

theorem first_nonneg (i : D) : 0 ≤ A i :=
  cost_nonneg _ _ _ _ (fun _ _ => Visits.added_pos _ _ _ _ _ _ _ _)

theorem comparison_nonneg (i : D) : 0 ≤ B i :=
  cost_nonneg _ _ _ _ (fun _ _ => Visits.credit_pos _ _ _ _ _ _ _ _ _ _ _)

theorem continuous (hd : 42 ≤ d) (i : D) (h : B i = 0) : A i = 0 := by
  induction tail with
  | nil => rfl
  | cons b l ih =>
    change comparison t d bits rows g os p q r l a i + rate a (l++os) *
      Visits.credit t d bits rows g (l++os) b p q r i = 0 at h
    obtain ⟨hv,he⟩ := (add_eq_zero_iff_of_nonneg (comparison_nonneg _ _ _ _ _ _ _ _ _ _ _ _)
      (mul_nonneg (rate_pos _ _).le (Visits.credit_pos _ _ _ _ _ _ _ _ _ _ _))).mp h
    change first t d bits rows g os l a i + rate a (l++os) *
      Visits.added t d bits rows g (l++os) b i = 0
    rw [ih hv,Visits.free _ _ _ _ _ _ _ _ _ _ hd i
      ((mul_eq_zero.mp he).resolve_left (rate_pos _ _).ne'),mul_zero,zero_add]

variable [Fintype D]

def energy := Occupancy.collisions A B

theorem cauchy (hd : 42 ≤ d) :
    subtotal A bad ^ 2 ≤ energy t d bits rows g os p q r tail a * subtotal B bad := by
  unfold subtotal energy Occupancy.collisions
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => div_nonneg (sq_nonneg _) (comparison_nonneg _ _ _ _ _ _ _ _ _ _ _ _))
    (fun i _ => mul_nonneg (comparison_nonneg _ _ _ _ _ _ _ _ _ _ _ _) (flag_nonneg _)) ?_
  intro i _
  by_cases h : bad i
  · rw [flag_true h,mul_one,mul_one]
    by_cases hb : B i = 0
    · rw [continuous _ _ _ _ _ _ _ _ _ _ _ hd i hb,hb]
      simp
    rw [div_mul_cancel₀ _ hb]
  rw [flag_false h,mul_zero,mul_zero,mul_zero]
  norm_num
end Circuit.Lifetime
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
