module
public import FormalProof4FHE.TFHE.PBSLifetimeMass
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

local notation "A" => first t d bits rows g os tail a
local notation "B" => comparison t d bits rows g os p q r tail a
local notation "V" => energy t d bits rows g os p q r tail a
local notation "J" => delta t d bits rows
local notation "Z" => cost a (fun _ _ => 1) os tail
variable [Fintype D]

theorem actual_bound (hd : 42 ≤ d) (hg : Visits.accurate t d bits g bad) :
    cost a J os tail ≤ subtotal A bad + Z * Hybrid.initial := by
  induction tail with
  | nil => simp [first,subtotal,cost]
  | cons b l ih =>
    have h : subtotal (first t d bits rows g os (b::l) a) bad =
        subtotal (first t d bits rows g os l a) bad +
        rate a (l++os) * Occupancy.target t d bits rows (l++os) b := by
      rw [←Visits.amount t d bits rows g bad (l++os) b hd hg]
      simp only [first,subtotal,cost,Finset.mul_sum,add_mul,Finset.sum_add_distrib,mul_assoc]
    rw [cost,cost,h,mul_one]
    have he : delta t d bits rows (l++os) b ≤
        Occupancy.target t d bits rows (l++os) b + Hybrid.initial := by
      unfold delta
      linarith only [(Occupancy.increment t d bits rows (l++os) b hd).2]
    refine (add_le_add ih (mul_le_mul_of_nonneg_left he (rate_pos _ _).le)).trans_eq ?_
    ring

theorem reference_bound (H : Hybrid.Budget d p q) (hr : r ≤ p)
    (hg : Visits.accurate t d bits g bad) :
    subtotal B bad + Z * Hybrid.initial ≤ Z * (1/2^r) := by
  induction tail with
  | nil => simp [comparison,subtotal,cost]
  | cons b l ih =>
    have h : subtotal (comparison t d bits rows g os p q r (b::l) a) bad =
        subtotal (comparison t d bits rows g os p q r l a) bad +
        rate a (l++os) * (Occupancy.scale (l++os) b p q r *
          Occupancy.benchmark t d bits rows (l++os) b) := by
      rw [←Visits.priced_amount t d bits rows g bad (l++os) b p q r hg]
      simp only [comparison,subtotal,cost,Finset.mul_sum,add_mul,Finset.sum_add_distrib,mul_assoc]
    rw [cost,h,mul_one]
    have he := mul_le_mul_of_nonneg_left
      (Occupancy.scaled t d bits rows (l++os) b p q r H hr) (rate_pos (l++os) a).le
    linarith only [ih,he]

theorem compare (H : Hybrid.Budget d p q) (hr : r ≤ p)
    (hg : Visits.accurate t d bits g bad)
    {v z u : ℝ} (hv : V ≤ v) (hz : Z ≤ z) (hu : 0 ≤ u)
    (h : v * (z * (1/2^r)) ≤ u^2) :
    cost a J os tail ≤ u + z * Hybrid.initial := by
  have hv' : 0 ≤ V := Finset.sum_nonneg (fun _ _ => div_nonneg (sq_nonneg _)
    (comparison_nonneg _ _ _ _ _ _ _ _ _ _ _ _))
  have hz' : 0 ≤ Z := cost_nonneg _ _ _ _ (fun _ _ => zero_le_one)
  have hb : subtotal B bad ≤ Z * (1/2^r) :=
    (le_add_of_nonneg_right (mul_nonneg hz' Visits.cap.1)).trans
      (reference_bound t d bits rows g bad os p q r tail a H hr hg)
  have hs := (cauchy t d bits rows g bad os p q r tail a H.low).trans
    ((mul_le_mul_of_nonneg_left hb hv').trans ((mul_le_mul hv
      (mul_le_mul_of_nonneg_right hz (by positivity)) (by positivity) (hv'.trans hv)).trans h))
  exact (actual_bound t d bits rows g bad os tail a H.low hg).trans
    (add_le_add (le_of_sq_le_sq hs hu) (mul_le_mul_of_nonneg_right hz Visits.cap.1))
end Circuit.Lifetime
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
