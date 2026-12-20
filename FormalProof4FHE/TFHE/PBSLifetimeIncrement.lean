module
public import FormalProof4FHE.TFHE.PBSLifetimeLog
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

def delta := (F) (o::os) - (F) os

theorem nonnegative (hd : 42 ≤ d) : 0 ≤ delta t d bits rows os o := by
  have h := (Occupancy.increment t d bits rows os o hd).1
  rw [←amount t d bits rows T I os o hd (Visits.valid _ _ _)] at h
  exact sub_nonneg.mpr ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (added_pos _ _ _ _ _ _ _ _) (flag_nonneg _))).trans h)

local notation "J" => delta t d bits rows

theorem unit (ha : a ≤ os.length) :
    (((os.length+1-a:ℕ):ℝ)) * rate a os = 1 := by
  unfold rate Backward.weight
  rw [show os.length+1-a = os.length-a+1 by omega,mul_one_div,div_self (by positivity)]

theorem envelope (hd : 42 ≤ d) (ha : a ≤ os.length) :
    (F) N ≤ (F) os + ((N).length-a:ℕ) * cost a J os tail := by
  induction tail with
  | nil => simp [cost]
  | cons b l ih =>
    rw [List.cons_append,List.length_cons,cost,mul_add,←mul_assoc _ (rate _ _),
      unit _ _ (by rw [List.length_append];omega),one_mul,←add_assoc]
    refine le_trans ?_ (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show (l++os).length-a ≤ (l++os).length+1-a by omega))
      (cost_nonneg os l a J (fun u v => nonnegative _ _ _ _ u v hd)))) le_rfl)
    unfold delta at ih ⊢
    linarith only [ih]

theorem through (hd : 42 ≤ d) (ha : a ≤ os.length)
    (hf : (F) os ≤ a * (1/2^40)) (hc : cost a J os tail ≤ 1/2^40)
    {l : List Op} (hl : l <:+ tail) : (F) (l++os) ≤ (l++os).length * (1/2^40) := by
  obtain ⟨u,rfl⟩ := hl
  have hh := (monotone os l a J (fun y z => nonnegative _ _ _ _ y z hd) u).trans hc
  refine (envelope t d bits rows os l a hd ha).trans
    ((add_le_add hf (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))).trans_eq ?_)
  rw [Nat.cast_sub (by rw [List.length_append];omega)]
  ring
end Circuit.Lifetime
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
