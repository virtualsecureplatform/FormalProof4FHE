module
public import FormalProof4FHE.TFHE.PBSLifetimePrice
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

theorem log_step {i : ℕ} (hi : 0 < i) :
    w i ≤ Real.log (i+1:ℕ) - Real.log i := by
  have h : 0 < (i:ℝ) := by exact_mod_cast hi
  have he := Real.log_le_sub_one_of_pos (show 0 < (i:ℝ)/(i+1) by positivity)
  rw [Real.log_div h.ne' (by positivity)] at he
  rw [Backward.weight,Nat.cast_succ]
  have hh : (i:ℝ)/(i+1) - 1 = -(1/(i+1:ℝ)) := by field_simp;ring
  linarith only [he,hh]

theorem log_bound (ha : a < os.length) :
    cost a (fun _ _ => 1) os tail ≤
      Real.log ((N).length - a:ℕ) - Real.log (os.length - a:ℕ) := by
  induction tail with
  | nil => simp [cost]
  | cons b l ih =>
    have he : (b::l++os).length - a = (l++os).length - a + 1 := by
      simp only [List.cons_append,List.length_cons,List.length_append]
      omega
    rw [cost,mul_one,rate,he]
    exact (add_le_add ih (log_step (show 0 < (l++os).length - a by
      rw [List.length_append];omega))).trans_eq (by ring)

theorem dyadic {j : ℕ} (ha : 2^j ≤ os.length-a) (hm : (N).length ≤ 2^40) :
    cost a (fun _ _ => 1) os tail ≤ (40 - (j:ℝ)) * Real.log 2 := by
  have he : a < os.length := by
    have : 0 < 2^j := by positivity
    omega
  refine (log_bound os tail a he).trans ?_
  have hi : 0 < (N).length - a := by rw [List.length_append];omega
  have hu := Real.log_le_log (show (0:ℝ) < ((N).length - a:ℕ) by positivity)
    (show (((N).length - a:ℕ):ℝ) ≤ 2^40 by exact_mod_cast (Nat.sub_le _ _).trans hm)
  have hl := Real.log_le_log (show (0:ℝ) < 2^j by positivity)
    (show (2:ℝ)^j ≤ (os.length-a:ℕ) by exact_mod_cast ha)
  rw [Real.log_pow] at hu hl
  exact (sub_le_sub hu hl).trans_eq (by push_cast;ring)

theorem twenty (ha : 4096 ≤ os.length-a) (hm : (N).length ≤ 2^40) :
    cost a (fun _ _ => 1) os tail ≤ 20 :=
  (dyadic os tail a (j:=12) ha hm).trans (by norm_num;linarith only [Real.log_two_lt_d9])
end Circuit.Lifetime
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
