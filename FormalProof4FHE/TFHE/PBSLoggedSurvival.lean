module
public import FormalProof4FHE.TFHE.PBSLoggedMean
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Logged
open Triple.Dormant Hybrid Transcript
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable (v : Bits) (f : Registers) (o : Op)
local notation "S" => setup k
local notation "E" => errors k

theorem product_flag (a b : Prop) : flag (a ∧ b) = flag a * flag b := by
  by_cases h : a <;> simp [h]

theorem survival (bs : List Op) :
    (𝔼 z, flag (safe t d k v f bs (sample t k f bs z))) =
      Hybrid.weight t d k v f bs.reverse (fun _ => 1) := by
  induction bs generalizing f v with
  | nil => simp [safe,Hybrid.weight]
  | cons o bs ih =>
    rw [List.reverse_cons,append,← expected]
    refine (cons_mean (m := bs.length) (fun z =>
      flag (safe t d k v f (o::bs) (sample t k f (o::bs) z)))).trans ?_
    refine Finset.expect_congr rfl fun u _ => ?_
    simp only [fresh_step,product_flag,←Finset.mul_expect,ih]

def missing (os : List Op) (δ : ℝ) :=
  𝔼 z, flag (safe t d k v f os.reverse (sample t k f os.reverse z) ∧
    ¬covered t k f os.reverse δ (sample t k f os.reverse z))

theorem bound (os : List Op) {δ : ℝ} (hδ : 0 ≤ δ) :
    risk t d k v f os ≤
      (1-Hybrid.weight t d k v f os (fun _ => 1)) +
        missing t d k v f os δ + 630*(4096^os.length * δ) := by
  have ht := survival t d k v f os.reverse
  rw [List.reverse_reverse] at ht
  have hi := comparison t d k v f os hδ
  have he (a b : Prop) : flag a = flag (a ∧ b) + flag (a ∧ ¬b) := by
    by_cases h : b <;> simp [h]
  have hh := Finset.expect_congr (s := Finset.univ) rfl (fun z _ =>
    he (safe t d k v f os.reverse (sample t k f os.reverse z))
      (covered t k f os.reverse δ (sample t k f os.reverse z)))
  rw [Finset.expect_add_distrib,ht] at hh
  unfold missing
  linarith only [hh,hi]
end Circuit.Logged
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
