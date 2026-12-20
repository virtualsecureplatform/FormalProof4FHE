module
public import FormalProof4FHE.TFHE.PBSLoggedLoss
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
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)

theorem normalized (n : ℕ) (a : ℝ) :
    Hybrid.mean rows (fun _ : Hybrid.Base n => a) = a := by
  simp [Hybrid.mean,←Finset.sum_mul]

theorem loss_bound {p q : ℕ} (H : Hybrid.Budget d p q) (os : List Op) :
    Hybrid.mean rows (loss t d bits os) ≤ os.length * (1/2^p) := by
  induction os with
  | nil =>
    unfold loss
    simp only [Hybrid.weight,sub_self,normalized,List.length_nil,Nat.cast_zero,
      zero_mul,le_refl]
  | cons o os ih =>
    refine (Hybrid.mean_le rows (cost t d bits os o)).trans ?_
    rw [Hybrid.mean_add,Hybrid.mean_add,Hybrid.mean_mul,Hybrid.average_eq,
      List.length_cons,Nat.cast_succ,add_mul,one_mul]
    refine add_le_add ih ?_
    refine (add_le_add (Hybrid.guard_cost rows n os o) le_rfl).trans
      ((H.enough t bits rows os o).trans ?_)
    split
    · exact le_rfl
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) H.finer)

def remainder (os : List Op) (δ : ℝ) :=
  Hybrid.mean rows fun a : Hybrid.Base n =>
    missing t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os δ

/-- The remaining term counts only comparison runs with every gate
active and accurate. The shared-key computation is unchanged. -/
theorem arbitrary {p q : ℕ} (H : Hybrid.Budget d p q) (os : List Op) {δ : ℝ} (hδ : 0 ≤ δ) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      os.length * (1/2^p) + remainder t d bits rows os δ + 630*(4096^os.length*δ) := by
  rw [Hybrid.experiment t d bits rows H.low os]
  unfold Hybrid.tailMean
  simp only [Hybrid.tailRisk,Hybrid.weight,logic]
  refine (Hybrid.mean_le rows (fun a : Hybrid.Base n =>
    bound t d a.1 (Hybrid.source bits) (Hybrid.input bits a) os hδ)).trans ?_
  rw [Hybrid.mean_add,Hybrid.mean_add,normalized]
  exact add_le_add (add_le_add (loss_bound t d bits rows H os) le_rfl) le_rfl
end Circuit.Logged
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
