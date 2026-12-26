module
public import FormalProof4FHE.TFHE.PBSStoppedLeak
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Stopped
open Triple.Dormant Hybrid
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
local notation "ν" => inputLaw rows (n+1)
local notation "μ" => Merge.keys rows

def debit (os : List Op) (o : Op) (tail : List Op) :=
  Hybrid.mean rows fun x : Hybrid.Base n =>
    Hybrid.weight t d x.1 (Hybrid.source bits) (Hybrid.input bits x) os
      (fun g => (score t d x.1 (logic (Hybrid.source bits) os) g o tail : ℝ))

theorem account (os : List Op) (o : Op) (tail : List Op) :
    Hybrid.response t d bits rows os o tail =
      debit t d bits rows os o tail / (Fintype.card SwitchMasks:ℝ)^2 := by
  simp only [Hybrid.response,Hybrid.correctionAt,score_eq,div_eq_inv_mul,Hybrid.scale,Hybrid.mean_mul,debit]

theorem accumulate_div (a : List Op → Op → List Op → ℝ) (x : ℝ) (bs os : List Op) :
    Hybrid.accumulate (fun ps o tail => a ps o tail / x) bs os = Hybrid.accumulate a bs os / x := by
  induction bs generalizing os with
  | nil => simp [Hybrid.accumulate]
  | cons o bs ih => rw [Hybrid.accumulate,Hybrid.accumulate,ih,add_div]

def total (os : List Op) :=
  Hybrid.accumulate (debit t d bits rows) os.reverse [] / (Fintype.card SwitchMasks:ℝ)^2

theorem exact_total (os : List Op) :
    Hybrid.shared t d bits rows os = total t d bits rows os := by
  have he := funext fun ps => funext fun o => funext fun tail =>
    account t d bits rows ps o tail
  rw [Hybrid.shared,he,total,accumulate_div]

theorem precision {p q : ℕ} (H : Hybrid.Budget d p q) (os : List Op) :
    total t d bits rows os ≤ (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ∧
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      total t d bits rows os + Hybrid.estimate p q (Hybrid.pairs os) os.length := by
  rw [← exact_total]
  exact Hybrid.interval t d bits rows os H
end Circuit.Stopped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
