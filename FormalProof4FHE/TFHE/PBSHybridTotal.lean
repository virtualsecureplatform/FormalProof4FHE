module
public import FormalProof4FHE.TFHE.PBSHybridAverage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
local notation "ν" => inputLaw rows (n+1)
local notation "μ" => Merge.keys rows

def payment (os : List Op) (o : Op) (tail : List Op) :=
  mean rows fun x : Base n => costAt t d x.1 (source bits) (input bits x) os o tail

def response (os : List Op) (o : Op) (tail : List Op) :=
  mean rows fun x : Base n => correctionAt t d x.1 (source bits) (input bits x) os o tail

def accumulate (p : List Op → Op → List Op → ℝ) : List Op → List Op → ℝ
  | [], _ => 0
  | o::bs, os => p os o bs.reverse + accumulate p bs (o::os)

theorem peel (os : List Op) (o : Op) (tail : List Op) :
    tailMean t d bits rows os (tail ++ [o]) =
      payment t d bits rows os o tail + response t d bits rows os o tail +
      tailMean t d bits rows (o::os) tail := by
  simp only [tailMean,payment,response,trade,mean_add]

theorem telescope (bs os : List Op) :
    tailMean t d bits rows os bs.reverse =
      accumulate (payment t d bits rows) bs os + accumulate (response t d bits rows) bs os := by
  induction bs generalizing os with
  | nil => simp [tailMean,end_of_list,mean,accumulate]
  | cons o bs ih =>
    rw [List.reverse_cons,peel,ih,accumulate,accumulate]
    abel

def localCost (os : List Op) := accumulate (payment t d bits rows) os.reverse []
def shared (os : List Op) := accumulate (response t d bits rows) os.reverse []

theorem identity (hd : 42 ≤ d) (os : List Op) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) =
      localCost t d bits rows os + shared t d bits rows os := by
  rw [experiment t d bits rows hd,localCost,shared,←telescope,List.reverse_reverse]
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
