module
public import FormalProof4FHE.TFHE.PBSEndpointAppend
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Endpoint
open Triple.Dormant Hybrid Transcript
open Logged (Cells played sample)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable (v : Bits) (f : Registers) (o : Op) (bs : List Op)
local notation "S" => Logged.setup k
local notation "E" => Logged.errors k

def sharedMass (P : Cells bs → Prop) :=
  𝔼 W, flag (P (played t k f bs W))

def idealMass (P : Cells bs → Prop) :=
  𝔼 z, flag (P (sample t k f bs z))

def miss := fun y : Cells bs => ¬clean t d k v f bs y

theorem addShared :
    sharedMass t k f (bs ++ [o]) (miss t d k v f (bs ++ [o])) =
      sharedMass t k f bs (miss t d k v f bs) +
      sharedMass t k f (bs ++ [o]) (first t d k v f (bs ++ [o])) := by
  unfold sharedMass
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun W _ => ?_
  exact append t d k v f o bs (fun _ c => mask S E c W)
    (fun _ c => mask S E c W) fun _ _ _ => rfl

theorem addIdeal :
    idealMass t k f (bs ++ [o]) (miss t d k v f (bs ++ [o])) =
      idealMass t k f bs (miss t d k v f bs) +
      idealMass t k f (bs ++ [o]) (first t d k v f (bs ++ [o])) := by
  unfold idealMass
  refine dropMean (by simp) _ _ _ fun u z h => ?_
  exact append t d k v f o bs (fun i _ => u i)
    (fun i _ => z i) fun i j hij => funext fun _ => h i j hij

def prefixes (g : List Op → ℝ) : List Op → ℝ
  | [] => 0
  | o::os => prefixes g os + g (os.reverse ++ [o])

/-- Only first failures occur in the signed sum. At no point must the
support of the entire comparison history fit into the shared tape. -/
theorem decompose (g : List Op → ℝ)
    (h : ∀ b, sharedMass t k f b (first t d k v f b) -
      idealMass t k f b (first t d k v f b) = g b) (os : List Op) :
    sharedMass t k f os.reverse (miss t d k v f os.reverse) =
      idealMass t k f os.reverse (miss t d k v f os.reverse) + prefixes g os := by
  induction os with
  | nil => simp [sharedMass,idealMass,miss,clean,prefixes]
  | cons a os ih =>
    rw [List.reverse_cons,addShared,addIdeal,prefixes,ih,←h]
    ring
end Circuit.Endpoint
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
