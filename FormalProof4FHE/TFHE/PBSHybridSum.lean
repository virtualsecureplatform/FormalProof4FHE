module
public import FormalProof4FHE.TFHE.PBSHybridMean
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
variable (v : Bits) (f : Registers)

theorem sum {X : Type} (os : List Op) (s : Finset X) (p : X → Registers → ℝ) :
    weight t d k v f os (fun g => ∑ x ∈ s, p x g) = ∑ x ∈ s, weight t d k v f os (p x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty,zero]
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx,add,ih]

theorem expect {X : Type} [Fintype X] (os : List Op) (p : X → Registers → ℝ) :
    weight t d k v f os (fun g => 𝔼 x, p x g) = 𝔼 x, weight t d k v f os (p x) := by
  simp only [Fintype.expect_eq_sum_div_card,div_eq_inv_mul,scale,sum]

def tailRisk (os tail : List Op) :=
  weight t d k v f os (fun g => risk t d k (logic v os) g tail)

def costAt (os : List Op) (o : Op) (tail : List Op) :=
  weight t d k v f os (fun g => charge t d k (logic v os) g o tail)

def correctionAt (os : List Op) (o : Op) (tail : List Op) :=
  weight t d k v f os (fun g => bias t d k (logic v os) g o tail)

theorem trade (os : List Op) (o : Op) (tail : List Op) :
    tailRisk t d k v f os (tail ++ [o]) =
      costAt t d k v f os o tail + correctionAt t d k v f os o tail +
        tailRisk t d k v f (o::os) tail := by
  rw [tailRisk,costAt,correctionAt,tailRisk,weight,logic_cons,←add,←add]
  exact congrArg (weight t d k v f os) (funext fun g => balance t d k (logic v os) g o tail)

theorem end_of_list (os : List Op) : tailRisk t d k v f os [] = 0 := by
  simp [tailRisk,risk,fails,zero]
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
