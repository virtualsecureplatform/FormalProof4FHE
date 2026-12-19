module
public import FormalProof4FHE.TFHE.PBSHybridSuffix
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

def conditional (o : Op) (tail : List Op) (u : Vector) :=
  let y := Response.target k (query f o) u
  𝔼 V, flag (fails t d k (update v o) (next t k f y) tail
    (Response.conditioned k (query f o) u V))

theorem project (o : Op) (tail : List Op) :
    bias t d k v f o tail =
      𝔼 u, let y := Response.target k (query f o) u
           flag (accepts t d k v f o y) *
             (conditional t d k v f o tail u - risk t d k (update v o) (next t k f y) tail) := by
  by_cases h : active (query f o)
  · have he := Response.integrate t k (query f o) h (fun y W =>
      flag (accepts t d k v f o y) * deviation t d k v f o tail y W)
    simp only [deviation,← Finset.mul_expect,Finset.expect_sub_distrib,Fintype.expect_const] at he
    exact he
  simp only [bias,keep,accepts,h,false_and,flag_false not_false,zero_mul,Fintype.expect_const]

theorem unused (o : Op) (tail : List Op)
    (h : ∀ y W V, fails t d k (update v o) (next t k f y) tail W ↔
      fails t d k (update v o) (next t k f y) tail V) :
    bias t d k v f o tail = 0 := by
  have hf (y : Frame) (W : SwitchMasks) : deviation t d k v f o tail y W = 0 := by
    rw [deviation,risk]
    exact sub_eq_zero.mpr ((Fintype.expect_const _).symm.trans
      (Finset.expect_congr rfl fun V _ => congrArg flag (propext (h y W V))))
  simp only [bias,hf,mul_zero,Fintype.expect_const]

theorem last (o : Op) : bias t d k v f o [] = 0 :=
  unused t d k v f o [] (by simp [fails])
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
