module
public import FormalProof4FHE.TFHE.PBSParityVariation
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Hybrid (Registers Bits)
open Stopped (future Outcome groups defect)
open Merge (Frame)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed) (v : Bits) (f : Registers)
variable (o : Op) (tail : List Op)

def payment (y : Frame) (r : Outcome) := flag (Hybrid.accepts t d k v f o y ∧ r.2)

theorem cost_eq :
    Hybrid.bias t d k v f o tail = drift t d k v f o tail (payment t d k v f o) := by
  unfold Hybrid.bias drift
  apply Finset.expect_congr rfl
  intro W _
  simp only [payment,Stopped.both,← Finset.mul_expect,← mul_sub]
  rfl

theorem absolute :
    |Hybrid.bias t d k v f o tail| ≤
      𝔼 W, flag (disrupted (secret k.1) t (k.2.1,W,k.2.2) f o tail) := by
  by_cases h : active (Hybrid.query f o)
  · rw [cost_eq]
    apply variation t d k v f o tail h _ (fun _ _ => flag_nonneg _)
    exact fun _ _ => (monoFlag (b := True) fun _ => trivial).trans_eq (flag_true trivial)
  have he : Hybrid.bias t d k v f o tail = 0 := by
    simp only [Hybrid.bias,Hybrid.keep,Hybrid.accepts,h,false_and,flag_false not_false,
      zero_mul,Fintype.expect_const]
  rw [he,abs_zero]
  exact Finset.expect_nonneg fun _ _ => flag_nonneg _

theorem compare (os : List Op) {p q : Registers → ℝ} (h : ∀ g, |p g| ≤ q g) :
    |Hybrid.weight t d k v f os p| ≤ Hybrid.weight t d k v f os q := by
  rw [abs_le]
  refine ⟨?_,Hybrid.monotone t d k v f os (fun g => (abs_le.mp (h g)).2)⟩
  have hh := Hybrid.monotone t d k v f os
    (p := fun g => (-1:ℝ) * q g) (q := p) fun g => by
      rw [neg_one_mul]
      exact (abs_le.mp (h g)).1
  rwa [Hybrid.scale,neg_one_mul] at hh
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
