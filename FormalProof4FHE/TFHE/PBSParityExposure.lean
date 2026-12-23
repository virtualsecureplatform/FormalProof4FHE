module
public import FormalProof4FHE.TFHE.PBSParityPast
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
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed) (v : Bits) (f : Registers)
  (o : Op) (tail : List Op)

theorem exposure (W : SwitchMasks) (h : Stopped.exposed t d k v f o tail W) :
    disrupted (secret k.1) t (k.2.1,W,k.2.2) f o tail := by
  refine ⟨h.1.1,fun hi => h.2.2 ?_⟩
  rw [split t k f W o tail] at hi
  obtain ⟨a,ha,hc⟩ := first _ _ hi
  refine ⟨a,fun x hx => ha x.1 ?_,hc⟩
  exact trace_subset t k (Hybrid.step t k f o W) W d (Hybrid.update v o) tail x hx

theorem loss :
    Hybrid.bias t d k v f o tail ≤
      𝔼 W, flag (disrupted (secret k.1) t (k.2.1,W,k.2.2) f o tail) :=
  (Stopped.rate t d k v f o tail).trans
    (Finset.expect_le_expect fun W _ => monoFlag (exposure t d k v f o tail W))

theorem late (a : Secret) (r : RowWords) (g : RingTape → Registers)
    (hl : Fiber.linked (tail ++ [o])) (hn : tail.length ≤ 5516) :
    (𝔼 R, Hybrid.bias t d (a,R,r) v (g R) o tail) ≤ charge tail.length :=
  (Finset.expect_le_expect fun R _ => loss t d (a,R,r) v (g R) o tail).trans
    (sequence (secret a) t r g o tail hl hn)
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
