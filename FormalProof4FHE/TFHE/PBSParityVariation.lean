module
public import FormalProof4FHE.TFHE.PBSParityDifference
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

def stalled (W : SwitchMasks) :=
  ¬Stopped.pivot (Hybrid.query f o)
    (future t d k v f o tail (Hybrid.frame t k f o W) W)

theorem stall (W : SwitchMasks) (ha : active (Hybrid.query f o))
    (hs : stalled t d k v f o tail W) :
    disrupted (secret k.1) t (k.2.1,W,k.2.2) f o tail := by
  refine ⟨ha,fun hi => hs ?_⟩
  rw [split t k f W o tail] at hi
  obtain ⟨a,ha,hc⟩ := first _ _ hi
  refine ⟨a,fun x hx => ha x.1 ?_,hc⟩
  exact trace_subset t k (Hybrid.step t k f o W) W d (Hybrid.update v o) tail x hx

theorem drift_le (ha : active (Hybrid.query f o))
    (P : Frame → Outcome → ℝ) (hp : ∀ y r, 0 ≤ P y r) (hq : ∀ y r, P y r ≤ 1) :
    drift t d k v f o tail P ≤
      𝔼 W, flag (disrupted (secret k.1) t (k.2.1,W,k.2.2) f o tail) := by
  rw [cancel_free t d k v f o tail P ha]
  refine Finset.expect_le_expect fun W _ => ?_
  refine (sub_le_self _ (Finset.expect_nonneg fun V _ => mul_nonneg (flag_nonneg _) (hp _ _))).trans ?_
  exact (mul_le_of_le_one_right (flag_nonneg _) (hq _ _)).trans
    (monoFlag (stall t d k v f o tail W ha))

theorem variation (ha : active (Hybrid.query f o))
    (P : Frame → Outcome → ℝ) (hp : ∀ y r, 0 ≤ P y r) (hq : ∀ y r, P y r ≤ 1) :
    |drift t d k v f o tail P| ≤
      𝔼 W, flag (disrupted (secret k.1) t (k.2.1,W,k.2.2) f o tail) := by
  refine abs_le.mpr ⟨?_,drift_le t d k v f o tail ha P hp hq⟩
  have he := drift_le t d k v f o tail ha (fun y r => 1 - P y r)
    (fun y r => sub_nonneg.mpr (hq y r)) (fun y r => sub_le_self _ (hp y r))
  rw [complement] at he
  exact neg_le.mp he
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
