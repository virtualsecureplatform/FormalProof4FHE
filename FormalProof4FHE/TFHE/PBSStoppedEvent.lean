module
public import FormalProof4FHE.TFHE.PBSStoppedGroups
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
open Hybrid (Bits Registers)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed) (v : Bits) (f : Registers)
variable (o : Op) (tail : List Op)

abbrev Outcome := Log × Prop

def future (y : Frame) (W : SwitchMasks) : Outcome :=
  let v' := Hybrid.update v o
  let g := Hybrid.next t k f y
  (trace t d k v' g W tail, Hybrid.fails t d k v' g tail W)

def now (y : Frame) (W : SwitchMasks) :=
  Hybrid.frame t k f o W = y

def defect (y : Frame) (r : Outcome) :=
  diff (future t d k v f o tail y) (now t k f o y) r

theorem locked (y : Frame) (W : SwitchMasks)
    (a : Direction) (u : Vector)
    (ha : covers (future t d k v f o tail y W).1 a) :
    future t d k v f o tail y (W + move a u) = future t d k v f o tail y W := by
  let g := Hybrid.next t k f y
  let b := Hybrid.update v o
  obtain ⟨hr,hf,_⟩ := replay t d k b g W _ tail (shift t d k b g W tail a u ha)
  exact Prod.ext hr (propext hf)

def signed (y : Frame) :=
  ∑ r ∈ groups (future t d k v f o tail y), flag r.2 * defect t d k v f o tail y r

theorem resolve (y : Frame) :
    (𝔼 W, flag (now t k f o y W) * deviation t d k v f o tail y W) =
      signed t d k v f o tail y :=
  covariance (future t d k v f o tail y) (fun r => flag r.2) (now t k f o y)

theorem expansion :
    Hybrid.bias t d k v f o tail =
      ∑ y, flag (accepts t d k v f o y) * signed t d k v f o tail y := by
  unfold Hybrid.bias Hybrid.keep
  rw [diagonal (Hybrid.frame t k f o) (fun y W =>
    flag (accepts t d k v f o y) * deviation t d k v f o tail y W)]
  apply Finset.sum_congr rfl
  intro y _
  rw [← resolve,Finset.mul_expect]
  exact Finset.expect_congr rfl fun W _ => mul_left_comm _ _ _
end Circuit.Stopped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
