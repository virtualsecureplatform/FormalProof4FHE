module
public import FormalProof4FHE.TFHE.PBSTwoStepRigid
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.TwoStep
open Double Triple.Dormant Fiber Minor
set_option exponentiation.threshold 20000
open Merge (Key Frame follow advanceState)
open Stride (floor4 coarse)
variable (t : Twiddles) (k : Secret) (r : RowWords)
variable (R : RingTape) (x y : Cipher) (W : SwitchMasks)
local notation "S" => secret k

def stuck (W : SwitchMasks) := ¬Minor.free x y (children t k r R x y W)
def list (W : SwitchMasks) := Signed.menu 3 [x,y,child t k r R y W]

def hit (W : SwitchMasks) (u : Vector) :=
  ∃ i a, Signed.marks (Double.result S t r u i R) = list t k r R x y W a

theorem detects_stuck {d e : Direction} (h : splitPair x y d e) (u : Vector)
    (hs : stuck t k r R x y (W + move d (step u))) :
    hit t k r R x y W (arg k r R x W u) := by
  have hu : readout S r R x (W + move d (step u)) = readout S r R x W + floor4 u := by
    funext i
    rw [readout_add,h.2.2.1,step,←mul_assoc,show (2:Z)*2=4 by decide]
    rfl
  obtain ⟨i,hi⟩ := probe t k r R x W hu
  simp only [stuck,Minor.free,children,hi,stable t k r R y W d _ h.2.2.2.1] at hs
  exact ⟨i,Signed.listed _ (k := 3) (by simp) _ hs⟩

theorem reduce_stuck :
    (𝔼 V, flag (rankTwo x y ∧ stuck t k r R x y V)) ≤
      𝔼 V, 𝔼 u, flag (hit t k r R x y V u) := by
  by_cases h : rankTwo x y
  · obtain ⟨d,e,he⟩ := Minor.split x y h.1 h.2.1 h.2.2
    rw [average_shift (fun u => Equiv.addRight (move d (step u)))]
    apply Finset.expect_le_expect
    intro V _
    let F := fun u => flag (hit t k r R x y V u)
    have heq : (𝔼 u, F (arg k r R x V u)) = 𝔼 u, F u :=
      Fintype.expect_equiv (Equiv.addLeft (floor4 (readout S r R x V))) _ F (fun _ => rfl)
    refine le_trans ?_ heq.le
    exact Finset.expect_le_expect fun u _ => monoFlag fun hp =>
      detects_stuck t k r R x y V he u hp.2
  simp only [h,false_and,flag_false not_false,Fintype.expect_const]
  exact Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => flag_nonneg _

variable (X Y : RingTape → Cipher)

theorem stuck_bound :
    (𝔼 A, 𝔼 V, flag (rankTwo (X A) (Y A) ∧ stuck t k r A (X A) (Y A) V)) ≤
      1/2^2691 := by
  refine le_trans (Finset.expect_le_expect fun A _ => reduce_stuck t k r A (X A) (Y A)) ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun V _ => ?_
  refine le_trans ?_ ((Smooth.mark_list S t r true (fun _ => 0)
    (fun A => list t k r A (X A) (Y A) V) (Signed.card_codes 3)).trans (by norm_num))
  exact le_rfl
end Circuit.TwoStep
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
