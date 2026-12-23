module
public import FormalProof4FHE.TFHE.PBSOrderBandGrid
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.OrderBand
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open TwoWeights (tuned)
open LevelSix (fee rational)
variable {n d : ℕ}
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000

abbrev Bin := Fin 512

def low (b : Bin) : Z :=
  ⟨128 * min b.val (511-b.val),by omega⟩

def split (h : 9 ≤ d) : Bin × Fin (2^(d-9)) ≃ Fin (2^d) :=
  finProdFinEquiv.trans (finCongr (show 512 * 2^(d-9) = 2^d by
    rw [show 512 = 2^9 from rfl,←pow_add,Nat.add_sub_of_le h]))

theorem lower (hd : d ≤ 16) (h : 9 ≤ d) (b : Bin) (x : Fin (2^(d-9))) :
    Arc.radius (low b) ≤ Arc.radius (point d (split h (b,x))) := by
  have he : (2:ℕ)^(d-9) * 2^(16-d) = 128 := by
    rw [←pow_add,show d-9+(16-d) = 7 by omega]
    rfl
  have hx : x.val * 2^(16-d) < 128 :=
    (Nat.mul_lt_mul_of_pos_right x.isLt (by positivity : 0 < 2^(16-d))).trans_eq he
  have hv : (split h (b,x)).val = x.val + 2^(d-9)*b.val := rfl
  unfold Arc.radius
  rw [integer hd,hv,add_mul,mul_comm (2^(d-9)) b.val,mul_assoc,he]
  unfold low
  simp only
  omega

def cost (a : Z) := (rational a)⁻¹^2

set_option maxHeartbeats 24000000 in
theorem coarse : ∑ b : Bin, cost (low b) ≤ (3/50:ℚ)*512 := by decide +kernel

set_option maxHeartbeats 14000000 in
theorem short : ∀ i : Fin 2, ∑ b, cost (point (7+i.val) b) ≤ (3/50:ℚ)*2^(7+i.val) := by
  decide +kernel
end Circuit.OrderBand
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
