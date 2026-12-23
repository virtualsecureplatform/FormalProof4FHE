module
public import FormalProof4FHE.TFHE.PBSCountdownVisit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Countdown
open Triple.Dormant
open Merge (Key Frame)
open Response (attach)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) (d : ℕ)
variable (k : Response.Fixed) (z : Frame)
local notation "μ" => Merge.keys rows

def file : Hybrid.Registers := fun _ => Hybrid.ciphertext t k z
def tag (i : Bool) : Hybrid.Bits := fun _ => i

theorem accepts (hd : 42 ≤ d) (i : Bool)
    (ha : ActiveKey (secret k.1)) (hi : Backward.fits t d (attach k 0) z i) (W : SwitchMasks) :
    Response.keep t d k z (Response.successor t k z W) ↔
      Hybrid.keep t d k (tag i) (file t k z) (0,0) W := by
  rw [Response.keep_iff,next_bad t d k z hd W i ha hi,
    and_iff_right (show Backward.allowed t d (attach k W) z from ⟨ha,i,hi⟩),not_not]
  rfl

theorem match_bias (hd : 42 ≤ d) (i : Bool)
    (ha : ActiveKey (secret k.1)) (hi : Backward.fits t d (attach k 0) z i) (j : ℕ) :
    Response.bias t d k z j =
      Hybrid.bias t d k (tag i) (file t k z) (0,0) (chain j) := by
  unfold Response.bias Hybrid.bias
  apply Finset.expect_congr rfl
  intro W _
  simp only [accepts t d k z hd i ha hi]
  by_cases h : Hybrid.keep t d k (tag i) (file t k z) (0,0) W
  · let y := Hybrid.frame t k (file t k z) (0,0) W
    let u := Hybrid.update (tag i) (0,0)
    let g := Hybrid.next t k (file t k z) y
    have he (V : SwitchMasks) :
        Response.reached t d k j (Response.successor t k z W) V =
          flag (Hybrid.fails t d k u g (chain j) V) :=
      congrArg flag (propext (visit t d k y hd V u g ha rfl h.2 j))
    simp only [Response.future,he]
    rfl
  simp only [flag_false h,zero_mul]

theorem difference (hd : 42 ≤ d) (j : ℕ) :
    |Response.bias t d k z j| ≤ 𝔼 W, flag
      (Parity.disrupted (secret k.1) t (k.2.1,W,k.2.2) (file t k z) (0,0) (chain j)) := by
  by_cases h : Backward.allowed t d (attach k 0) z
  · obtain ⟨ha,i,hi⟩ := h
    rw [match_bias t d k z hd _ ha hi]
    exact Parity.absolute _ _ _ _ _ _ _
  simp only [Response.bias,Response.keep,h,false_and,and_false,flag_false not_false,
    zero_mul,Fintype.expect_const,abs_zero]
  exact Finset.expect_nonneg fun _ _ => flag_nonneg _
end Circuit.Countdown
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
