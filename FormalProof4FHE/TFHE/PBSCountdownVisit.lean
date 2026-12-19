module
public import FormalProof4FHE.TFHE.PBSLeafXor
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

theorem append (j : ℕ) : chain (j+1) = chain j ++ [(0,0)] :=
  List.replicate_succ'

theorem next_bad (hd : 42 ≤ d) (W : SwitchMasks) (i : Bool)
    (ha : ActiveKey (secret k.1)) (hi : Backward.fits t d (attach k 0) z i) :
    Backward.bad t d (attach k W) z ↔
      ¬ Backward.fits t d (attach k 0) (Response.successor t k z W) (Gate.nand.truth i i) := by
  constructor
  · rintro ⟨_,a,he,hf⟩
    rw [Backward.truth t hd he (show Backward.fits t d (attach k W) z i from hi)] at hf
    exact hf
  exact fun h => ⟨ha,i,hi,h⟩

/-- Start from any accurate frame. Only the newest register
matters in a self-NAND continuation. -/
theorem visit (hd : 42 ≤ d) (W : SwitchMasks) (v : Hybrid.Bits) (f : Hybrid.Registers)
    (ha : ActiveKey (secret k.1)) (hf : f 0 = Hybrid.ciphertext t k z)
    (hi : Backward.fits t d (attach k 0) z (v 0)) (j : ℕ) :
    Backward.danger t d j (attach k W) z ↔ Hybrid.fails t d k v f (chain j) W := by
  induction j generalizing z v f with
  | zero => simp [Backward.danger,Backward.reach,Hybrid.fails,chain]
  | succ j ih =>
    have he : Hybrid.frame t k f (0,0) W = Response.successor t k z W := by
      simp only [Hybrid.frame,Hybrid.query,hf]
      rfl
    have hu : Hybrid.right d k (Hybrid.update v (0,0)) (Hybrid.step t k f (0,0) W) 0 ↔
        Backward.fits t d (attach k 0) (Response.successor t k z W)
          (Gate.nand.truth (v 0) (v 0)) := by
      rw [Hybrid.step,he]
      rfl
    have hl : Backward.allowed t d (attach k W) z := ⟨ha,v 0,hi⟩
    rw [append,Hybrid.split,hu]
    change Backward.bad t d (attach k W) z ∨ Backward.allowed t d (attach k W) z ∧
      Backward.danger t d j (attach k W) (Response.successor t k z W) ↔ _
    rw [next_bad t d k z hd W _ ha hi,and_iff_right hl]
    by_cases h : Backward.fits t d (attach k 0) (Response.successor t k z W)
      (Gate.nand.truth (v 0) (v 0))
    · rw [or_iff_right (not_not.mpr h),or_iff_right (not_not.mpr h)]
      apply ih _ _ _ _ h
      rw [Hybrid.step,he]
      rfl
    exact iff_of_true (Or.inl h) (Or.inl h)
end Circuit.Countdown
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
