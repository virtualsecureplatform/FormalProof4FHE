module
public import FormalProof4FHE.TFHE.PBSCoupledPast
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Coupled
open Triple.Dormant Energy

open scoped ENNReal
variable (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
variable (R : RingTape) (i : RoundIdx) (U : Block)
local notation "R₁" => Function.update R i U

theorem coefficient_move (x : Tape stock) (k : ℕ) (hk : k < (i.val+1)*width stock) :
    Energy.weight (withRing s R₁) t c lut k x =
      Energy.weight (withRing s R) t c lut k x := by
  have hh : k < brTerms stock := hk.trans_le (Nat.mul_le_mul_right _ i.isLt)
  obtain ⟨j,b,r,l,he⟩ := brNumber_surj (p := stock) ⟨k,hh⟩
  have hv := congrArg Fin.val he
  rw [brNumber_val] at hv
  change brIndex (p := stock) j b r l = k at hv
  have hj : j.val ≤ i.val := by
    have hb : j.val * width stock < (i.val+1)*width stock :=
      (Nat.le_add_right _ _).trans_lt (hv.symm ▸ hk : brIndex (p := stock) j b r l < _)
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hb)
  rw [← hv,Energy.weight,Energy.weight,Setup.multiplier_eq,Setup.multiplier_eq,
    Setup.diff,Setup.diff]
  have hs := (attempt s t c lut (words x)).state_update R i U hj
  change (withRing s R₁).acc (backend t (withRing s R₁)) c (words x) lut j.val =
    (withRing s R).acc (backend t (withRing s R)) c (words x) lut j.val at hs
  rw [hs]
  rfl

theorem gain_move (a : ℝ) (x : Tape stock) :
    gain (withRing s R₁) t c lut a ((i.val+1)*width stock) x =
      gain (withRing s R) t c lut a ((i.val+1)*width stock) x := by
  rw [gain,gain,Energy.score,Energy.score]
  have hw := coefficient_move s t c lut R i U x
  have he : Energy.sum (Energy.weight (withRing s R₁) t c lut) noise ((i.val+1)*width stock) x =
      Energy.sum (Energy.weight (withRing s R) t c lut) noise ((i.val+1)*width stock) x :=
    Finset.sum_congr rfl fun k hk => congrArg (· * noise k x) (hw k (Finset.mem_range.mp hk))
  have hf : squares (Energy.weight (withRing s R₁) t c lut) ((i.val+1)*width stock) x =
      squares (Energy.weight (withRing s R) t c lut) ((i.val+1)*width stock) x :=
    Finset.sum_congr rfl fun k hk => congrArg (· ^ 2) (hw k (Finset.mem_range.mp hk))
  rw [he,hf]

end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
