module
public import FormalProof4FHE.TFHE.PBSPrecisePhase
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
set_option maxRecDepth 5000
variable (s : Setup stock) (t : Twiddles) (R : RingTape) (W : SwitchMasks)

def program (ct : Cipher) :=
  (loaded (withRing s R) ct W).run (backend t (loaded (withRing s R) ct W)) (Native.phase s ct)
    positive (Native.fixedInput admissible) admissible
    (bounded _ t)

theorem output_eq (x : Tape stock) (hx : x none = 0) (l y : Cipher) :
    readPhase s (nand (withRing s R) W t (raw x) l y) =
    ((program s t R W (Native.combine .nand l y)).toLookup admissible).word x := by
  rw [nand_eq,raw_eq x hx, Native.accumulator_eq _ _ admissible (by decide +kernel) (by decide +kernel),
    ← (t.library stock).accumulator_eq _ admissible (accuracy t) Projected.allowance,
    Numerical.accumulator_eq,read_extract]
  rfl

theorem score_any {U : ℕ} (x : Tape stock) (hx : x none = 0) (ct : Cipher)
    (h : Bounded (loaded (withRing s R) ct W) (backend t (loaded (withRing s R) ct W)) U) :
    Direct.score (trial (withRing s R) t (raw x) ct W) R =
      ∑ i, Projected.projection ((loaded (withRing s R) ct W).run (backend t (loaded (withRing s R) ct W)) (Native.phase s ct)
        positive (Native.fixedInput admissible) admissible h).noise.rotation i x := by
  unfold Direct.score trial
  rw [raw_eq x hx]
  rfl

theorem score_eq (x : Tape stock) (hx : x none = 0) (ct : Cipher) :
    Direct.score (trial (withRing s R) t (raw x) ct W) R =
      ∑ i, Projected.projection (program s t R W ct).noise.rotation i x := by
  exact score_any s t R W x hx ct (bounded _ t)

theorem actual_sum (x : Tape stock) (hx : x none = 0) (ct : Cipher) :
    (program s t R W ct).noise.br.partialSum (brTerms stock) x =
      brValue (trial (withRing s R) t (raw x) ct W) R x := by
  unfold trial
  rw [raw_eq x hx]
  change (0:ℝ) + _ = _
  rw [zero_add]
  rfl

variable (r : RowWords) (a b : Tree)
local notation "S" => withRing s R

theorem addr_eq (x : Tape stock) (hx : x none = 0) (hr : raw x = r) :
    (current s t r a b R W).addr =
      (program s t R W (query S t r a b W)).noise.addr x := by
  unfold current trial
  rw [← hr,raw_eq x hx]
  exact rfl
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
