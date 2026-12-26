module
public import FormalProof4FHE.TFHE.PBSStairActual
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Stair
open Triple.Dormant Nibble
variable (t : Twiddles) (bits : Fin 14 → Bool) (x : Hybrid.Base 13)
variable (V : SwitchMasks)
local notation "f" => Hybrid.input bits x
local notation "bk" => Pinned.actual t bits (program 13) x V
local notation "z" => Hybrid.query (Book.regs bk) (op 13)

variable (rows : RowLaws stock)

theorem mask_law :
    HasLaw (fun y : Hybrid.Base 13 => y.2.1) (uniform (MasksIn 14)) (Hybrid.base rows 13) :=
  (measurePreserving_fst.comp measurePreserving_snd).hasLaw

theorem weight :
    (Hybrid.base rows 13).real {y | y.2.1 = masks} =
      1 / (Fintype.card (MasksIn 14) : ℝ) := by
  rw [(mask_law rows).measureReal_eq (p := fun u => u = masks)
    ((Set.to_countable _).measurableSet)]
  change (uniform (MasksIn 14)).real {masks} = _
  rw [measureReal_def,uniform_singleton,ENNReal.toReal_inv,ENNReal.toReal_natCast,one_div]

/-- The criterion can be strictly stronger on histories reached by the
ordinary primitive experiment. No positive probability of an actual
decryption error is claimed. -/
theorem positive :
    0 < (Hybrid.base rows 13).real {y | ∀ U, separates t bits y U} := by
  have h : 0 < (Hybrid.base rows 13).real {y | y.2.1 = masks} := by
    rw [weight]
    positivity
  exact lt_of_lt_of_le h (measureReal_mono fun y hy U => occurs t bits y U hy)
end Circuit.Stair
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
