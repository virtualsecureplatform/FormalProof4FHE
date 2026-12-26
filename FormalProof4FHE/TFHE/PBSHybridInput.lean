module
public import FormalProof4FHE.TFHE.PBSHybridFactor
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Hybrid
open Triple.Dormant
open Double Coupled
set_option exponentiation.threshold 2048
open Merge (Frame)
open Response (attach)
open Shared.Circuit (push)
variable (t : Twiddles) (d : ℕ) (k : Response.Fixed)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
local notation "ν" => inputLaw rows (n+1)
local notation "μ" => Merge.keys rows

def width := 2^18
def outside (w : Word) := ¬ Within w.val 0 (1/(width:ℝ))

theorem fresh : (operand rows).real (Set.ofPred outside) ≤ 1/2^512 := by
  have hl : HasLaw (toWord 32) (operand rows) rows.br.measure :=
    ⟨(toWord_measurable _).aemeasurable,rfl⟩
  rw [← hl.measureReal_eq (p := outside) ((Set.to_countable _).measurableSet)]
  have ht : Tail.fits 511 (1/8-1/2^18) (stock.bkSD^2) = true := by decide +kernel
  have hv : (sqProxy (stock.bkSD:ℝ) : ℝ) = ((stock.bkSD^2:ℚ):ℝ) := by
    rw [Rat.cast_pow]; rfl
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (oneSide ht hv rows.br.estimate) (oneSide ht hv rows.br.estimate.neg)).trans
      (by norm_num)))
  intro x hx
  refine le_abs.mp (show 1/8 - ((1/8-1/2^18:ℚ):ℝ) ≤ |quantize 32 x| from ?_)
  by_contra! h
  push_cast at h
  obtain ⟨k,hk⟩ := sampleWord_phase 32 x
  apply hx
  refine ⟨sampleWord 32 x + 2^32*k,?_,?_⟩
  · rw [word_value,zero_add]
    exact Int.modEq_iff_add_fac.mpr ⟨k,rfl⟩
  · push_cast
    rw [show ((sampleWord 32 x:ℝ)+4294967296*k)/2^32 = quantize 32 x by rw [hk]; ring]
    norm_num [width] at *
    linarith

def wide (os : List Op) (i : ℕ) (m : Inputs (n+1)) :=
  os.length ≤ i ∧ outside (m.2 (Fin.ofNat (n+1) (i-os.length)))

theorem wide_le (n : ℕ) (os : List Op) (i : ℕ) :
    (inputLaw rows (n+1)).real (Set.ofPred (wide os i)) ≤ 1/2^512 := by
  let j := Fin.ofNat (n+1) (i-os.length)
  have hp : HasLaw (fun m : Inputs (n+1) => m.2 j) (operand rows) (inputLaw rows (n+1)) :=
    ((measurePreserving_eval (fun _ : Fin (n+1) => operand rows) j).comp measurePreserving_snd).hasLaw
  have he := fresh rows
  rw [← hp.measureReal_eq (p := outside) ((Set.to_countable _).measurableSet)] at he
  refine (measureReal_mono ?_).trans he
  exact fun _ hv => hv.2
end Circuit.Hybrid
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
