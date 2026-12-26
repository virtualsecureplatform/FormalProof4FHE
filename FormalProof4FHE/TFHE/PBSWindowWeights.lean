module
public import FormalProof4FHE.TFHE.PBSWindowSplit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Window
open Triple.Dormant
open Merge (Key Frame state advanceState intended good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d : ℕ}
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ ν

/-- The actual mass of a frame, with all previous calls checked.
The measure is unnormalized even at a fixed key. -/
def mass (d i : ℕ) (k : Key) (z : Frame) :=
  (ν).real {x | live t b d i k x ∧ state t b i k x = z}

def visits (d j : ℕ) (k : Key) (z : Frame) :=
  flag (Backward.danger t d j k z)

theorem at_key (d i j : ℕ) (k : Key) :
    (ν).real (Set.ofPred (fromState t b d i j k)) =
      ∑ z, mass rows t b d i k z * visits t d j k z := by
  rw [Transport.partition ν (fromState t b d i j k) (state t b i k)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Transport.mass,visits,mass]
  by_cases h : Backward.danger t d j k z
  · rw [flag_true h,mul_one]
    refine congrArg (ν).real (Set.ext fun x => ?_)
    change (fromState t b d i j k x ∧ state t b i k x = z) ↔ live t b d i k x ∧ state t b i k x = z
    exact ⟨fun hh => ⟨hh.1.1,hh.2⟩,fun hh => ⟨⟨hh.1,hh.2.symm ▸ h⟩,hh.2⟩⟩
  have he : {x | fromState t b d i j k x ∧ state t b i k x = z} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => h (hx.2 ▸ hx.1.2)
  rw [flag_false h,mul_zero,he,measureReal_empty]

theorem weight_eq (d i j : ℕ) :
    fromMass rows t b d i j =
      ∑ k, (μ).real {k} * ∑ z, mass rows t b d i k z * visits t d j k z := by
  rw [fromMass,Merge.split μ ν (fromState t b d i j)]
  simp only [at_key]
end Circuit.Window
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
