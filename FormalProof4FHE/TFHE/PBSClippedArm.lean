module
public import FormalProof4FHE.TFHE.PBSClippedKeys
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Clipped
open Triple.Dormant
open Merge (Key Frame state intended)
variable (rows : RowLaws stock) (t : Twiddles) (b c : Fin 1 → Bool) (m n : ℕ) (d : ℕ)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ (Measure.prod ν ν)

def early (k : Key) (u : Frame) :=
  ∃ i ∈ Finset.range m, ∃ z, Overflow.fault t b d i k z ∧
    (Merge.advanceState t k)^[m-i] z = u

theorem located (k : Key) (x : Inputs 1) (h : Overflow.visited t b d (Finset.range m) (k,x)) :
    early t b m d k (state t b m k x) := by
  obtain ⟨i,hi,hf⟩ := h
  exact ⟨i,hi,_,hf,Overflow.future t b k x i m (Finset.mem_range.mp hi).le⟩

theorem charged {e : ℕ} (h : Mixed.witness d e) :
    (𝔼 z, (μ).real {k | early t b m d k z}) ≤ m * (1/2^e) := by
  rw [Merge.exchange μ (early t b m d)]
  refine le_trans (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (Overflow.union (Finset.range m) (fun i => Overflow.fault t b d i k)
      (fun i => (Merge.advanceState t k)^[m-i])) (show 0 ≤ (μ).real {k} from measureReal_nonneg)) ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)/2^e) ?_).trans_eq
    (by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul])
  intro i _
  rw [← Merge.exchange μ (Overflow.fault t b d i)]
  exact Overflow.reference rows t b h i
end Circuit.Clipped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
