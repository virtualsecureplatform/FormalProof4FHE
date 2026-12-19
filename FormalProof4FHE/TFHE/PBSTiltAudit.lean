module
public import FormalProof4FHE.TFHE.PBSTiltCheck
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy

theorem valid {d k c f : ℕ} (h : check d k c f) :
    bill d (48/2^50) ≤ (c:ℝ)/2^50 ∧ bill d (322/2^54) ≤ (f:ℝ)/2^50 := by
  unfold check at h
  dsimp only at h
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true h
  have hu := lower_bound d k _ h₁ rfl
  have hp := (Rat.cast_le (K := ℝ)).mpr h₂
  have hq := (Rat.cast_le (K := ℝ)).mpr h₃
  push_cast at hu hp hq
  unfold bill
  constructor <;> linarith only [hu,hp,hq]

theorem priced {d k c f : ℕ} (h : check d k c f) :
    FourStep.Rate d c ∧ Coupled.Rate d f :=
  ⟨rate d c (valid h).1,unit_rate d f (valid h).2⟩

theorem check61 : check 61 62 49 21 := by decide +kernel
theorem check64 : check 64 55 78 50 := by decide +kernel
theorem check65 : check 65 52 193 165 := by decide +kernel
theorem check66 : check 66 50 735 707 := by decide +kernel

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
