module
public import FormalProof4FHE.TFHE.PBSPrefixCount
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Quarter
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical


def low (a : Z) := a+a+(a+a) = 0

def tag (a : Z) : Fin 4 := ⟨a.val / 16384,by omega⟩

theorem coordinates (a : Z) (ha : low a) :
    a.val = (tag a).val * 16384 := by
  simp only [low,Fin.ext_iff,Fin.val_add,Fin.val_zero] at ha
  simp only [tag]
  omega

theorem decode {a b : Z} (ha : low a) (hb : low b) (h : tag a = tag b) : a = b :=
  Fin.ext ((coordinates a ha).trans ((congrArg (fun c : Fin 4 => c.val*16384) h).trans
    (coordinates b hb).symm))

theorem amplitude (a : Z) (ha : low a) (hn : a ≠ 0) :
    (113:ℝ)/80 ≤ ‖chi a-1‖ := by
  rcases (HalfWave.order_two (a+a)).mp ha with hh|hh
  · have hu := ((HalfWave.order_two a).mp hh).resolve_left hn
    rw [hu,HalfWave.chord]
    norm_num
  have hu : chi a * chi a = -1 := by rw [←Harmonic.add,hh,HalfWave.amplitude]
  have he : (chi a - 1)^2 = -2 * chi a := by
    linear_combination hu
  have hm : ‖chi a - 1‖^2 = 2 := by
    rw [←norm_pow,he,norm_mul,norm_neg,Harmonic.unit]
    norm_num
  nlinarith only [hm,norm_nonneg (chi a-1)]
end Circuit.Quarter
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
