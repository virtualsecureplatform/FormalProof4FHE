module
public import FormalProof4FHE.TFHE.PBSTiltIncident
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy

open Circuit
variable (d c : ℕ)

theorem rate (h : bill d (48/2^50) ≤ (c:ℝ)/2^50) : FourStep.Rate d c := by
  intro n bits rows t os o
  have hh := incident bits rows t d os o FourStep.paid (by norm_num : (0:ℝ) ≤ 48/2^50)
    (fun s a b i j reuse => local_bound d s t a b i j rows reuse)
  refine (measureReal_mono ?_ (measure_ne_top (stockLaw rows (n+1)) _)).trans (hh.trans h)
  exact fun v hv => FourStep.paid_tree d bits t os o v hv

theorem unit_rate (h : bill d (322/2^54) ≤ (c:ℝ)/2^50) : Coupled.Rate d c := by
  intro n bits rows t os o
  have hh := incident bits rows t d os o Aggregate.paid (by norm_num : (0:ℝ) ≤ 322/2^54)
    (fun s a b i j reuse => unit_bound d s t a b i j rows reuse)
  refine (measureReal_mono ?_ (measure_ne_top (stockLaw rows (n+1)) _)).trans (hh.trans h)
  exact fun v hv => Coupled.paid_tree d bits t os o v hv

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
