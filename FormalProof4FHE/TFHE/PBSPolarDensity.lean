module
public import FormalProof4FHE.TFHE.PBSPolarScale
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Polar
open Triple.Dormant
open Merge (Frame Key maskOf)
variable (t : Twiddles) (b : Fin 1 → Bool) (k : Key) (m : Inputs 1)

theorem ratio {p v w : ℕ} (hv : 0 < v) (hw : 0 < w)
    (h : p*w ≤ 311*v) : (p:ℝ)/v ≤ 311/w := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

theorem fraction (z : Frame) :
    (𝔼 v, flag (view t b k m v = z)) ≤ 311 / Fintype.card Frame :=
  (count t b k m z).trans (ratio Fintype.card_pos Fintype.card_pos (scaling _ Peak.numeric))

theorem point (r : Fin 1 → Word) (z : Frame) :
    (𝔼 x, flag (Merge.state t b 0 k (x,r) = z)) ≤ 311/(Fintype.card Frame:ℝ) := by
  apply perm_bound _ slide
  exact fun x => fraction t b k (x,r) z

/-- Atom bound uniform in the complete shared evaluation key and bit. -/
theorem density (rows : RowLaws stock) (z : Frame) :
    (inputLaw rows 1).real {x | Merge.state t b 0 k x = z} ≤ 311/Fintype.card Frame := by
  rw [inputLaw,Coupled.mean_left _ (fun x r => Merge.state t b 0 k (x,r) = z)]
  exact Coupled.avg_flag _ _ (by positivity) fun r => point t b k r z
end Circuit.Polar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
