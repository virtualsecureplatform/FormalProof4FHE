module
public import FormalProof4FHE.TFHE.PBSScalarMaximum
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Scalar
open Triple.Dormant Response
open Merge (Key Frame state advanceState result good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
variable (d : ℕ) (k : Response.Fixed) (z : Frame)

local notation "κ" => attach k 0

/-- Take the signed average within an entire row before taking a maximum. -/
def cap (f : Frame → ℝ) :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty (rowValue t d k f))

theorem adequate {f : Frame → ℝ} (a) : rowValue t d k f a ≤ cap t d k f :=
  (Finset.le_sup' _ (Finset.mem_univ a)).trans (le_max_right _ _)

theorem cap_le {f : Frame → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ a, rowValue t d k f a ≤ r) : cap t d k f ≤ r :=
  max_le hr (Finset.sup'_le _ _ (fun x _ => hf x))

def cost (j : ℕ) :=
  Response.mean rows fun a => cap t d a fun y => Response.bias t d a y j

theorem controls (hd : 42 ≤ d) : Aperture.controls rows t b d (cost rows t d) := by
  intro j
  refine ⟨?_,?_⟩
  · unfold cost Response.mean
    exact Finset.sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg (le_max_left _ _)
  intro i
  rw [correction rows t b d hd]
  apply Response.mean_le
  intro a
  exact seed_le rows t b a (le_max_left _ _) (iterate_le t d a (le_max_left _ _)
    (adequate t d a) i)

theorem le_worst (j) : cost rows t d j ≤ Countdown.worst rows t d j := by
  refine Response.mean_le _ fun a => cap_le t d a (Countdown.positive _ _ _ _) ?_
  exact row_le t d a (Countdown.positive t d a j)
    (fun y => (le_abs_self _).trans (Countdown.le_peak _ _ _ y _))
end Circuit.Scalar
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
