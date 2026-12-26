module
public import FormalProof4FHE.TFHE.PBSWindowGrid
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Window
open Triple.Dormant
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048
open Merge (Key Frame state advanceState intended good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d : ℕ}
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ ν

theorem early (hd : 42 ≤ d) (hu : d ≤ 69) {i : ℕ} (hi : i ≤ 5116) :
    price rows t b d i ≤ 15/2^44 := by
  have h := Margin.enough_link Compensated.at69 b rows t (b := 15/2^44)
    (m := 5117) (by decide +kernel) (chain (i+1)) (Fiber.self_linked _)
    (by simp only [chain,List.length_replicate]; omega)
  push_cast at h
  exact (measureReal_mono (Margin.shrink b t hd hu _)).trans h

theorem front (hd : 42 ≤ d) (hu : d ≤ 69) {i : ℕ} (hi : i ≤ 4096) :
    price rows t b d i ≤ 1/2^53 := by
  have h := Margin.enough_link Compensated.at69 b rows t (b := 1/2^53)
    (m := 4097) (by decide +kernel) (chain (i+1)) (Fiber.self_linked _)
    (by simp only [chain,List.length_replicate]; omega)
  push_cast at h
  exact (measureReal_mono (Margin.shrink b t hd hu _)).trans h
end Circuit.Window
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
