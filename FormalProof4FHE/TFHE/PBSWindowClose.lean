module
public import FormalProof4FHE.TFHE.PBSWindowTests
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

theorem inevitable (hd : 42 ≤ d) (h p a : ℕ) {v : ℝ}
    (hv : h ≤ v) (hn : (h:ℝ)*((h+1)/2) ≤ ((p+1:ℕ)*a:ℕ)*(v-h))
    (hc : ∀ n, price rows t b d n ≤ (n+1:ℕ)*(1/2^40)) :
    covers rows t b d h p a v := by
  intro k hk r hr _
  have hm : (p+1)*a ≤ point a k r :=
    Nat.mul_le_mul hr (Nat.le_mul_of_pos_right _ (by positivity))
  have ht := hn.trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hm)
    (sub_nonneg.mpr hv))
  refine (necessary rows t b hd h _ hc).trans ?_
  linarith only [ht]

theorem need_long (hd : 42 ≤ d)
    (hc : ∀ n, price rows t b d n ≤ (n+1:ℕ)*(1/2^40)) :
    covers rows t b d 5116 16 256 8124 :=
  inevitable rows t b hd _ _ _ (by norm_num) (by norm_num) hc

theorem need_medium (hd : 42 ≤ d)
    (hc : ∀ n, price rows t b d n ≤ (n+1:ℕ)*(1/2^40)) :
    covers rows t b d 256 16 256 264 :=
  inevitable rows t b hd _ _ _ (by norm_num) (by norm_num) hc

theorem need_short (hd : 42 ≤ d)
    (hc : ∀ n, price rows t b d n ≤ (n+1:ℕ)*(1/2^40)) :
    covers rows t b d 64 64 64 (129/2) :=
  inevitable rows t b hd _ _ _ (by norm_num) (by norm_num) hc
end Circuit.Window
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
