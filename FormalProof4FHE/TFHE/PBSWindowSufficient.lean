module
public import FormalProof4FHE.TFHE.PBSWindowEarly
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Window
open Triple.Dormant
set_option exponentiation.threshold 1024
open Merge (Key Frame state advanceState intended good)
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool) {d : ℕ}
local notation "μ" => Merge.keys rows
local notation "ν" => inputLaw rows 1
local notation "λ₀" => Measure.prod μ ν

def covers (d h p a : ℕ) (v : ℝ) :=
  ∀ k < 28, ∀ r, p < r → r ≤ p+p →
    discrepancy rows t b d h (point a k r) ≤ point a k r * (v/2^40)

theorem arithmetic {h i g p : ℕ} {u v : ℝ} (hp : 0 < p) (hv : 0 ≤ u+v)
    (h₀ : p*i ≤ (p+1)*g) (h₁ : ((p:ℝ)+1)*(u+v) ≤ p*h) :
    (i:ℝ)*(u/2^40) + i*(v/2^40) ≤ h * (g*(1/2^40)) := by
  have hc : (p:ℝ)*i ≤ (p+1:ℝ)*g := by exact_mod_cast h₀
  have he := mul_le_mul_of_nonneg_right hc hv
  have ht := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) g)
  have hh : (i:ℝ)*(u+v) ≤ h*g := by
    apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ) by positivity)
    linarith only [he,ht]
  linarith only [hh]

theorem sufficient (hd : 42 ≤ d) (hu : d ≤ 69) {h p a : ℕ} {u v : ℝ}
    (ha : p*a = 4096) (hp : 0 < p) (hh : 0 < h) (hv : 0 ≤ u+v)
    (h₀ : risk rows t b d h ≤ u/2^40) (h₁ : 1/2^630 + u/2^40 ≤ 1/2^40)
    (h₂ : ((p:ℝ)+1)*(u+v) ≤ p*h)
    (hc : covers rows t b d h p a v) (g : ℕ) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) := by
  by_cases hs : 2^40 ≤ g+1
  · exact Renewal.saturation rows t b g hs
  by_cases hl : g ≤ 4096
  · refine (front rows t b hd hu hl).trans ?_
    rw [Nat.cast_succ,add_mul,one_mul]
    exact le_add_of_nonneg_of_le (by positivity) (by norm_num)
  obtain ⟨k,hk,r,hr,hr',hgi,hi⟩ := schedule (g := g) ha (by omega) (by omega)
  exact test rows t b hd hh hgi h₀ (hc _ hk _ hr hr') h₁ (arithmetic hp hv hi h₂)
end Circuit.Window
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
