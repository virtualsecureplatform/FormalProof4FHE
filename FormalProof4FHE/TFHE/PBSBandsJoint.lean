module
public import FormalProof4FHE.TFHE.PBSBandsTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Bands
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Chronology (graph)
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (rows : RowLaws stock)
variable (os : List Op) {p q k K b e m u g d : ℕ}
local notation "G" => List.toFinset (graph n os)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))

set_option exponentiation.threshold 8192
set_option maxRecDepth 24000
theorem joint (Q : Margin.Quote d) (h₀ : 55 ≤ d) (hd : d ≤ 256) (h : (graph n os).Nodup)
    (hf : Frontier.fits G k b) (hc : fits k b e m) (hg : os.length ≤ g) (hn : g ≤ 5517)
    (hb : bill Q b e g ≤ 1/2^40) : (F) os ≤ 1/2^40 := by
  have he : bill Q b e os.length ≤ bill Q b e g :=
    add_le_add le_rfl (add_le_add (AngleCount.mono hg)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) (Margin.usage_nonneg Q)))
  have hu := (Rat.cast_le (K := ℝ)).mpr (he.trans hb)
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] at hu
  exact (bound bits t rows os Q h₀ hd h hf hc (hg.trans hn)).trans hu

theorem joint76 (h : (graph n os).Nodup) (hf : Frontier.fits G 2012 2415) (hg : os.length ≤ 5136) :
    (P).real (Set.ofPred (Tilt.failure bits t 76 os)) ≤ 1/2^40 :=
  joint bits t rows os Compensated.at76 (e := 56) (m := 9) (by decide) (by decide) h hf
    (by decide) hg (by decide) (by decide +kernel)

theorem joint77 (h : (graph n os).Nodup) (hf : Frontier.fits G 2005 2407) (hg : os.length ≤ 5135) :
    (P).real (Set.ofPred (Tilt.failure bits t 77 os)) ≤ 1/2^40 :=
  joint bits t rows os Compensated.at77 (e := 58) (m := 9) (by decide) (by decide) h hf
    (by decide) hg (by decide) (by decide +kernel)

theorem joint78 (h : (graph n os).Nodup) (hf : Frontier.fits G 1994 2395) (hg : os.length ≤ 5127) :
    (P).real (Set.ofPred (Tilt.failure bits t 78 os)) ≤ 1/2^40 :=
  joint bits t rows os Compensated.at78 (e := 61) (m := 9) (by decide) (by decide) h hf
    (by decide) hg (by decide) (by decide +kernel)
end Circuit.Bands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
