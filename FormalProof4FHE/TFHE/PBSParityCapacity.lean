module
public import FormalProof4FHE.TFHE.PBSParityHistory
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Hybrid (Registers Bits)
variable (t : Twiddles) (d : ℕ) {n : ℕ} (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable (os : List Op) (o : Op) (tail : List Op)

open Capacity (passed)
set_option exponentiation.threshold 8192
set_option maxRecDepth 16000

def risk (m : ℕ) : ℚ := 1/2^5516 + 209/28*(2^40*(181/209)^(5516-(m-1)))

theorem barrier {m c e : ℕ} (hm : 0 < m) (hn : m ≤ 5517)
    (h : 88256 < 14*(c+1) + 2*m) (hc : risk m ≤ 1/2^e)
    (hl : Fiber.linked os) (hg : m ≤ os.length) :
    (stockLaw rows (n+1)).real {v | c < passed bits t v os} ≤ 1/2^e := by
  let xs := os.drop (os.length-m)
  let ys := os.take (os.length-m)
  have he : ys ++ xs = os := List.take_append_drop _ _
  have hx : xs.length = m := by unfold xs;rw [List.length_drop];omega
  have hh : linked (ys ++ xs) := by rw [he];exact hl
  have hb := units t bits rows xs (Capacity.suffix_linked ys xs hh) (by omega)
    (by intro hz;rw [hz,List.length_nil] at hx;omega)
  rw [hx] at hb
  have hr := (Rat.cast_le (K := ℝ)).mpr hc
  unfold risk at hr
  push_cast at hr
  rw [← he]
  refine (measureReal_mono ?_).trans (hb.trans hr)
  intro v hv hi
  have hw := Capacity.weighted_pass bits t v ys xs hh hi
  change c < passed bits t v (ys ++ xs) at hv
  omega

theorem ceiling5117 (hl : Fiber.linked os) (hg : 5117 ≤ os.length) :
    (stockLaw rows (n+1)).real {v | 5573 < passed bits t v os} ≤ 1/2^40 :=
  barrier t bits rows os (by decide) (by decide) (by decide) (by decide +kernel) hl hg

theorem ceiling5176 (hl : Fiber.linked os) (hg : 5176 ≤ os.length) :
    (stockLaw rows (n+1)).real {v | 5564 < passed bits t v os} ≤ 1/2^27 :=
  barrier t bits rows os (by decide) (by decide) (by decide) (by decide +kernel) hl hg

theorem ceiling5300 (hl : Fiber.linked os) (hg : 5300 ≤ os.length) :
    (stockLaw rows (n+1)).real {v | 5546 < passed bits t v os} ≤ 1/2^2 :=
  barrier t bits rows os (by decide) (by decide) (by decide) (by decide +kernel) hl hg
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
