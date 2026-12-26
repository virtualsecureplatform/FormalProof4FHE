module
public import FormalProof4FHE.TFHE.PBSVisitsPrefix
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Visits
open Double Triple.Dormant Hybrid
open Merge (Frame)
variable {n : ℕ} (t : Twiddles) (d : ℕ) (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable {D : Type} (g : View n D) (bad : D → Prop)
variable (os : List Op) (o : Op) (x : Hybrid.Base n) (W : SwitchMasks)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
variable (p q r : ℕ) (tail : List Op)
local notation "N" => (tail++os)


local notation "T" => rotation bits
local notation "I" => wrong t d
local notation "V" => score t d bits rows T os p q r tail
local notation "L" => (tail.length:ℝ)

set_option maxRecDepth 24000
set_option exponentiation.threshold 8192
theorem bank : verified 5207 7 := ⟨by decide,2487,by decide +kernel⟩
theorem middle : verified 5224 222 := ⟨by decide,2499,by decide +kernel⟩
theorem near : verified 5232 1133 := ⟨by decide,2505,by decide +kernel⟩
theorem last : verified 5239 4715 := ⟨by decide,2510,by decide +kernel⟩

theorem long (hc : fits t d bits rows os p q 5207 7 ∨
    fits t d bits rows os p q 5224 222 ∨ fits t d bits rows os p q 5232 1133 ∨
    fits t d bits rows os p q 5239 4715) : enough t d bits rows os p q := by
  intro hg
  rcases hc with h|h|h|h
  · exact ⟨_,_,by omega,bank,h⟩
  · exact ⟨_,_,by omega,middle,h⟩
  · exact ⟨_,_,by omega,near,h⟩
  exact ⟨_,_,by omega,last,h⟩
end Circuit.Visits
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
