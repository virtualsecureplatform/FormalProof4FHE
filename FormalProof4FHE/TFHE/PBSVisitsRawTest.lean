module
public import FormalProof4FHE.TFHE.PBSVisitsRaw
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

/-- The numerator only asks whether a label occurs for the first
time. The denominator uses operand tests on the reference run. -/
def rawFits (m a : ℕ) :=
  let z : ℝ := (os.length-m:ℕ)
  rawScore t d bits rows T (left m os) p q 41 (right m os) * z ≤
    (z+(m-a:ℕ))^2 * (1/2^39)

theorem stricter {m a : ℕ} (h : rawFits t d bits rows os p q m a) :
    fits t d bits rows os p q m a :=
  (mul_le_mul_of_nonneg_right (raw_upper t d bits rows T (left m os) p q 41 (right m os))
    (Nat.cast_nonneg (os.length-m))).trans h

theorem by_raw_count (H : Hybrid.Budget d p q) (hr : 41 ≤ p)
    (hc : rawScore t d bits rows T [] p q 41 os ≤ os.length * (1/2^39)) :
    (F) os ≤ os.length * (1/2^40) :=
  all t d bits rows os p q H hr ((raw_upper _ _ _ _ _ _ _ _ _ _).trans hc)

theorem subsequent (H : Hybrid.Budget d p q) (hr : 41 ≤ p)
    {m a : ℕ} (hm : m ≤ os.length) (ha : a ≤ m) (hs : Accept.passes n d a (left m os))
    (hc : rawFits t d bits rows os p q m a) :
    (F) os ≤ os.length * (1/2^40) :=
  accepted t d bits rows os p q H hr hm ha hs (stricter t d bits rows os p q hc)
end Circuit.Visits
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
