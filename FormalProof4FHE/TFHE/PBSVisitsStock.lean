module
public import FormalProof4FHE.TFHE.PBSVisitsRawTest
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

/-- Repeated operands are covered at every depth if the indicated
finite overlap test holds after a certified prefix. -/
theorem repeat_bound (f : Fin 1 → Bool) (H : Hybrid.Budget d p q) (hr : 41 ≤ p)
    (hu : d ≤ 69) (m : ℕ) (hc : enough t d f rows (chain m) p q) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure f t d (chain m))) ≤ m * (1/2^40) := by
  simpa only [chain,List.length_replicate] using
    linked t d f rows _ p q H hr hu (Fiber.self_linked m) hc

theorem self42 (f : Fin 1 → Bool) (m : ℕ) (hc : enough t 42 f rows (chain m) 190 193) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure f t 42 (chain m))) ≤ m * (1/2^40) :=
  repeat_bound t 42 rows 190 193 f Hybrid.budget42 (by decide) (by decide) m hc

theorem self44 (f : Fin 1 → Bool) (m : ℕ) (hc : enough t 44 f rows (chain m) 184 195) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure f t 44 (chain m))) ≤ m * (1/2^40) :=
  repeat_bound t 44 rows 184 195 f Hybrid.budget44 (by decide) (by decide) m hc

theorem self48 (f : Fin 1 → Bool) (m : ℕ) (hc : enough t 48 f rows (chain m) 148 159) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure f t 48 (chain m))) ≤ m * (1/2^40) :=
  repeat_bound t 48 rows 148 159 f Hybrid.budget48 (by decide) (by decide) m hc

theorem arbitrary42
    (h : rawScore t 42 bits rows T [] 190 193 41 os ≤ os.length * (1/2^39)) :
    (P).real (Set.ofPred (Tilt.failure bits t 42 os)) ≤ os.length * (1/2^40) :=
  by_raw_count t 42 bits rows os _ _ Hybrid.budget42 (by decide) h
end Circuit.Visits
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
