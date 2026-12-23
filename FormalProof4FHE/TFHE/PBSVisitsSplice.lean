module
public import FormalProof4FHE.TFHE.PBSVisitsOverlap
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

def left (m : ℕ) (l : List Op) := l.drop (l.length-m)
def right (m : ℕ) (l : List Op) := l.take (l.length-m)

theorem whole (m : ℕ) (l : List Op) : right m l ++ left m l = l := List.take_append_drop _ _

theorem length_left {m : ℕ} (h : m ≤ os.length) : (left m os).length = m := by
  rw [left,List.length_drop]
  omega

theorem length_right (m : ℕ) : (right m os).length = os.length-m := by
  rw [right,List.length_take,min_eq_left (Nat.sub_le _ _)]

/-- A condition on the unaligned overlap count after m gates. Its
parameters are a cut position and the number of units already paid. -/
def fits (m a : ℕ) :=
  let z : ℝ := (os.length-m:ℕ)
  score t d bits rows T (left m os) p q 41 (right m os) * z ≤
    (z+(m-a:ℕ))^2 * (1/2^39)

theorem splice (H : Hybrid.Budget d p q) (hr : 41 ≤ p)
    {m a : ℕ} (hm : m ≤ os.length) (ha : a ≤ m)
    (hf : (F) (left m os) ≤ a * (1/2^40)) (hc : fits t d bits rows os p q m a) :
    (F) os ≤ os.length * (1/2^40) := by
  have he := length_left os hm
  have hv := continue_from t d bits rows (left m os) p q (right m os) H hr
    (ha.trans_eq he.symm) hf
  rw [length_right,he,whole] at hv
  exact hv hc

theorem accepted (H : Hybrid.Budget d p q) (hr : 41 ≤ p)
    {m a : ℕ} (hm : m ≤ os.length) (ha : a ≤ m) (hs : Accept.passes n d a (left m os))
    (hc : fits t d bits rows os p q m a) :
    (F) os ≤ os.length * (1/2^40) := by
  refine splice t d bits rows os p q H hr hm ha ?_ hc
  simpa only [mul_one_div] using Accept.passes_sound bits rows t _ hs

theorem all (H : Hybrid.Budget d p q) (hr : 41 ≤ p)
    (hc : score t d bits rows T [] p q 41 os ≤ os.length * (1/2^39)) :
    (F) os ≤ os.length * (1/2^40) := by
  have hu := check t d bits rows [] p q 41 os H hr
  have hv : (F) [] = 0 := Rooted.base bits t d rows
  rw [List.append_nil,hv,zero_add] at hu
  linarith only [hu,hc]
end Circuit.Visits
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
