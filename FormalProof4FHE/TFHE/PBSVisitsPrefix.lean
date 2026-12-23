module
public import FormalProof4FHE.TFHE.PBSVisitsSplice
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

/-- Any verified credit for a linked prefix. This proposition
involves only exact arithmetic on the proposed parameters. -/
def verified (m a : ℕ) := a ≤ m ∧ ∃ k, Priority.fits Compensated.at69 k 5050 m (a/2^40)

theorem drop_linked (hl : Fiber.linked os) (m : ℕ) : Fiber.linked (os.drop m) := by
  induction m generalizing os with
  | zero => exact hl
  | succ i ih =>
    cases os with
    | nil => exact hl
    | cons o l => exact ih l hl.2

theorem apply_prefix (hd : 42 ≤ d) (hu : d ≤ 69) (hl : Fiber.linked os)
    {m a : ℕ} (hp : verified m a) :
    (F) (left m os) ≤ a * (1/2^40) := by
  obtain ⟨_,k,hk⟩ := hp
  refine (measureReal_mono (Margin.shrink bits t hd hu _)).trans ?_
  have hm : (left m os).length ≤ m := by rw [left,List.length_drop];omega
  have he := Priority.certified Compensated.at69 bits rows t hk (left m os)
    (drop_linked os hl _) hm
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat] at he
  rwa [mul_one_div]

def enough :=
  5239 < os.length → ∃ m a, m ≤ os.length ∧ verified m a ∧ fits t d bits rows os p q m a

theorem linked (H : Hybrid.Budget d p q) (hr : 41 ≤ p) (hu : d ≤ 69)
    (hl : Fiber.linked os) (hc : enough t d bits rows os p q) :
    (F) os ≤ os.length * (1/2^40) := by
  by_cases hs : os.length ≤ 5239
  · exact (measureReal_mono (Margin.shrink bits t H.low (by omega : d ≤ 83) _)).trans
      (Priority.per83 bits rows t _ hl hs)
  obtain ⟨m,a,hm,hp,hv⟩ := hc (lt_of_not_ge hs)
  exact splice t d bits rows os p q H hr hm hp.1 (apply_prefix t d bits rows os H.low hu hl hp) hv
end Circuit.Visits
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
