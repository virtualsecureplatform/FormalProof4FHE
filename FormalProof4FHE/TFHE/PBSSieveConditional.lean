module
public import FormalProof4FHE.TFHE.PBSSieveForm
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sieve
open Double Triple.Dormant
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
variable {p q r : ℕ}
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "D" => Cone.distinct n os
local notation "U" => fun l => (List.length l:ℝ) * (1/2^40)

local notation "X" => gap bits t d rows os p q r
local notation "Y" => cost bits t d rows os p q 41

/-- Only programs with at least one uncovered instruction after their
last covered prefix enter the general circuit test. -/
def pending (n : ℕ) (l : List Op) := Hybrid.pending n l ∧ 0 < number n l

theorem contains (h : 0 < number n os) :
    ∃ l a, (a::l) <:+ os ∧ openGate n (a::l) := by
  induction os with
  | nil => exact (Nat.lt_irrefl _ h).elim
  | cons o os ih =>
    rw [number] at h
    split at h
    · exact (Nat.lt_irrefl _ h).elim
    next hc =>
      split at h
      · obtain ⟨l,a,hl,hg⟩ := ih h
        exact ⟨l,a,hl.trans (List.suffix_cons _ _),hg⟩
      next hk => exact ⟨os,o,List.suffix_refl _,hc,hk⟩

theorem long (h : pending n os) :
    2299 < os.length ∧ os.length < 2^40 ∧ (Fiber.linked os → 5176 < os.length) := by
  have hh := short os (n := n)
  have hl := h.2
  refine ⟨by omega,h.1.2.2.2.1,?_⟩
  intro hc
  refine lt_of_not_ge fun he => ?_
  cases os with
  | nil => exact (Nat.lt_irrefl _ hl).elim
  | cons o l =>
    rw [number,ite_eq_left (linked _ (n := n) hc he)] at hl
    exact (Nat.lt_irrefl _ hl).elim

def enough (p q r : ℕ) :=
  ∀ l, pending n l →
    gap bits t d rows l p q r ≤ number n l * (1/2^40 - 1/2^r)

def squared (p q : ℕ) :=
  ∀ l, pending n l →
    cost bits t d rows l p q 41 ≤ number n l * (1/2^41)

theorem certify (H : Hybrid.Budget d p q) (hp : 50 ≤ p) (hu : d ≤ 69) (hr : r ≤ p)
    (h : enough bits t d rows p q r) : Hybrid.goal t d bits rows := by
  apply Hybrid.reduce t d bits rows H.low (by omega)
  intro l hl
  by_cases he : number n l = 0
  · exact free bits t d rows l H hp hu he
  exact sufficient bits t d rows l H hp hu hr (h l ⟨hl,Nat.pos_of_ne_zero he⟩)

theorem square_test (H : Hybrid.Budget d p q) (hp : 50 ≤ p) (hu : d ≤ 69)
    (h : squared bits t d rows p q) : Hybrid.goal t d bits rows := by
  apply Hybrid.reduce t d bits rows H.low (by omega)
  intro l hl
  by_cases he : number n l = 0
  · exact free bits t d rows l H hp hu he
  exact small_gap bits t d rows l H hp hu (h l ⟨hl,Nat.pos_of_ne_zero he⟩)

theorem necessary (H : Hybrid.Budget d p q) (hr : r ≤ p) (h : Hybrid.goal t d bits rows) :
    X ≤ (D).length * (1/2^40) :=
  (gap_le bits t d rows os H hr).trans (h os)
end Circuit.Sieve
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
