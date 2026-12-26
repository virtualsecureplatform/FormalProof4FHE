module
public import FormalProof4FHE.TFHE.PBSCascadeMissing
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Bundle
open Double Triple.Dormant Fiber
open Pivot (Site col)
abbrev bottom : Fin stock.ksRows := ⟨0,by decide⟩

/-- At the lowest row the three remaining digits form one interval.
For a selected site we need only the magnitude-two tag here. -/
def binary (d : ℤ) : ℕ := if d = -2 then 0 else 1

theorem bit_iff (x y : ℤ) (hx : -2 ≤ x ∧ x < 2) (hy : -2 ≤ y ∧ y < 2) :
    Parity.bit x ⟨1,by decide⟩ = Parity.bit y ⟨1,by decide⟩ ↔ binary x = binary y := by
  obtain ⟨_,_⟩ := hx
  obtain ⟨_,_⟩ := hy
  interval_cases x <;> interval_cases y <;> decide +kernel

def radix (r : Fin stock.ksRows) (p : Prop) [Decidable p] :=
  if r = bottom then (if p then 2 else 1) else Priority.labels p

def letter (r : Fin stock.ksRows) (p : Prop) [Decidable p] (d : ℤ) :=
  if r = bottom then (if p then binary d else 0) else Priority.letter p d

theorem letter_bound (r : Fin stock.ksRows) (p : Prop) [Decidable p] (d : ℤ)
    (h : -2 ≤ d ∧ d < 2) : letter r p d < radix r p := by
  by_cases hr : r = bottom
  · unfold letter radix binary
    split_ifs <;> omega
  simpa only [letter,radix,hr,ite_false] using Priority.letter_bound p d h

abbrev Choice (s : Finset Site) := ∀ j : Site, Fin (radix j.2 (j ∈ s))

def record (s : Finset Site) (x : Cipher) : Choice s :=
  fun j => ⟨letter _ _ (Direct.digit j.1 j.2 x),letter_bound _ _ _ (Five.digit_range _ _ _)⟩

theorem selected (r : Fin stock.ksRows) (p : Prop) [Decidable p] (hp : p)
    (x y : ℤ) (hx : -2 ≤ x ∧ x < 2) (hy : -2 ≤ y ∧ y < 2)
    (he : letter r p x = letter r p y) : binary x = binary y := by
  by_cases hr : r = bottom
  · simpa only [letter,hr,hp,ite_true] using he
  simp only [letter,hr,ite_false,Priority.letter,hp,ite_true] at he
  rw [show x = y by omega]
end Circuit.Bundle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
