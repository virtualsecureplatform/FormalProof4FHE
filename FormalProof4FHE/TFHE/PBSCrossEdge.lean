module
public import FormalProof4FHE.TFHE.PBSCrossDigit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cross
open Double Triple.Dormant Fiber Slide

variable {n : ℕ}
abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Column (n : ℕ) := Fin n → ℤ

def valAt (v : Column n) (e : Edge n) := -v e.1 - v e.2

def sampleBit (r : Fin 7) (v : Column n) (e : Edge n) := bit r (valAt v e)

def relation (s : Finset (Edge n)) (r : Fin 7) (v : Column n) :=
  ∑ e ∈ s, sampleBit r v e

def deltaAt (a : Fin n) (r : Fin 7) : Column n := fun i => if i = a then stride r else 0

theorem move (v : Column n) (e : Edge n) (a : Fin n) (r : Fin 7) :
    valAt (v + deltaAt a r) e = valAt v e -
      (if e.1 = a then stride r else 0) - (if e.2 = a then stride r else 0) := by
  simp only [valAt,Pi.add_apply,deltaAt]
  ring

theorem unchanged (j r : Fin 7) (h : j < r) (s : Finset (Edge n)) (v : Column n) (a : Fin n) :
    relation s j (v + deltaAt a r) = relation s j v := by
  unfold relation
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [sampleBit,move]
  split_ifs <;> simp only [sub_zero,lower j r h]

theorem absent (v : Column n) (e : Edge n) (a : Fin n) (r : Fin 7)
    (h₁ : e.1 ≠ a) (h₂ : e.2 ≠ a) :
    sampleBit r (v + deltaAt a r) e = sampleBit r v e := by
  simp [sampleBit,move,h₁,h₂]

theorem unordered (v : Column n) (a b : Fin n) (r : Fin 7) (e : Edge n) (he : e.1 ≤ e.2)
    (hab : a < b) (hne : e ≠ (a,b)) :
    sampleBit r v e + sampleBit r (v + deltaAt a r) e +
      sampleBit r (v + deltaAt b r) e + sampleBit r (v + deltaAt a r + deltaAt b r) e = 0 := by
  have hh : (e.1 ≠ a ∧ e.2 ≠ a) ∨ (e.1 ≠ b ∧ e.2 ≠ b) := by
    simp only [Ne,Prod.ext_iff] at hne
    omega
  have hx : ∀ x y : ZMod 2, x + x + y + y = 0 := by decide
  have hy : ∀ x y : ZMod 2, x + y + x + y = 0 := by decide
  rcases hh with ha|hb
  · rw [add_right_comm v,absent v e a r ha.1 ha.2,absent _ e a r ha.1 ha.2]
    exact hx _ _
  rw [absent v e b r hb.1 hb.2,absent _ e b r hb.1 hb.2]
  exact hy _ _

theorem mixed (v : Column n) (a b : Fin n) (r : Fin 7) (hab : a < b) :
    sampleBit r v (a,b) + sampleBit r (v + deltaAt a r) (a,b) +
      sampleBit r (v + deltaAt b r) (a,b) +
      sampleBit r (v + deltaAt a r + deltaAt b r) (a,b) = 1 := by
  simp only [sampleBit,move,hab.ne,hab.ne',↓reduceIte,sub_zero]
  rw [show valAt v (a,b) - stride r - stride r = valAt v (a,b) - 2*stride r by ring]
  have hh : ∀ x y z : ZMod 2, x+y+y+z = x+z := by decide
  rw [hh,flip]

end Circuit.Cross
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
