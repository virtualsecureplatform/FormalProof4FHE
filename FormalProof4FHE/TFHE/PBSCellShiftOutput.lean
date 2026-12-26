module
public import FormalProof4FHE.TFHE.PBSCellShiftCarry
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.CellShift
open Double Triple.Dormant Fiber
open Stride (coarse floor4)
open Signed (nudge mobile)
variable (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher)
    (os : List Op) (p : Op) (w : Sample) (u : Vector)

theorem mask_eq :
    (path s t w (request s t input w os p)).addr.mask = lift (seen s t input os p w) := by
  funext i
  exact (addr_val (withRing s w.1) (keyErrors w.2.2) (request s t input w os p) w.2.1
    (some i)).symm

theorem response (i : Index)
    (hj : cell (path s t w (request s t input w os p)) = i)
    (hm : Stride.Same (seen s t input os p w) u) :
    wires s t input (p::os) w 0 = Layer.output s t w.2.2 u i w.1 := by
  let a := path s t w (request s t input w os p)
  let b := refTrial s t w.2.2 u i
  have hc : cell a = cell b := hj.trans (pilot_cell s u i _ t rfl).symm
  have ha : angle a.addr = angle b.addr := by
    have h₁ : a.addr.mask = lift (seen s t input os p w) := mask_eq s t input os p w
    have h₂ : b.addr.mask = lift u := pilot_mask _ _ _ _
    funext i
    simp only [angle,h₁,h₂]
    exact hm i
  rw [response_eq,response_state]
  apply congrArg extractCipher
  refine state_congr w.1 a b rfl hc ?_
  intro i old z
  exact same_step s t w.2.2 a.addr b.addr ha (Eq.trans (show a.addr.key = s.key from rfl)
    (show s.key = b.addr.key from rfl)) i old z

/-- One offset, fixed before the vector average, determines a pair of
possible body cells for each vector. Retain the separate 2048 carry bin. -/
theorem alternatives (h : mobile s t input os p w) :
    let j := start s t input os p w
    let v := floor4 (seen s t input os p w) + u
    let y := nudge s t input os p w (coarse u)
    wires s t input (p::os) y 0 = Layer.output s t w.2.2 v (index s j v) w.1 ∨
    wires s t input (p::os) y 0 = Layer.output s t w.2.2 v (index s (j-1) v) w.1 := by
  intro j v y
  have he : seen s t input os p y = seen s t input os p w + floor4 u :=
    Signed.observe s t input os p w _ h
  have hm : Stride.Same (seen s t input os p y) v := he.symm ▸ Stride.aligned _ u
  have hh := mask_eq s t input os p y
  rw [he] at hh
  rcases choices s _ _ _ _ hh (body s t input os p w u h) with hc|hc
  · exact Or.inl (response s t input os p y v _ hc hm)
  exact Or.inr (response s t input os p y v _ hc hm)
end Circuit.CellShift
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
