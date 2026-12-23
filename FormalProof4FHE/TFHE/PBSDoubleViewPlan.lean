module
public import FormalProof4FHE.TFHE.PBSDoubleViewPeel
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.DoubleView
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {b e m g : ℕ}

theorem rule (he : b+4*e ≤ 2472) : FanIn.Rule b 44 e m := by
  intro ρ _ _ v s a i hs hl hv hd hi hk
  refine (peel v s a (40+e+11*i) (k := e+11*i+1) hs hl hv (by omega)).trans ?_
  exact add_le_add le_rfl (FanIn.quoted _ _ hd)

theorem plan : Rooted.Plan 4 2471 :=
  fun g _ h => ⟨g+1,44,0,le_rfl,rule (by omega)⟩

def fits (g e m : ℕ) : Bool :=
  decide (4*e ≤ 2472) && decide (2*(m+1)*g + 45*m*m < m*(2*(2472-4*e+1)+45))

theorem supply (h : fits g e m) (s : Finset Op) (hs : orderedEdges s) (hg : s.card ≤ g) :
    Padded.budget s (s.card * (1/2^e)) := by
  rw [fits,Bool.and_eq_true] at h
  have he := of_decide_eq_true h.1
  have hx := of_decide_eq_true h.2
  intro ρ _ _ v hv
  exact FanIn.price (g := g) s (rule (e := e) (m := m) (b := 2472-4*e) (by omega))
    hx hs hg v hv
end Circuit.DoubleView
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
