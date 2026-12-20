module
public import FormalProof4FHE.TFHE.PBSTentPeel
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.FanIn
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Grouped (high low live turn)
open Padded (move_price)
variable {g e b r m : ℕ}

/-- With i vertices moved to the front, a group of d edges may
be eliminated provided the number of edges plus d is at most b-r*i. -/
def Rule (b r e m : ℕ) :=
  ∀ {ρ : Type} [Fintype ρ] [Nonempty ρ] (v : Exposure.Trace ρ) (s : Finset Op) (a i : ℕ),
    orderedEdges s → lastAt s a → Grouped.ready v s → 0 < (high s a).card →
    i ≤ m → s.card + (high s a).card + r*i ≤ b →
      Grouped.cost v s ≤ Grouped.cost v (low s a) + Padded.allowance e i (high s a).card

theorem quoted (d i : ℕ) (hd : 1 ≤ d) :
    d*(2^39/2^(40+e+11*i)) + 1/2^(e+11*i+1) ≤ Padded.allowance e i d := by
  have hn : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ha : (2:ℝ)^39/2^(40+e+11*i) = 1/2^(e+11*i+1) := by
    rw [div_eq_div_iff (by positivity) (by positivity),one_mul,←pow_add,
      show 39+(e+11*i+1) = 40+e+11*i by omega]
  rw [ha,Padded.allowance,pow_succ]
  field_simp
  linarith only [hn]

theorem from_tent (he : b+3*e ≤ 2119) : Rule b 33 e m := by
  intro ρ _ _ v s a i hs hl hv hd hi hk
  refine (Tent.peel v s a (40+e+11*i) (k := e+11*i+1) hs hl hv (by omega)).trans ?_
  exact add_le_add le_rfl (quoted _ _ hd)

def enough (g b r m : ℕ) := 2*(m+1)*g + (r+1)*m*m < m*(2*(b+1)+(r+1))

def room (g b r i : ℕ) (s : Finset Op) :=
  s.card ≤ g ∧ 2*(live s i).card + i*(2*(b+1)+(r+1)) ≤
    2*(i+1)*g + (r+1)*i*i

theorem initial (s : Finset Op) (h : s.card ≤ g) : room g b r 0 s := by
  refine ⟨h,?_⟩
  simpa [Grouped.live] using Nat.mul_le_mul_left 2 h

theorem stay (s : Finset Op) (a i : ℕ) (h : room g b r i s) : room g b r i (low s a) := by
  have hl : low s a ⊆ s := Finset.filter_subset _ _
  exact ⟨(Finset.card_le_card hl).trans h.1,
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Finset.card_le_card
      (Finset.filter_subset_filter _ hl))) le_rfl).trans h.2⟩

theorem proceed (s : Finset Op) (a i : ℕ) (h : room g b r i s)
    (hd : b < s.card + (high s a).card + r*i) :
    room g b r (i+1) (s.image (turn a)) := by
  refine ⟨Finset.card_image_le.trans h.1,?_⟩
  have hl := Grouped.leaving s a i
  obtain ⟨hs,hr⟩ := h
  linarith only [hs,hr,hl,hd]

theorem stop (s : Finset Op) (h : enough g b r m) (hs : room g b r m s) : False :=
  Nat.not_le_of_lt h ((Nat.le_add_left _ _).trans hs.2)
end Circuit.FanIn
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
