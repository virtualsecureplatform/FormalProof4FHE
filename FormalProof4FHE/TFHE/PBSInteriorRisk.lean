module
public import FormalProof4FHE.TFHE.PBSInteriorExit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Interior
open Triple.Dormant Energy
open Merge (Frame)
variable (rows : RowLaws stock) (t : Twiddles) (z w : Frame) (i j : Bool)
local notation "μ" => Merge.keys rows

def risk (d : ℕ) := (μ).real (Set.ofPred (outside t z w i j d))

theorem terminal (d : ℕ) :
    risk rows t z w i j d ≤ Address.bill d :=
  (measureReal_mono (fun a h => detected t z w i j d a h)
    (measure_ne_top _ _)).trans (unrestricted rows t z w d)

theorem step (d l : ℕ) (hd : 42 ≤ d) (hl : 42 ≤ l) :
    risk rows t z w i j d ≤
      penalty d l + (penalty d l + risk rows t z w i j l) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (bound rows t z w z i d l hd hl) ((measureReal_union_le _ _).trans
      (add_le_add (bound rows t z w w j d l hd hl) (le_refl (risk rows t z w i j l))))))
  exact fun a h => cases t z w i j d l a h

theorem duplicate (d l : ℕ) (hd : 42 ≤ d) (hl : 42 ≤ l) :
    risk rows t z z i i d ≤ penalty d l + risk rows t z z i i l := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (bound rows t z z z i d l hd hl) (le_refl (risk rows t z z i i l))))
  intro a h
  rcases cases t z z i i d l a h with h|h|h
  · exact Or.inl h
  · exact Or.inl h
  exact Or.inr h
end Circuit.Interior
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
