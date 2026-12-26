module
public import FormalProof4FHE.TFHE.PBSMixedKey
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mixed
open Triple.Dormant Circuit.Interior
open Merge (Frame)
variable (rows : RowLaws stock) (t : Twiddles) (z w : Frame) (i j : Bool)
local notation "μ" => Merge.keys rows

def risk (d : ℕ) := (μ).real {a | light a ∧ Interior.outside t z w i j d a}

theorem terminal (d : ℕ) :
    risk rows t z w i j d ≤ Address.bill d := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (Interior.terminal rows t z w i j d)
  exact fun _ h => h.2

theorem step (q : Dyadic.Rate) (n d l : ℕ) (hn : n ≤ 222) (hd : 42 ≤ d) (hl : 42 ≤ l) :
    risk rows t z w i j d ≤
      penalty q n d l + (penalty q n d l + risk rows t z w i j l) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (bound q n rows t z w z i d l hn hd hl) ((measureReal_union_le _ _).trans
      (add_le_add (bound q n rows t z w w j d l hn hd hl) (le_refl (risk rows t z w i j l))))))
  intro a h
  rcases Interior.cases t z w i j d l a h.2 with hu|hu|hu
  · exact Or.inl ⟨h.1,hu⟩
  · exact Or.inr (Or.inl ⟨h.1,hu⟩)
  exact Or.inr (Or.inr ⟨h.1,hu⟩)

theorem duplicate (q : Dyadic.Rate) (n d l : ℕ) (hn : n ≤ 222) (hd : 42 ≤ d) (hl : 42 ≤ l) :
    risk rows t z z i i d ≤ penalty q n d l + risk rows t z z i i l := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add (bound q n rows t z z z i d l hn hd hl) (le_refl (risk rows t z z i i l))))
  intro a h
  rcases Interior.cases t z z i i d l a h.2 with hu|hu|hu
  · exact Or.inl ⟨h.1,hu⟩
  · exact Or.inl ⟨h.1,hu⟩
  exact Or.inr ⟨h.1,hu⟩
end Circuit.Mixed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
