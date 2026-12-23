module
public import FormalProof4FHE.TFHE.PBSInteriorAverage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Interior
open Triple.Dormant Energy
open Merge (Frame Key)
variable (t : Twiddles) (z w : Frame) (i j : Bool)

/-- The input contract holds on both wires and the switch request
is active, but the address leaves the NAND window. -/
def outside (d : ℕ) (a : Key) :=
  ActiveKey (secret a.1) ∧
  Aggregate.close (secret a.1) d (Merge.result t a z) i ∧
  Aggregate.close (secret a.1) d (Merge.result t a w) j ∧
  active (combined t z w a) ∧
  ¬inWindow (secret a.1) t a.2.1 a.2.2.2 (.leaf (Merge.result t a z))
      (.leaf (Merge.result t a w)) i j a.2.2.1

theorem detected (d : ℕ) (a : Key) (h : outside t z w i j d a) :
    warning t z w d a := by
  refine ⟨h.2.2.2.1,?_⟩
  by_contra hn
  let S := withRing (secret a.1) a.2.1
  let x := combined t z w a
  let r := a.2.2.2
  let W := a.2.2.1
  have he := Native.gate_margin (d := d) .nand h.2.1 h.2.2.1
  rw [show Gate.nand.weight = 2 by rfl,Nat.cast_ofNat] at he
  exact h.2.2.2.2 (Address.window (addr S (keyErrors r) x W) (Native.phase S x) i j _
    he (Address.exact_terms S x W r) hn)

theorem cases (d l : ℕ) (a : Key) (h : outside t z w i j d a) :
    joint t z w z i d l a ∨ joint t z w w j d l a ∨ outside t z w i j l a := by
  by_cases hx : Aggregate.close (secret a.1) l (Merge.result t a z) i
  · by_cases hy : Aggregate.close (secret a.1) l (Merge.result t a w) j
    · exact Or.inr (Or.inr ⟨h.1,hx,hy,h.2.2.2⟩)
    exact Or.inr (Or.inl ⟨⟨h.1,h.2.2.1,hy⟩,detected t z w i j d a h⟩)
  exact Or.inl ⟨⟨h.1,h.2.1,hx⟩,detected t z w i j d a h⟩
end Circuit.Interior
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
