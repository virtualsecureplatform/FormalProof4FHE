module
public import FormalProof4FHE.TFHE.PBSParityWalkNumbers
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.ParityWalk
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
variable {n : ℕ} (cs : Fin n → Cipher) (k : Tuple n) (I : Finset (Fin n))
set_option exponentiation.threshold 18000

/-- Both extremes are tested. The all-zero pattern is never a relation. -/
def edge (b : ℕ) :=
  ∃ I : Finset (Fin n), I.Nonempty ∧ pattern I ∈ Harmonic.residual (requests cs) ∧
    (I.card ≤ b ∨ n-I.card ≤ b)

theorem on_edge (b : ℕ) (h : Sparse.small cs b) : edge cs b := by
  obtain ⟨k,hk,hu⟩ := h
  obtain ⟨I,hs,hi,hp⟩ := reduce cs k hk
  exact ⟨I,hi,hp,.inl ((Finset.card_le_card hs).trans hu)⟩

theorem restrict (b : ℕ) (h : edge cs b) :
    Sparse.small cs 72 ∨ Letters.event cs (menu n b) := by
  obtain ⟨I,hi,hp,he⟩ := h
  rcases lt_or_ge I.card 11 with hl|hl
  · exact .inl ⟨_,hp,(congrArg Finset.card (support I)).trans_le (by omega)⟩
  exact .inr ⟨_,listed I b he hl,hp⟩

theorem inside (b : ℕ) (he : ¬edge cs b) (hi : I.Nonempty)
    (hp : pattern I ∈ Harmonic.residual (requests cs)) :
    b < I.card ∧ I.card + b < n := by
  have h : ¬(I.card ≤ b ∨ n-I.card ≤ b) := fun h => he ⟨_,hi,hp,h⟩
  omega

theorem distance (b : ℕ) (h : ¬edge cs b) (hk : k ∈ Harmonic.residual (requests cs)) :
    b < (Sparse.supp k).card := by
  obtain ⟨I,hs,hi,hp⟩ := reduce cs k hk
  exact (inside cs I b h hi hp).1.trans_le (Finset.card_le_card hs)

theorem empty (b : ℕ) (hn : n ≤ 2*b+1) (h : ¬edge cs b) :
    Harmonic.residual (requests cs) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun k hk => ?_
  obtain ⟨I,_,hi,hp⟩ := reduce cs k hk
  have hu := inside cs I b h hi hp
  omega
end Circuit.ParityWalk
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
