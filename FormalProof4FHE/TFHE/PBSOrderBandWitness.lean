module
public import FormalProof4FHE.TFHE.PBSOrderBandSum
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.OrderBand
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open TwoWeights (tuned)
open LevelSix (fee rational)
variable {n d : ℕ}
set_option exponentiation.threshold 100000
set_option maxRecDepth 20000
open Letters (letter)
open ShuffleSum (fibres)

/-- The data for this sufficient test depend only on a proposed
relation. The request sequence enters when testing whether it vanishes. -/
def passes (q : Tuple n) (b : ℝ) :=
  ∃ (r M : ℕ) (V W : Fin r → Z), 0 < r ∧
    (List.ofFn V ++ List.ofFn W).Subperm (List.ofFn q).tail ∧
    fibres (letter ∘ V) M ∧ fibres (letter ∘ W) M ∧
    PhaseSum.cost (1/2^5415) (Fintype.card Z) r (M^2758) ≤ b

theorem from_layers (q : Tuple n) (I : Finset ℕ) (h : I.Nonempty)
    (hf : OrderMix.full (List.ofFn q).tail I) {b : ℝ}
    (hb : 1/2^(4689*I.card) ≤ b) : passes q b := by
  obtain ⟨U,V,hu,hv,hp⟩ := OrderMix.select _ _ hf
  obtain ⟨A,rfl⟩ := OrderMix.witness _ hu.1
  obtain ⟨B,rfl⟩ := OrderMix.witness _ hv.1
  exact ⟨_,_,A,B,Nat.mul_pos (by decide) (Finset.card_pos.mpr h),hp,
    OrderMix.bounded _ hu.2.2,OrderMix.bounded _ hv.2.2,(OrderMix.number I.card).trans hb⟩

/-- The weights only allocate a union bound. They introduce no law
on the actual switching table or on the signed digits. -/
def hit (cs : Fin n → Cipher) {A : Type} [Fintype A]
    (q : A → Tuple n) (w : A → ℝ) :=
  ∃ i, passes (q i) (w i) ∧ q i ∈ Harmonic.residual (requests cs)
end Circuit.OrderBand
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
