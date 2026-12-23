module
public import FormalProof4FHE.TFHE.PBSOrderBandBatch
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
variable (cs : Fin n → Cipher) (q : Tuple n)

def remains := ¬stop cs ∧ ¬ParityWalk.lost cs ∧ LevelSix.heavy cs

theorem found_of (hd : 7 ≤ d) (hi : d ≤ 16) (hr : q ∈ Harmonic.residual (requests cs))
    (hg : Quarter.grid d q) (hp : passes q (share d q)) : found cs := by
  refine ⟨⟨d-7,by omega⟩,?_⟩
  change bought cs (7+(d-7))
  rw [Nat.add_sub_of_le hd]
  let b := fun i => Quarter.index d (q i)
  have he : spell d b = q := funext fun i => recover _ (hg i)
  exact ⟨b,by simpa only [he] using hp,by rwa [he]⟩

/-- This applies to every nonzero relation on the record, including
linear combinations other than those left in the price sum. -/
theorem escape (h : remains cs) (hd : 7 ≤ d) (hi : d ≤ 16)
    (hr : q ∈ Harmonic.residual (requests cs)) (hg : Quarter.grid d q) :
    ¬ passes q (share d q) :=
  fun he => h.1 (.inr (found_of cs q hd hi hr hg he))

theorem required (h : remains cs) (hd : 7 ≤ d) (hi : d ≤ 16)
    (hr : q ∈ Harmonic.residual (requests cs)) (hg : Quarter.grid d q)
    (I : Finset ℕ) (hn : I.Nonempty) (hf : OrderMix.full (List.ofFn q).tail I) :
    2^(4689*I.card) < (TwoWeights.scale tuned q)^2 * factor n d * 2^56 :=
  lt_of_not_ge fun he => escape cs q h hd hi hr hg
    (from_layers q I hn hf (enough d q I.card he))

theorem sixtyFour (h : remains cs) (hn : n ≤ 5517)
    (hr : q ∈ Harmonic.residual (requests cs))
    (hg : Quarter.grid 6 q) (hu : ¬ Quarter.grid 5 q) :
    MixedCount.useful q ∧ 2^4950 ≤ TwoWeights.scale tuned q := by
  have hx : MixedCount.useful q := by
    by_contra hu'
    obtain ⟨b,hb,hc⟩ := LevelSix.uniform q hg (LevelSix.active q cs hn h.2.1 hr hg hu)
    obtain ⟨w,hw⟩ := LevelSix.relative q b hb hg
    have ht := LevelSix.doubled q cs hr hg hu
    apply h.1
    rcases LevelSix.not_useful q b w hu' hb hc hw with hs|hs
    · exact .inl (.inr (.inr ⟨LevelSix.twice q,hs,ht⟩))
    exact .inl (.inl (.inr (.inr (.inr ⟨LevelSix.twice q,hs,ht⟩))))
  exact ⟨hx,le_of_not_gt fun he => h.1
    (.inl (.inr (.inl ⟨q,LevelSix.listed q hx hg he,hr⟩)))⟩
end Circuit.OrderBand
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
