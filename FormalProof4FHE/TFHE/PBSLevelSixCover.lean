module
public import FormalProof4FHE.TFHE.PBSLevelSixRecover
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSix
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open MixedCount (C point useful count pool odd)
open TwoWeights (tuned)
open Letters (places)
variable {n : ℕ}
set_option exponentiation.threshold 26000
variable (q : Tuple n) (a : C) (v : Fin n → C)
variable (cs : Fin n → Cipher)


def found := Letters.event cs (menu n) ∨ Letters.event cs (wide n)

def finer := (TwoWeights.unpaid tuned cs).filter fun b => ¬Quarter.grid 6 b
def heavy := RelationBands.threshold n < Quarter.price (finer cs)

theorem split (hn : n ≤ 5517) (h : ¬ ParityWalk.lost cs) (hq : q ∈ TwoWeights.unpaid tuned cs)
    (hg : Quarter.grid 6 q) : Arc.found cs ∨ found cs := by
  have he := ParityWalk.good cs hn h
  have hh := (TwoWeights.inside tuned cs q hq).1
  have hr := (RelationBands.remaining cs q hh).1
  by_cases hu : Quarter.grid 5 q
  · left
    rcases Arc.split q cs hn h hh hu with hx|hx|hx
    · exact .inl ⟨q,hx,hr⟩
    · exact .inr (.inl ⟨q,hx,hr⟩)
    exact .inr (.inr ⟨q,hx,hr⟩)
  by_cases hx : useful q
  · exact .inr (.inl ⟨q,listed q hx hg
      (TwoWeights.narrow cs q he.1 hn hq 6 (by decide) hg),hr⟩)
  obtain ⟨b,hb,hc⟩ := uniform q hg (active q cs hn h hr hg hu)
  obtain ⟨w,hw⟩ := relative q b hb hg
  have ht := doubled q cs hr hg hu
  rcases not_useful q b w hx hb hc hw with hs|hs
  · exact .inr (.inr ⟨twice q,hs,ht⟩)
  exact .inl (.inr (.inr ⟨twice q,hs,ht⟩))

theorem covered (hn : n ≤ 5517) (h : ¬ ParityWalk.lost cs)
    (ht : TwoWeights.heavy tuned cs) : (Arc.found cs ∨ found cs) ∨ heavy cs := by
  refine or_iff_not_imp_left.mpr fun he => ?_
  have hh : finer cs = TwoWeights.unpaid tuned cs := by
    unfold finer
    apply Finset.filter_true_of_mem
    exact fun b hb hg => he (split b cs hn h hb hg)
  rwa [heavy,hh]

theorem strictly_finer (hq : q ∈ finer cs) :
    (∃ j, ¬1024 ∣ (q j).val) ∧ q ∈ Harmonic.residual (requests cs) := by
  obtain ⟨hr,hh⟩ := Finset.mem_filter.mp hq
  exact ⟨not_forall.mp hh,(RelationBands.remaining cs q (TwoWeights.inside tuned cs q hr).1).1⟩
end Circuit.LevelSix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
