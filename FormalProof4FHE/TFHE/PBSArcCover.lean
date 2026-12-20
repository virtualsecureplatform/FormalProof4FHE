module
public import FormalProof4FHE.TFHE.PBSArcFrequent
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Arc
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Quarter (gain scale)
open Rotor (C point)
variable {n : ℕ}
set_option exponentiation.threshold 26000
open Letters (places)
open Rotor (rich times odd)
variable (q : Tuple n) (a : C) (v : Fin n → C)
variable (cs : Fin n → Cipher)

theorem split (hn : n ≤ 5517) (h : ¬ ParityWalk.lost cs) (hq : q ∈ RelationBands.unpaid cs)
    (hg : Quarter.grid 5 q) : q ∈ Sixteenth.menu n ∨ q ∈ menu n ∨ q ∈ rare n := by
  have he := ParityWalk.good cs hn h
  by_cases hu : Quarter.grid 4 q
  · exact .inl (Sixteenth.listed_mode cs q hn he hq hu)
  right
  by_cases hr : rich q
  · exact .inl (listed q hr hg (RelationBands.narrow cs q he.1 hn hq 5 (by decide) hg))
  obtain ⟨b,hb,hc⟩ := uniform q hg
    (active q cs hn h (RelationBands.remaining cs q hq).1 hg hu)
  obtain ⟨w,hw⟩ := relative q b hb hg
  right
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨(b,w),?_,funext fun j => (hw j).symm⟩,
    point b,not_low _ hb,hc⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,small q b w hr hb hc hw⟩⟩

def found :=
  Letters.event cs (Sixteenth.menu n) ∨ Letters.event cs (menu n) ∨ Letters.event cs (rare n)

def finer := (RelationBands.unpaid cs).filter fun b => ¬Quarter.grid 5 b
def heavy := RelationBands.threshold n < Quarter.price (finer cs)

theorem covered (hn : n ≤ 5517) (h : ¬ ParityWalk.lost cs)
    (ht : RelationBands.heavy cs) : found cs ∨ heavy cs := by
  refine or_iff_not_imp_left.mpr fun he => ?_
  have hh : finer cs = RelationBands.unpaid cs := by
    unfold finer
    apply Finset.filter_true_of_mem
    intro b hb hg
    have hr := (RelationBands.remaining cs b hb).1
    apply he
    rcases split b cs hn h hb hg with hu|hu|hu
    · exact .inl ⟨b,hu,hr⟩
    · exact .inr (.inl ⟨b,hu,hr⟩)
    exact .inr (.inr ⟨b,hu,hr⟩)
  rwa [heavy,hh]

theorem strictly_finer (hq : q ∈ finer cs) :
    (∃ j, ¬2048 ∣ (q j).val) ∧ q ∈ Harmonic.residual (requests cs) := by
  obtain ⟨hr,hh⟩ := Finset.mem_filter.mp hq
  exact ⟨not_forall.mp hh,(RelationBands.remaining cs q hr).1⟩
end Circuit.Arc
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
