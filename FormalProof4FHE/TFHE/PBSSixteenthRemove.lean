module
public import FormalProof4FHE.TFHE.PBSSixteenthRepeat
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sixteenth
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Quarter (low gain scale)
variable {n : ℕ}
set_option exponentiation.threshold 18000

variable (cs : Fin n → Cipher) (q : Tuple n)

theorem listed_mode (hn : n ≤ 5517) (h : RelationBands.good cs)
    (hq : q ∈ RelationBands.unpaid cs) (hg : Quarter.grid 4 q) :
    q ∈ menu n :=
  listed q (repeated q 4 le_rfl (RelationBands.active cs q h hn hq) hg) hg
    (RelationBands.narrow cs q h.1 hn hq 4 (by decide) hg)

def finer := (RelationBands.unpaid cs).filter fun q => ¬Quarter.grid 4 q

def heavy := RelationBands.threshold n < Quarter.price (finer cs)

theorem covered (hn : n ≤ 5517) (h : RelationBands.good cs) (hb : RelationBands.heavy cs) :
    Letters.event cs (menu n) ∨ RelationBands.good cs ∧ heavy cs := by
  refine or_iff_not_imp_left.mpr fun he => ⟨h,?_⟩
  have hh : finer cs = RelationBands.unpaid cs := by
    unfold finer
    apply Finset.filter_true_of_mem
    exact fun k hk hg => he ⟨k,listed_mode cs k hn h hk hg,(RelationBands.remaining cs k hk).1⟩
  rwa [heavy,hh]

theorem strictly_finer (hq : q ∈ finer cs) :
    (∃ j, ¬4096 ∣ (q j).val) ∧ q ∈ Harmonic.residual (requests cs) := by
  obtain ⟨hr,hh⟩ := Finset.mem_filter.mp hq
  exact ⟨not_forall.mp hh,(RelationBands.remaining cs q hr).1⟩
end Circuit.Sixteenth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
