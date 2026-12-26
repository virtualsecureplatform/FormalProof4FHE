module
public import FormalProof4FHE.TFHE.PBSTwoWeightsBands
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.TwoWeights
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical
variable (w : Weight)
open Quarter (grid)
variable (cs : Fin n → Cipher) (q : Tuple n)
set_option exponentiation.threshold 18000

theorem bands (d : ℕ) :
    price w ((Finset.range d).biUnion (band w cs)) ≤ d * allowance w n := by
  induction d with
  | zero => simp [price]
  | succ d ih =>
    rw [Finset.range_add_one,Finset.biUnion_insert,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (plus w _ _).trans (add_le_add (band_cost w cs d) ih)

theorem complement : price w (Quarter.remainder (main w) cs) ≤ 17 * allowance w n := by
  refine le_trans (b := price w (paid w cs)) (mono w ?_) ?_
  · intro q hq
    obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hq
    exact of_not_not fun hh => hp (Finset.mem_filter.mpr ⟨hr,hh⟩)
  simpa only [paid,Nat.cast_ofNat] using bands w cs 17

def unpaid := main w cs ∩ RelationBands.unpaid cs
def heavy := RelationBands.threshold n < Quarter.price (unpaid w cs)

theorem inside (hq : q ∈ unpaid w cs) :
    q ∈ RelationBands.unpaid cs ∧
      ∀ d : ℕ, d ≤ 16 → Quarter.grid d q → scale w q < limit w cs d := by
  obtain ⟨hh,hp⟩ := Finset.mem_inter.mp hq
  obtain ⟨hr,he⟩ := Finset.mem_filter.mp hh
  refine ⟨hp,?_⟩
  intro d hd hg
  refine lt_of_not_ge fun hn => he ?_
  exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_range.mpr (by omega),
    Finset.mem_filter.mpr ⟨hr,hg,hn⟩⟩

theorem combined (h : ¬heavy w cs) :
    Quarter.price (main w cs) ≤ 18 * RelationBands.threshold n := by
  have hs : main w cs ⊆ RelationBands.paid cs ∪ unpaid w cs := by
    intro q hq
    refine Finset.mem_union.mpr (or_iff_not_imp_left.mpr fun he => ?_)
    exact Finset.mem_inter.mpr ⟨hq,Finset.mem_filter.mpr ⟨subset w cs hq,he⟩⟩
  refine le_trans (b := Quarter.price (RelationBands.paid cs ∪ unpaid w cs))
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => inv_nonneg.mpr (Quarter.scale_pos _).le))
    ((Quarter.plus _ _).trans ((add_le_add (RelationBands.paid_le cs) (le_of_not_gt h)).trans_eq ?_))
  ring
end Circuit.TwoWeights
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
