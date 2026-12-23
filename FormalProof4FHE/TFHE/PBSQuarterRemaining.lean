module
public import FormalProof4FHE.TFHE.PBSQuarterUnion
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Quarter
open Double Triple.Dormant Transcript Harmonic
variable {n : ℕ}
open scoped Classical


variable (cs : Fin n → Cipher) (p : ℕ) (k : Tuple n)
set_option exponentiation.threshold 18000

theorem remaining (hk : k ∈ remainder paid cs) :
    k ∈ Harmonic.residual (requests cs) ∧ ¬basic k ∧
      ∀ d : ℕ, d ≤ 16 → grid d k → scale k < limit d n := by
  obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hk
  refine ⟨hr,fun h => hp (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr,h⟩)),?_⟩
  intro d hd hg
  refine lt_of_not_ge fun hn => hp (Finset.mem_union_right _ ?_)
  exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_range.mpr (by omega),
    Finset.mem_filter.mpr ⟨hr,hg,hn⟩⟩

theorem full_bound (hk : k ∈ remainder paid cs) :
    scale k < 2^(16*(n-5145)+1000) :=
  (remaining cs k hk).2.2 16 le_rfl fun _ => one_dvd _

theorem weak_count (hk : k ∈ remainder paid cs) (hs : ¬Sparse.small cs 922) :
    923 ≤ (Sparse.supp k).card :=
  lt_of_not_ge (show ¬ (Sparse.supp k).card ≤ 922 from fun h =>
    hs ⟨k,(remaining cs k hk).1,h⟩)
end Circuit.Quarter
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
