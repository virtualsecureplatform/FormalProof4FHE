module
public import FormalProof4FHE.TFHE.PBSMixedWitness
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mixed
open Triple.Dormant Circuit.Interior
variable (rows : RowLaws stock) (t : Twiddles) (i j : Bool) {d e : ℕ}
local notation "μ" => Merge.keys rows

theorem pair_bound (h : witness d e) :
    (𝔼 p, (μ).real (Set.ofPred (Paired.reject t i j d p))) ≤ 1/2^e := by
  obtain ⟨q,n,hn,hb⟩ := h
  exact (pair_reference rows t i j d q n hn).trans hb

theorem self_bound (h : witness d e) :
    (𝔼 z, (μ).real (Set.ofPred (Paired.reject t i i d (z,z)))) ≤ 1/2^e := by
  obtain ⟨q,n,hn,hb⟩ := h
  exact (self_reference rows t i d q n hn).trans hb

theorem uniform42 :
    (𝔼 p, (μ).real (Set.ofPred (Paired.reject t i j 42 p))) ≤ 1/2^197 :=
  pair_bound rows t i j at42

theorem repeated42 :
    (𝔼 z, (μ).real (Set.ofPred (Paired.reject t i i 42 (z,z)))) ≤ 1/2^197 :=
  self_bound rows t i at42
end Circuit.Mixed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
