module
public import FormalProof4FHE.TFHE.PBSParityWalkStock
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

theorem separated (h : ¬lost cs) (v : Z) (hk : k ∈ Harmonic.residual (requests cs))
    (hv : (fun i => v*k i) ≠ 0) :
    cutoff n < (Sparse.supp (fun i => v*k i)).card := by
  refine distance cs _ _ (not_or.mp h).2 ?_
  apply (Harmonic.mem _ _).mpr
  refine ⟨hv,fun d => ?_⟩
  have hh := ((Harmonic.mem _ _).mp hk).2 d
  simpa only [Harmonic.dot,Finset.mul_sum,←mul_assoc,mul_zero] using congrArg (fun a => v*a) hh

theorem balanced (h : ¬lost cs) (hk : k ∈ Harmonic.residual (requests cs)) (v : Z)
    (hi : I.Nonempty) (hv : ∀ i, v*k i = pattern I i) :
    cutoff n < I.card ∧ I.card + cutoff n < n :=
  inside cs I _ (not_or.mp h).2 hi (scale cs k I hk hi v hv)

theorem good (hn : n ≤ 5517) (h : ¬lost cs) : RelationBands.good cs := by
  refine ⟨(not_or.mp h).1,?_⟩
  rintro ⟨q,hq,hc⟩
  have hh := distance cs q _ (not_or.mp h).2 hq
  rw [show cutoff n = 1490 by simp [cutoff,hn]] at hh
  omega

theorem dense (hn : n ≤ 5517) (h : ¬lost cs) (hk : k ∈ RelationBands.unpaid cs) :
    1491 ≤ (Eighth.activeSet k).card := by
  have he : Sparse.supp (fun j => 4*k j) = Eighth.activeSet k := by
    ext j
    have hh : 4*k j = k j+k j+(k j+k j) := by ring
    rw [Eighth.activeSet,Sparse.supp,Finset.mem_filter,Finset.mem_filter,ne_eq,Quarter.low,hh]
  rw [←he]
  have hv := Eighth.scale_four cs k (RelationBands.remaining cs k hk).1
    (RelationBands.higher cs k (good cs hn h) hn hk)
  have hh := distance cs _ _ (not_or.mp h).2 hv
  rwa [show cutoff n = 1490 by simp [cutoff,hn]] at hh
end Circuit.ParityWalk
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
