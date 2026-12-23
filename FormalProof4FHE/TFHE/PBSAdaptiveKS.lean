module
public import FormalProof4FHE.TFHE.PBSAdaptiveChild
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

variable (rows : RowLaws stock) (s : Setup stock) (t : Twiddles) (R : RingTape)
  (a b : Child) (reuse : Bool) (w : Draw3) {bits : ℕ} {q : ℚ}

def excess (q : ℚ) (r : RowWords) :=
  exceeds s (parent (withRing s R) t r a b reuse w) q r

/-- Switching errors can select among at most 2048² parent inputs
once the ring rows are fixed. No independence of those choices is used. -/
theorem ks_adaptive (ok : fits bits q (addressProxy stock) = true) :
    (rowDist rows).real (Set.ofPred (excess s t R a b reuse w q)) ≤ 2^22/2^(bits+1) := by
  rw [← (blend_law rows).hasLaw.measureReal_eq (p := excess s t R a b reuse w q)
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by positivity)
  intro r
  let A := fun z : PairIndex => {u | cells s t R r a b w u = z ∧ excess s t R a b reuse w q (blend r u)}
  have ht (z : PairIndex) : (rowDist rows).real (A z) ≤ 1/2^(bits+1) := by
    by_cases he : ∃ v, cells s t R r a b w v = z
    · obtain ⟨v,hv⟩ := he
      refine (measureReal_mono ?_).trans (ks_fixed rows s t
        (parent (withRing s R) t (blend r v) a b reuse w) r ok)
      rintro u ⟨hu,hb⟩
      unfold excess at hb
      rw [same_parent s t R r a b reuse w u v (hu.trans hv.symm)] at hb
      exact hb
    have hz : A z = ∅ := Set.eq_empty_of_forall_notMem fun u h => he ⟨u,h.1⟩
    rw [hz,measureReal_empty]
    positivity
  refine (measureReal_mono ?_).trans ((measureReal_iUnion_fintype_le A).trans
    ((Finset.sum_le_sum (fun z _ => ht z)).trans ?_))
  · intro u hu
    exact Set.mem_iUnion.mpr ⟨_,rfl,hu⟩
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  norm_num [div_eq_mul_inv]

variable (i j k l : Bool)

def ksEvent (q : ℚ) (v : Sample) :=
  let f := v.1.1
  excess (setup f) t v.1.2.1 (branch f v.2 false i j) (branch f v.2 true k l) reuse v.1.2.2 q v.2.1

theorem ks_bound (ok : fits bits q (addressProxy stock) = true) :
    (law rows).real (Set.ofPred (ksEvent t reuse i j k l q)) ≤ 2^22/2^(bits+1) := by
  change ((uniform Random).prod (noises rows)).real _ ≤ _
  apply Gates.average _ _ (by positivity)
  intro z
  have : IsProbabilityMeasure (pairNoise rows) := by unfold pairNoise; infer_instance
  have hs : MeasurePreserving Prod.swap
      (((pairNoise rows).prod (pairNoise rows)).prod (rowDist rows)) (noises rows) :=
    Measure.measurePreserving_swap
  rw [← hs.hasLaw.measureReal_eq (p := fun e => ksEvent t reuse i j k l q (z,e))
    ((Set.to_countable _).measurableSet)]
  apply Gates.average _ _ (by positivity)
  intro e
  let d : Errors3 := (fun _ => 0,e)
  exact ks_adaptive rows (setup z.1) t z.2.1 (branch z.1 d false i j)
    (branch z.1 d true k l) reuse z.2.2 ok
end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
