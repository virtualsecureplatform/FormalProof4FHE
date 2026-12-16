module
public import FormalProof4FHE.HasteBoots.WhirHonestParentSafety

@[expose] public section
/-! Only the sumcheck loss is repeated for a fixed family of public functions.
A reference may supply different data at each parent. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestParentCover
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirForkPath (Public)
open WhirForkExecution (Check)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire)
open WhirRepresentative (Geometry)
open WhirHonestAdaptiveRounds (Plan reached)
open WhirHonestJointChain (safe linked link)
open WhirHonestJointChecks (complete)
open WhirHonestParentAgreement (Agree)
open WhirHonestJointPlan (Setup joined)
open WhirHonestJointOod (fixed)
open WhirGroundQueries (answer)
open scoped Classical
noncomputable section

abbrev Reference (n m k : ℕ) := Public n m k × ℕ

variable {n m k g : ℕ} [NeZero k] {X : Type} (pre : OracleProgram.Program X)
    (choose : X → Setup n m k g) (pr ctx : Digest) (q : ℕ) (z : Geometry g)
    (refs : Finset (Reference n m k))

def covered (v : Plan n m k g) (u : World) :=
  ∀ a p o tr, reached v u a p o tr →
    ∃ r ∈ refs, r.2 = v.fuel ∧ Agree v.pub r.1 a p

def refPlan (init : Check (Parent × Wire k)) (r : Reference n m k) : Plan n m k g :=
  ⟨pr,r.1,z,q,r.2,init⟩

theorem reuse (v : Plan n m k g) (u : World) (covered_run : covered refs v u)
    (ok : ∀ r ∈ refs, safe (refPlan v.pr v.q v.z v.init r) u) : safe v u := by
  intro a p o tr hit
  obtain ⟨r,mem,eq,agree⟩ := covered_run a p o tr hit
  have h := ok r mem
  have same : refPlan v.pr v.q v.z v.init r =
      (⟨v.pr,r.1,v.z,v.q,v.fuel,v.init⟩ : Plan n m k g) :=
    congrArg (fun f => (⟨v.pr,r.1,v.z,v.q,f,v.init⟩ : Plan n m k g)) eq
  rw [same] at h
  exact WhirHonestParentSafety.transfer v.pr v.pub r.1 v.z v.q v.fuel v.init a p agree hit h

private theorem union_bound {I : Type} (indices : Finset I) (valid : I → World → Prop)
    (h : ∀ i, ∃ exc : Set World, law exc ≤ 1 / 2^163 ∧ ∀ u ∉ exc, valid i u) :
    ∃ exc : Set World, law exc ≤ (indices.card : ENNReal) * (1 / 2^163) ∧
      ∀ u ∉ exc, ∀ i ∈ indices, valid i u := by
  choose e se he using h
  refine ⟨⋃ i ∈ indices, e i,(measure_biUnion_finset_le (μ := law) indices e).trans ?_,?_⟩
  · simpa only [Finset.sum_const,nsmul_eq_mul] using
      Finset.sum_le_sum (s := indices) (fun i _ => se i)
  exact fun u out i hi => he i u (fun h => out (Set.mem_iUnion₂.mpr ⟨i,hi,h⟩))

def selected (u : World) := joined pre (fixed choose z) pr ctx q (answer pre u)

theorem sumchecks (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ (refs.card : ENNReal) * (1 / 2^163) ∧
      ∀ u ∉ exc, let v := selected pre choose pr ctx q z u
        covered refs v u → safe v u := by
  let init := OracleProgram.bind pre fun x => (choose x).init
  obtain ⟨e,se,he⟩ := union_bound refs (fun r => safe (refPlan pr q z init r))
    (fun r => WhirHonestJointChain.fixed pr r.1 z q r.2 init hq)
  exact ⟨e,se,fun u out cov => reuse refs _ u cov (he u out)⟩

def price (q g n : ℕ) := WhirCausalQueries.cost q g + (n : ENNReal) * (1 / 2^163)

theorem machine (sep : WhirHonestNonceScope.Separated pre) (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ price q g refs.card ∧
      ∀ u ∉ exc, let v := selected pre choose pr ctx q z u
        covered refs v u → linked v u := by
  obtain ⟨e,se,he⟩ := WhirHonestJointChecks.machine pre choose pr ctx q z sep hq
  obtain ⟨b,sb,hb⟩ := sumchecks pre choose pr ctx q z refs hq
  refine ⟨e ∪ b,(measure_union_le _ _).trans (add_le_add se sb),?_⟩
  intro u outside v cov
  exact link _ u (he u (fun h => outside (.inl h))) (hb u (fun h => outside (.inr h)) cov)

end
end FormalProof4FHE.HasteBoots.WhirHonestParentCover
