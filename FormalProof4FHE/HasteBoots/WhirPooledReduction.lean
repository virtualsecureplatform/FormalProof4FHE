module
public import FormalProof4FHE.HasteBoots.WhirPooledChecks
public import FormalProof4FHE.HasteBoots.WhirPooledSeed
public import FormalProof4FHE.HasteBoots.WhirPooledExpected
public import FormalProof4FHE.HasteBoots.WhirHonestWorkTrials
public import FormalProof4FHE.HasteBoots.WhirHonestWorkRecovery
public import FormalProof4FHE.HasteBoots.WhirHonestWideChecks
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveExtraction

@[expose] public section
/-! Carry the expected command charge through the opening reduction. -/
namespace FormalProof4FHE.HasteBoots.WhirPooledReduction
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGroundQueries (answer)
open WhirHonestJointPlan (Setup joined)
open WhirHonestJointOod (fixed)
open WhirHonestJointChain (linked link)
open WhirHonestScalarScope (Fresh)
open WhirRepresentative (Geometry)
open WhirHonestWideChecks (lost compatible)
open WhirHonestAdaptiveExtraction (extract detailed)
noncomputable section

open WhirPooledChecks (points fold)
open WhirRepresentative (step)
open WhirCausalTrace (selectors)
open WhirPooledVolume (volume)
open WhirHonestWorkTrials (Within)
open WhirHonestJointPlan (program)
def recovery (q : ℕ) (v : ENNReal) :=
  (9 * WhirCacheAgreement.risk q + WhirCacheAgreement.risk q) + v * WhirPooledSeed.rate

def overhead (q : ℕ) (v : ENNReal) :=
  ((recovery q v + WhirPooledPoint.price q v) + WhirPooledChecks.price v) + WhirCausalSafety.loss q

variable {n m k g : ℕ} [NeZero k] {X : Type} (pre : OracleProgram.Program X)
    (choose : X → Setup n m k g) (pr ctx : Digest) (q : ℕ) (z : Geometry g)
    (D : World → ℕ) (md : Measurable D)
    (small : ∀ u, WhirHonestAdaptivePlan.cost (program pre (fixed choose z) pr ctx q) u ≤ D u)
theorem recover (hi : q ≤ 2^128 + 2^48) : law (lost pre choose pr ctx q z) ≤ recovery q (volume (step k) (program pre (fixed choose z) pr ctx q) q) := by
  let p := program pre (fixed choose z) pr ctx q
  let d := selectors pr (choose (answer pre (fun _ => 0))).pub
  obtain ⟨e,sz,ok⟩ := WhirKeyCache.simultaneous (step k) p q pr ctx d
  have col := (WhirFirstCache.collision (step k) p q).trans (WhirFirstCache.smaller q)
  refine (measure_union_le _ _).trans (add_le_add ?_ (WhirPooledSeed.bound p q hi))
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add sz col))
  intro w bad
  by_cases h : w ∈ e
  · exact .inl h
  · right
    by_contra clean
    exact bad ⟨fun x hx => WhirKeyCache.same pr ctx d (ok w h x hx),clean⟩

include md small

theorem machine (guarded : Fresh pre pr) (hi : q ≤ 2^128 + 2^48) :
    ∃ e : Set World, law e ≤ overhead q (volume (step k) (program pre (fixed choose z) pr ctx q) q) + WhirPooledTrial.mass law D * WhirPooledExpected.rate g ∧
      ∀ w ∉ e,
      let v := joined pre (fixed choose z) pr ctx q (answer pre w)
      WhirCausalTrace.Ready pr v.pub z q v.fuel v.init w ∧ linked v w := by
  obtain ⟨o,so,ho⟩ := points pre choose pr ctx q z
  obtain ⟨f,sf,hf⟩ := fold pre choose pr ctx q z
  obtain ⟨b,sb,hb⟩ := WhirHonestAdaptiveSafety.machine pre (fixed choose z) pr ctx q guarded
  obtain ⟨e,se,he⟩ := WhirPooledExpected.machine pre choose pr ctx q z D md small
  have a := (measure_union_le _ _).trans (add_le_add (recover pre choose pr ctx q z hi) so)
  have c := (measure_union_le _ _).trans (add_le_add a sf)
  have d := (measure_union_le _ _).trans (add_le_add c sb)
  refine ⟨(((lost pre choose pr ctx q z ∪ o) ∪ f) ∪ b) ∪ e,
    (measure_union_le _ _).trans (add_le_add d se),?_⟩
  intro w out v
  simp only [Set.mem_union,not_or] at out
  obtain ⟨⟨⟨⟨ok,no⟩,nf⟩,nb⟩,ne⟩ := out
  have ready := compatible pre choose pr ctx q z w ok
  have checked := he w ne ready
  have all := WhirHonestJointChecks.assemble v w ready checked (ho w no) (hf w nf ok)
  exact ⟨not_not.mp (fun h => ready (.inl h)),link _ w all (hb w nb ready)⟩

theorem direct (guarded : Fresh pre pr) (hi : q ≤ 2^128 + 2^48) :
    ∃ e : Set World, law e ≤ overhead q (volume (step k) (program pre (fixed choose z) pr ctx q) q) + WhirPooledTrial.mass law D * WhirPooledExpected.rate g ∧
      ∀ w ∉ e, detailed pre choose pr ctx q z w := by
  obtain ⟨e,se,he⟩ := machine pre choose pr ctx q z D md small guarded hi
  refine ⟨e,se,?_⟩
  intro w out a p o hit
  let v := joined pre (fixed choose z) pr ctx q (answer pre w)
  have logs := congrArg Prod.snd (WhirHonestJointPlan.execution pre (fixed choose z) pr ctx q w)
  obtain ⟨ready,ok⟩ := he w out
  have acc := (WhirHonestJointPlan.accepted pre (fixed choose z) pr ctx q w a p o).mpr hit
  obtain ⟨tr,reach,chain⟩ := ok a p o acc
  refine ⟨extract v w _ logs ready a p o tr reach chain,tr,reach,?_⟩
  rw [← WhirHonestJointPlan.cache pre (fixed choose z) pr ctx q w]
  exact chain

end
end FormalProof4FHE.HasteBoots.WhirPooledReduction
