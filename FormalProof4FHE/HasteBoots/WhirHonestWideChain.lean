module
public import FormalProof4FHE.HasteBoots.WhirHonestWideChecks
import all FormalProof4FHE.HasteBoots.WhirHonestAdaptiveExtraction

@[expose] public section
/-! Keep the number of joint commands symbolic through adaptive WHIR extraction. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWideChain
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGroundQueries (answer)
open WhirHonestJointPlan (Setup joined)
open WhirHonestJointOod (fixed)
open WhirHonestJointChain (linked link)
open WhirHonestNonceScope (Guarded trials)
open WhirRepresentative (Geometry)
open WhirHonestWideChecks (recovery folds lost recover points fold compatible)
open WhirHonestAdaptiveExtraction (extract detailed)
noncomputable section

def overhead (q : ℕ) := ((recovery q + WhirCausalOod.loss q) + folds q) + WhirCausalSafety.loss q
def price (q g : ℕ) := overhead q + WhirHonestAdaptiveRounds.price q g

variable {n m k g : ℕ} [NeZero k] {X : Type} (pre : OracleProgram.Program X)
    (choose : X → Setup n m k g) (pr ctx : Digest) (q : ℕ) (z : Geometry g)

theorem machine (guarded : Guarded pre) :
    ∃ e : Set World, law e ≤ price q g ∧ ∀ w ∉ e,
      let v := joined pre (fixed choose z) pr ctx q (answer pre w)
      WhirCausalTrace.Ready pr v.pub z q v.fuel v.init w ∧ linked v w := by
  let pick := joined pre (fixed choose z) pr ctx q
  obtain ⟨o,so,ho⟩ := points pre choose pr ctx q z
  obtain ⟨f,sf,hf⟩ := fold pre choose pr ctx q z
  obtain ⟨b,sb,hb⟩ := WhirHonestAdaptiveSafety.machine pre (fixed choose z) pr ctx q guarded
  obtain ⟨e,se,he⟩ := WhirHonestAdaptiveRounds.machine pre pick (trials guarded) q
  have a := (measure_union_le _ _).trans (add_le_add (recover pre choose pr ctx q z) so)
  have c := (measure_union_le _ _).trans (add_le_add a sf)
  have d := (measure_union_le _ _).trans (add_le_add c sb)
  refine ⟨(((lost pre choose pr ctx q z ∪ o) ∪ f) ∪ b) ∪ e,
    (measure_union_le _ _).trans (add_le_add d se),?_⟩
  intro w out v
  simp only [Set.mem_union,not_or] at out
  obtain ⟨⟨⟨⟨ok,no⟩,nf⟩,nb⟩,ne⟩ := out
  have ready := compatible pre choose pr ctx q z w ok
  have checked := he w ne ready (WhirCausalQueries.within_all v.pr v.pub v.z v.q v.fuel v.init w)
  have all := WhirHonestJointChecks.assemble v w ready checked (ho w no) (hf w nf ok)
  exact ⟨not_not.mp (fun h => ready (.inl h)),link _ w all (hb w nb ready)⟩

theorem direct (guarded : Guarded pre) :
    ∃ e : Set World, law e ≤ price q g ∧ ∀ w ∉ e, detailed pre choose pr ctx q z w := by
  obtain ⟨e,se,he⟩ := machine pre choose pr ctx q z guarded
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
end FormalProof4FHE.HasteBoots.WhirHonestWideChain
