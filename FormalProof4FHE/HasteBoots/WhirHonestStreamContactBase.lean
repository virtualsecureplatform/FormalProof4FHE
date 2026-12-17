module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSplitSelection
import all FormalProof4FHE.HasteBoots.WhirHonestStreamSeparated

@[expose] public section
/-! Reserve half the error budget for selection of a false public PBS claim. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamContactBase
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirHonestAdaptivePlan (value cost result)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path member on_path)
open WhirLogSelection (Trace seen record chosen fixed)
open WhirAuxFinish (cell)
open WhirPreludeCases (logs tape)
open WhirHonestStreamDomain (name)
open WhirSharedMachine (shared)
open scoped Classical
noncomputable section

open WhirHonestStreamSplitRequest (check falseClaim forged allPaths)
open WhirHonestStreamSplitPool (failures possible weight)
open WhirHonestStreamDesign (Request audit)
open WhirHonestStreamSplitBias (selects probability)
open WhirSelectionBias (force force_measurable)

open WhirHonestStreamEightyPublic (correct binding)
open WhirHonestStreamEightyGame (rows verify)

theorem canonical (x : WhirPbsRelation.Claim) (h : x.output = WhirPbsRelation.result x) :
    WhirHonestStreamTruth.canonical x := by
  let _ := x.nz
  unfold WhirHonestStreamTruth.canonical
  rw [h]
  exact CanonicalPBS.makeTrace_valid _ _ _ _ _ _

theorem fixedRisk (r : Request) : law (falseClaim r) ≤ 1 / 2^81 := by
  refine (measure_mono ?_).trans (WhirHonestStreamSeparated.wrong r)
  rintro w ⟨bad,h⟩
  obtain ⟨u,hit⟩ := Option.ne_none_iff_exists'.mp h
  have yes : value (audit r) w = some u := by
    unfold check verify at hit
    split at hit
    · exact hit
    · cases hit
  refine ⟨u,yes,?_⟩
  unfold WhirHonestSelectedVerifier.incorrect
  rw [binding r w u yes]
  exact fun eq => bad ⟨eq,canonical _ eq⟩

def losing (r : Request) := failures (fun _ : Unit => check r) (fun _ => falseClaim r) ()

def mass (s : Finset Trace) := ∑ t ∈ s, law (cell t)

theorem exactMass (r : Request) : mass (losing r) = law (falseClaim r) := by
  simpa only [Set.univ_inter,mass,losing] using (WhirHonestStreamSplitPool.splitLoss
    (fun _ : Unit => check r) (fun _ => falseClaim r)
    (fun _ => WhirHonestStreamSplitRequest.stable r) Set.univ ()).symm

theorem reserve (r : Request) : mass (losing r) ≤ 1 / 2^81 :=
  (exactMass r).le.trans (fixedRisk r)

theorem mono {a b : Finset Trace} (sub : a ⊆ b) : mass a ≤ mass b :=
  Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => zero_le)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamContactBase
