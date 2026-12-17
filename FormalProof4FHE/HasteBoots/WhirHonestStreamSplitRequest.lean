module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSplitBias

@[expose] public section
/-! Allow adaptive choice of every field in the checked request, including the claim. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSplitRequest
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

open WhirHonestStreamSplitPool (possible group weight failures reference original)
open WhirHonestStreamSplitLaw (budget paths price)
open WhirHonestStreamSplitForce (partialTape)
open WhirSelectionBias (force force_measurable)

open WhirHonestStreamDesign (Request)
open WhirHonestStreamEightyGame (verify submit)
open WhirHonestStreamEightyPublic (correct)
open WhirHonestStreamSplitBias (extra selects neutral)
open WhirHonestStreamSplitMass (overlap)

def check (r : Request) := verify r.table r.advice r.layout
  (fun _ : Unit => r.fields) (fun _ => r.install) ()

def falseClaim (r : Request) : Set World := {w |
  ¬ correct r.table ∧ value (check r) w ≠ none}

theorem stable (r : Request) (w v : World) (eq : path (check r) w = path (check r) v) :
    w ∈ falseClaim r → v ∈ falseClaim r := by
  rintro ⟨no,hit⟩
  have same := congrArg (chosen (check r)) eq
  rw [WhirLifetimeSearch.value,WhirLifetimeSearch.value] at same
  exact ⟨no,fun h => hit (same.trans h)⟩

theorem fixedRisk (r : Request) : law (falseClaim r) ≤ 1 / 2^80 := by
  let p : Program Unit := .pure ()
  let f := fun _ : Unit => r.fields
  let i := fun _ : Unit => r.install
  by_cases h : correct r.table
  · have e : falseClaim r = ∅ := Set.not_nonempty_iff_eq_empty.mp fun ⟨_,no,_⟩ => no h
    rw [e,measure_empty]
    exact zero_le
  refine (measure_mono ?_).trans (WhirHonestStreamSplitAudit.disjoint p r.table
    r.advice r.layout f i h)
  rintro w ⟨_,hit⟩
  refine ⟨Nat.zero_le _,?_,?_⟩
  · change (∅ ∩ seen (path (check r) w) : Finset Coordinate).card = 0
    rw [Finset.empty_inter,Finset.card_empty]
  · rw [submit,result]
    exact hit

def noneKept (_ : Input) : Prop := False
def allPaths (_ : Trace) : Prop := True

variable {X : Type} (p : Program X) (route : X → Request)

theorem baseline : budget noneKept p allPaths (falseClaim ∘ route) ≤ 1 / 2^80 := by
  apply WhirHonestStreamSplitLaw.average
  intro ref
  refine (measure_mono ?_).trans (fixedRisk (route (value p ref)))
  rintro w ⟨_,hit⟩
  have e : WhirHonestStreamSplitMass.mix noneKept ref w = ref := by
    funext c
    simp [WhirHonestStreamSplitMass.mix,noneKept]
  rw [e] at hit
  exact hit

def forged : Set World := {w | ¬ correct (route (value p w)).table ∧
    value (OracleProgram.bind p (check ∘ route)) w ≠ none}

theorem same : forged p route = {w | allPaths (path p w) ∧ w ∈ (falseClaim ∘ route) (value p w)} := by
  ext w
  simp only [forged,Set.mem_ofPred_eq,result,allPaths,true_and,falseClaim,Function.comp_apply]

theorem exactRisk : law (forged p route) = ∑ r ∈ possible p allPaths (check ∘ route) (falseClaim ∘ route),
    weight p allPaths (check ∘ route) (falseClaim ∘ route) force r * law (cell r) := by
  rw [same,original p allPaths (check ∘ route) (falseClaim ∘ route) (fun x => stable (route x))]

theorem residual :
    law (forged p route) ≤ 1 / 2^80 + extra noneKept p allPaths (check ∘ route) (falseClaim ∘ route) := by
  rw [same]
  exact (WhirHonestStreamSplitBias.bound noneKept p allPaths (check ∘ route)
    (falseClaim ∘ route) (fun x => stable (route x))).trans
    (add_le_add (baseline p route) le_rfl)

theorem unbiased (h : ∀ r ∈ possible p allPaths (check ∘ route) (falseClaim ∘ route), ∀ w,
    selects p allPaths (check ∘ route) (falseClaim ∘ route) r (force r w) →
    selects p allPaths (check ∘ route) (falseClaim ∘ route) r w) : law (forged p route) ≤ 1 / 2^80 := by
  have e := neutral noneKept p allPaths (check ∘ route) (falseClaim ∘ route) (by
    intro r hr w hit
    have eq : partialTape noneKept r w = w := by
      funext c
      simp [partialTape,WhirHonestStreamSplitMass.mix,noneKept]
    rw [eq]
    exact h r hr w hit)
  simpa only [e,add_zero] using residual p route

theorem fresh :
    law {w | w ∈ forged p route ∧ overlap noneKept (path p w) (path (check (route (value p w))) w) = 0} ≤
      1 / 2^80 := by
  have h := (WhirHonestStreamSplitReplay.transfer noneKept p allPaths (check ∘ route)
    (falseClaim ∘ route) (fun x => stable (route x)) 0).trans
    (mul_le_mul' le_rfl (baseline p route))
  rw [pow_zero,one_mul] at h
  refine (measure_mono ?_).trans h
  rintro w ⟨m,eq⟩
  rw [same] at m
  exact ⟨m.1,m.2,eq.le⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSplitRequest
