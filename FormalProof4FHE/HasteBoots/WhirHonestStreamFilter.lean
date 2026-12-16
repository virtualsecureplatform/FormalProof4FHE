module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamDensity
import all FormalProof4FHE.HasteBoots.WhirHonestStreamSeparated
import all FormalProof4FHE.HasteBoots.WhirHonestStreamDensity

@[expose] public section
/-! Soundness for the original routing program and a likelihood test on its existing log. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamFilter
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirHonestStreamInfluence (Audit select choices leads reachable chance peak factor joint)
open WhirHonestStreamDesign (Request audit)
open WhirHonestStreamVerdict (loss bad risk determined)
open WhirHonestStreamRouting (program)
open WhirHonestSelectedVerifier (incorrect)
open WhirAcceptTransfer (event)
open WhirHonestAdaptivePlan (value result)
open WhirLifetimeSearch (path)
open WhirSharedMachine (shared)
open WhirPreludeCases (logs tape)
open WhirLogSelection (Trace)
open WhirAuxFinish (cell)
open WhirHonestStreamDensity (transfer cost excess base)
open WhirLookupRegistration (monitor monitored)
open scoped Classical
noncomputable section

variable {X : Type} (p : Program X) (route : X → Request)

variable (keep : Audit → Trace → Prop)

def filtered : Audit :=
  OracleProgram.bind p fun x =>
    let q := audit (route x)
    monitor q fun t y => if keep q t then y else none

theorem sameLog (w : World) : path (filtered p route keep) w = path (program p route) w := by
  unfold path filtered program
  rw [OracleProgram.run_bind,OracleProgram.run_bind,ObservationReplay.run_bind,
    ObservationReplay.run_bind]
  simp only [monitored]

theorem decision (w : World) : value (filtered p route keep) w =
    if keep (select p route w) (path (select p route w) w) then value (program p route) w
    else none := by
  rw [filtered,result,program,result]
  unfold select value path
  simp only [monitored]

theorem risks (k : ENNReal) :
    law (event (filtered p route keep) incorrect) ≤ k * (1 / 2^81) + cost p route k keep ∧
    law (loss (filtered p route keep)) ≤ k * (1 / 2^78) + cost p route k keep := by
  constructor
  · refine (measure_mono ?_).trans (transfer p route k keep (fun q => event q incorrect)
      WhirHonestStreamSeparated.stable ?_ _ WhirHonestStreamSeparated.wrong)
    · rintro w ⟨f,h,b⟩
      change value (filtered p route keep) w = some f at h
      rw [decision,program,result] at h
      split at h
      · exact ⟨⟨f,h,b⟩,by assumption⟩
      · cases h
    · rintro r w ⟨f,h,_⟩
      exact Option.ne_none_iff_exists'.mpr ⟨f,h⟩
  · refine (measure_mono ?_).trans (transfer p route k keep loss determined ?_ _ risk)
    · rintro w ⟨f,h,b⟩
      rw [decision,program,result] at h
      split at h
      · exact ⟨⟨f,h,b⟩,by assumption⟩
      · cases h
    · rintro r w ⟨f,h,_⟩
      exact Option.ne_none_iff_exists'.mpr ⟨f,h⟩

variable (k : ENNReal)

def allowed (q : Audit) (t : Trace) := chance p route q t ≤ k * base p route q

def checked := filtered p route (allowed p route k)

private theorem free (q : Audit) : excess p route k (allowed p route k) q = 0 := by
  refine Finset.sum_eq_zero fun t _ => ?_
  split
  · rename_i h
    rw [tsub_eq_zero_of_le h,zero_mul]
  · rfl

theorem selected (r : Request) :
    law (leads p route (audit r) ∩ event (checked p route k) incorrect) ≤
      k * base p route (audit r) * (1 / 2^81) ∧
    law (leads p route (audit r) ∩ loss (checked p route k)) ≤
      k * base p route (audit r) * (1 / 2^78) := by
  have gate (w : World) (eq : w ∈ leads p route (audit r)) :
      value (checked p route k) w = if allowed p route k (audit r) (path (audit r) w)
        then value (audit r) w else none := by
    rw [checked,decision,program,result]
    change select p route w = audit r at eq
    change (if allowed p route k (select p route w) (path (select p route w) w)
      then value (select p route w) w else none) = _
    rw [eq]
  have aux := WhirHonestStreamDensity.localBound p route k (allowed p route k) (audit r)
  rw [free] at aux
  constructor
  · have h := aux _ (WhirHonestStreamSeparated.stable r) (by
      rintro w ⟨f,h,_⟩
      exact Option.ne_none_iff_exists'.mpr ⟨f,h⟩)
    rw [add_zero] at h
    refine (measure_mono ?_).trans (h.trans
      (mul_le_mul_of_nonneg_left (WhirHonestStreamSeparated.wrong r) zero_le))
    rintro w ⟨eq,f,hit,b⟩
    change value (checked p route k) w = some f at hit
    rw [gate w eq] at hit
    split at hit
    · exact ⟨eq,⟨f,hit,b⟩,by assumption⟩
    · cases hit
  · have h := aux _ (determined r) (by
      rintro w ⟨f,h,_⟩
      exact Option.ne_none_iff_exists'.mpr ⟨f,h⟩)
    rw [add_zero] at h
    refine (measure_mono ?_).trans (h.trans (mul_le_mul_of_nonneg_left (risk r) zero_le))
    rintro w ⟨eq,f,hit,b⟩
    rw [gate w eq] at hit
    split at hit
    · exact ⟨eq,⟨f,hit,b⟩,by assumption⟩
    · cases hit

theorem sound :
    law (event (checked p route k) incorrect) ≤ k * (1 / 2^81) ∧
    law (loss (checked p route k)) ≤ k * (1 / 2^78) := by
  have zero : cost p route k (allowed p route k) = 0 := by
    exact Finset.sum_eq_zero fun q _ => free p route k q
  simpa only [zero,add_zero,checked] using risks p route (allowed p route k) k

theorem unit :
    law (event (checked p route 1) incorrect) ≤ 1 / 2^81 ∧
    law (loss (checked p route 1)) ≤ 1 / 2^78 := by
  simpa using sound p route 1

def penalty := cost p route k (fun _ _ => True)

theorem original :
    law (event (program p route) incorrect) ≤ k * (1 / 2^81) + penalty p route k ∧
    law (loss (program p route)) ≤ k * (1 / 2^78) + penalty p route k := by
  let all : Audit → Trace → Prop := fun _ _ => True
  have eq (w : World) : value (filtered p route all) w = value (program p route) w := by
    rw [decision,ite_eq_left trivial]
  have a : event (filtered p route all) incorrect = event (program p route) incorrect := by
    ext w
    unfold value at eq
    simp only [event,eq]
  have b : loss (filtered p route all) = loss (program p route) := by
    ext w
    simp only [loss,eq]
  have h := risks p route all k
  rw [a,b] at h
  exact h

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamFilter
