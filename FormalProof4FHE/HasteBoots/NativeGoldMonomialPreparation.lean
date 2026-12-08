module
public import FormalProof4FHE.HasteBoots.NativeGoldMonomialTerminal
public import FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings
@[expose] public section

/-! Native monomial entry through its two derived-root NTT links. Original
coefficient objects and newly supplied evaluation roots remain distinct.
Proof counts precede the evaluation-root frame and NTT shape construction. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation
open NativeGoldMonomialWire (Proof Bound)
open NativeGoldPbsPublicInputs (Plan)
open NativeGoldBlockCode (Stored Tables)
open NativeBrakedownContext (Parameters)
open NativeSharedLookupParent (Oracle)
open NativePrefixCodec (Vector)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)

structure Context where
  tables : Tables
  parent : Transcript
  plan : Plan
  evaluations : Parameters Stored
  coefficients : Vector (Oracle Stored)
  proof : Proof
  zeroFuel : ℕ
  fieldFuel : ℕ
  workerFuel : ℕ
structure Start where
  bound : Bound
  evaluations : Vector (Oracle Stored)
  shape : NativeGoldNttRelationWire.Shape
  parent : Transcript
inductive Outcome where
  | bindingRejected
  | countsRejected (bound : Bound)
  | shapeUnavailable (bound : Bound)
  | prepared (start : Start)
def afterBinding (ctx : Context) (bound : Bound) : Outcome :=
  if NativeGoldMonomialWire.counts ctx.evaluations ctx.proof then
    let parent := NativeGoldMonomialWire.bindRoots bound.parent ctx.proof
    let evaluations := NativeGoldPbsParameters.publicSources ctx.evaluations ctx.proof.evaluations
    match NativeGoldNttRelationWire.construct ctx.tables ctx.evaluations ctx.plan.n with
    | none => .shapeUnavailable bound
    | some shape => .prepared ⟨bound,evaluations,shape,parent⟩
  else .countsRejected bound
def program (ctx : Context) : Program Outcome :=
  bind (NativeGoldMonomialWire.binding ctx.tables ctx.parent ctx.plan ctx.evaluations ctx.coefficients) (fun bound => match bound with
    | none => .pure .bindingRejected
    | some bound => .pure (afterBinding ctx bound))
def items (ctx : Context) (start : Start) : List NativeGoldPbsNttLoop.Item :=
  (ctx.coefficients.val.zip start.evaluations.val).zip ctx.proof.ntt.val
def nttProgram {Memory : Type} (ctx : Context) (start : Start) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) :=
  NativeGoldPbsNttLoop.loop ctx.tables start.shape ctx.fieldFuel choose ctx.workerFuel 0 (items ctx start) ⟨start.parent,memory,[]⟩

/-- Failing the proof counts returns immediately after binding. -/
theorem program_count_rejection (ctx : Context) (world : World) (bound : Bound)
    (boundAt : (run (NativeGoldMonomialWire.binding ctx.tables ctx.parent ctx.plan ctx.evaluations
      ctx.coefficients) world).run.1 = some bound)
    (rejected : NativeGoldMonomialWire.counts ctx.evaluations ctx.proof = false) :
    (run (program ctx) world).run =
      (.countsRejected bound,
        (run (NativeGoldMonomialWire.binding ctx.tables ctx.parent ctx.plan ctx.evaluations
          ctx.coefficients) world).run.2) := by
  simp only [program, OracleProgram.run_bind, ObservationReplay.run_bind, boundAt, afterBinding,
    rejected, Bool.false_eq_true, ite_false, run, CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- A successful count check and NTT shape construction pass the
ordered evaluation roots and the appended transcript to the NTT loop. -/
theorem program_count_pass (ctx : Context) (world : World) (bound : Bound)
    (shape : NativeGoldNttRelationWire.Shape)
    (boundAt : (run (NativeGoldMonomialWire.binding ctx.tables ctx.parent ctx.plan ctx.evaluations
      ctx.coefficients) world).run.1 = some bound)
    (passed : NativeGoldMonomialWire.counts ctx.evaluations ctx.proof = true)
    (shapeAt : NativeGoldNttRelationWire.construct ctx.tables ctx.evaluations ctx.plan.n = some shape) :
    let evaluations := NativeGoldPbsParameters.publicSources ctx.evaluations ctx.proof.evaluations
    let parent := NativeGoldMonomialWire.bindRoots bound.parent ctx.proof
    (run (program ctx) world).run =
      (.prepared ⟨bound, evaluations, shape, parent⟩,
        (run (NativeGoldMonomialWire.binding ctx.tables ctx.parent ctx.plan ctx.evaluations
          ctx.coefficients) world).run.2) ∧
    evaluations.val.map NativeSharedLookupParent.Oracle.root = ctx.proof.evaluations.val ∧
    evaluations.val.length = 2 := by
  have counts := NativeGoldMonomialWire.counts_spec ctx.evaluations ctx.proof passed
  refine ⟨?_, ?_, ?_⟩
  · simp only [program, OracleProgram.run_bind, ObservationReplay.run_bind, boundAt, afterBinding,
      passed, ite_true, shapeAt, run, CanonicalTranscriptSampler.run_pure, List.append_nil]
  · simp [NativeGoldPbsParameters.publicSources, List.map_map, Function.comp_def]
  · simpa only [NativeGoldPbsParameters.publicSources, List.length_map] using counts.1

theorem after_origin (ctx : Context) (bound : Bound) (start : Start) (computed : afterBinding ctx bound = .prepared start) :
    start.bound = bound ∧ NativeGoldMonomialWire.counts ctx.evaluations ctx.proof = true ∧
      NativeGoldNttRelationWire.construct ctx.tables ctx.evaluations ctx.plan.n = some start.shape ∧
      start.evaluations = NativeGoldPbsParameters.publicSources ctx.evaluations ctx.proof.evaluations ∧
      start.parent = NativeGoldMonomialWire.bindRoots bound.parent ctx.proof := by
  unfold afterBinding at computed
  split at computed
  · rename_i counted
    cases shapeAt : NativeGoldNttRelationWire.construct ctx.tables ctx.evaluations ctx.plan.n with
    | none => simp only [shapeAt] at computed; cases computed
    | some shape =>
        simp only [shapeAt] at computed
        cases Outcome.prepared.inj computed
        exact ⟨rfl,counted,rfl,rfl,rfl⟩
  · cases computed
theorem program_origin (ctx : Context) (world : World) (start : Start)
    (computed : (run (program ctx) world).run.1 = .prepared start) :
    (run (NativeGoldMonomialWire.binding ctx.tables ctx.parent ctx.plan ctx.evaluations ctx.coefficients) world).run.1 = some start.bound ∧
      NativeGoldMonomialWire.counts ctx.evaluations ctx.proof = true ∧
      NativeGoldNttRelationWire.construct ctx.tables ctx.evaluations ctx.plan.n = some start.shape ∧
      start.evaluations = NativeGoldPbsParameters.publicSources ctx.evaluations ctx.proof.evaluations ∧
      start.parent = NativeGoldMonomialWire.bindRoots start.bound.parent ctx.proof := by
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  cases boundAt : (run (NativeGoldMonomialWire.binding ctx.tables ctx.parent ctx.plan ctx.evaluations ctx.coefficients) world).run.1 with
  | none => simp only [boundAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some bound =>
      simp only [boundAt,run,CanonicalTranscriptSampler.run_pure] at computed
      have facts := after_origin ctx bound start computed
      exact ⟨congrArg some facts.1.symm,by simpa only [facts.1] using facts.2⟩
theorem initialized {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (start : Start) (progress : NativeGoldPbsNttLoop.Progress Memory)
    (prepared : (run (program ctx) world).run.1 = .prepared start)
    (computed : (run (nttProgram ctx start choose memory) world).run.1 = .done progress) :
    progress.receipts.length = 2 ∧
      progress.receipts.map NativeGoldPbsNttLoop.Receipt.call = ((items ctx start).zipIdx 0).map
        (fun entry => (⟨entry.2,entry.1.1.1,entry.1.1.2,entry.1.2⟩ : NativeGoldPbsNttLoop.Call)) ∧
      ∀ receipt ∈ progress.receipts, NativeGoldPbsNttLoop.Checked ctx.tables start.shape ctx.fieldFuel choose ctx.workerFuel world receipt := by
  have origin := program_origin ctx world start prepared
  have bound := NativeGoldMonomialWire.binding_origin ctx.tables ctx.parent ctx.plan ctx.evaluations ctx.coefficients world start.bound origin.1
  have counts := NativeGoldMonomialWire.counts_spec _ _ origin.2.1
  have coefficientCount : ctx.coefficients.val.length = 2 := by
    have valid := bound.2.1
    simp only [NativeGoldMonomialWire.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
    tauto
  have trace := NativeGoldPbsNttLoop.loop_trace ctx.tables start.shape ctx.fieldFuel choose ctx.workerFuel 0 (items ctx start) ⟨start.parent,memory,[]⟩ world
  have ordered := trace.done_calls progress computed
  refine ⟨?_,by simpa only [List.map_nil,List.nil_append] using ordered,?_⟩
  · have length := congrArg List.length ordered
    simpa only [items,List.length_map,List.length_append,List.length_nil,List.length_zipIdx,List.length_zip,
      origin.2.2.2.1,NativeGoldPbsParameters.publicSources,List.length_map,coefficientCount,counts.1,counts.2.1,Nat.min_self,Nat.zero_add] using length
  · intro receipt member
    rcases trace.receipts progress computed receipt member with impossible | checked
    · cases impossible
    · exact checked.1

end FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation
