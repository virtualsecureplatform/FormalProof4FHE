module
public import FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs
public import FormalProof4FHE.HasteBoots.NativeGoldPbsNttLoop
public import FormalProof4FHE.HasteBoots.NativeGoldRelationTerminal
@[expose] public section

/-! Native canonical monomial binding and typed raw child proof. The actual
public plan, retained evaluation parameters and two original coefficient
objects determine the frame. Table generation/init/load remain backend calls.
No derived table, public-factor evaluation or transform certificate is input. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldMonomialWire
open NativeGoldPbsPublicInputs (Plan)
open NativeGoldBlockCode (Stored Tables)
open NativeBrakedownContext (Parameters)
open NativeSharedLookupParent (Oracle)
open NativePrefixCodec (Vector product vector usize)
open NativeUsizeMessage (Usize)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript)
open InputIndexedOracle (Input World)
open OracleProgram (Program bind run)

def variableCount (plan : Plan) (width : Usize) : Option Usize :=
  if NativeGoldPbsValidation.power width.val && decide (width.val ≤ plan.n.val) then
    NativeGoldPbsValidation.checked ((plan.n.val/width.val).log2+plan.paddedRounds.val.log2+1)
  else none
def table (tables : Tables) (n : Usize) : Option NativeGoldSolinas.Word :=
  if tables.generate n.val.log2 then
    if tables.initTable n.val.log2 then tables.load n.val.log2 else none
  else none
def planBytes (plan : Plan) : Option Input :=
  if fits : plan.rotations.length < 2^64 then
    some (NativeUsizeMessage.encode plan.n ++ ((vector usize).encode ⟨plan.rotations,fits⟩ ++ NativeUsizeMessage.encode plan.paddedRounds))
  else none
structure Proof where
  evaluations : Vector Digest
  ntt : Vector NativeGoldNttRelationWire.Proof
  product : NativeGoldPackedZeroWire.Instance
  values : NativeLookupRequestWire.Table
  openings : Vector NativeGoldPcsOpening.Opening
def counts (pp : Parameters Stored) (proof : Proof) : Bool :=
  decide (proof.evaluations.val.length = 2 ∧ proof.ntt.val.length = 2 ∧ proof.values.val.length = 2 ∧ proof.openings.val.length = 2) &&
    proof.values.val.all (fun row => decide (row.val.length = pp.width.val))
def productShape (pp : Parameters Stored) : NativeGoldPackedShape.Shape :=
  ⟨pp.numVariables,pp.width,3,
    ⟨[(1,⟨[0,1],by decide⟩),(NativeGoldArithmetic.neg 1,⟨[2],by decide⟩)],by decide⟩⟩
def bindRoots (parent : Transcript) (proof : Proof) : Transcript :=
  NativeTranscript.appendBytes parent (NativeTranscript.utf8 "public canonical monomial NTT roots")
    ((vector NativeByteCodec.digest).encode proof.evaluations)
/-- The monomial root message is a one-byte count followed by the
two 64-byte digests in proof order. -/
theorem bindRoots_two (parent : Transcript) (proof : Proof) (left right : Digest)
    (roots : proof.evaluations.val = [left, right]) :
    bindRoots parent proof =
      NativeTranscript.appendBytes parent (NativeTranscript.utf8 "public canonical monomial NTT roots")
        ([2] ++ List.ofFn left ++ List.ofFn right) := by
  simp [bindRoots, vector, roots, usize, NativeUsizeMessage.encode, NativeByteCodec.digest_encode]

def valid (pp : Parameters Stored) (coefficients : Vector (Oracle Stored)) (vars : Usize) : Bool :=
  decide (coefficients.val.length = 2 ∧ pp.numVariables = vars) && coefficients.val.all (fun source =>
    decide (source.parameters.width = pp.width ∧ source.parameters.numVariables = vars))
def append (parent : Transcript) (plan : Input) (root : NativeGoldSolinas.Word) (evaluation : Digest)
    (keys : Vector NativeCanonicalLookupWire.Source) : Transcript :=
  NativeTranscript.appendBytes parent (NativeTranscript.utf8 "packed canonical backend expected monomial product v1")
    (plan ++ (NativeFieldWire.gold (NativeGoldSolinas.raw root) ++ (List.ofFn evaluation ++
      (vector (product NativeByteCodec.digest NativeByteCodec.digest)).encode keys)))
structure Bound where
  variableCount : Usize
  plan : Input
  root : NativeGoldSolinas.Word
  evaluationContext : Digest
  keys : Vector NativeCanonicalLookupWire.Source
  parent : Transcript
def binding (tables : Tables) (parent : Transcript) (plan : Plan) (pp : Parameters Stored)
    (coefficients : Vector (Oracle Stored)) : Program (Option Bound) :=
  if coefficients.val.length ≠ 2 then .pure none else
    match variableCount plan pp.width with
    | none => .pure none
    | some vars => if valid pp coefficients vars then
        match table tables plan.n with
        | none => .pure none
        | some root => bind (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row coefficients.val) (fun keys => match keys with
            | none => .pure none
            | some keys => if fits : keys.length < 2^64 then
                bind (NativeBrakedownContext.context NativeGoldBlockCode.description.row pp) (fun evaluation => match evaluation with
                  | none => .pure none
                  | some evaluation => match planBytes plan with
                      | none => .pure none
                      | some bytes => .pure (some ⟨vars,bytes,root,evaluation,⟨keys,fits⟩,append parent bytes root evaluation ⟨keys,fits⟩⟩))
              else .pure none)
      else .pure none

theorem table_spec (tables : Tables) (n : Usize) (root : NativeGoldSolinas.Word) (computed : table tables n = some root) :
    tables.generate n.val.log2 = true ∧ tables.initTable n.val.log2 = true ∧ tables.load n.val.log2 = some root := by
  unfold table at computed
  split at computed
  · split at computed
    · exact ⟨‹tables.generate n.val.log2 = true›,‹tables.initTable n.val.log2 = true›,computed⟩
    · cases computed
  · cases computed
theorem counts_spec (pp : Parameters Stored) (proof : Proof) (computed : counts pp proof = true) :
    proof.evaluations.val.length = 2 ∧ proof.ntt.val.length = 2 ∧ proof.values.val.length = 2 ∧ proof.openings.val.length = 2 ∧
      ∀ row ∈ proof.values.val, row.val.length = pp.width.val := by
  simpa only [counts,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,and_assoc] using computed
/-- Once the value vector has length two, the monomial guard checks
both stored row widths in order. -/
theorem counts_two_rows (pp : Parameters Stored) (proof : Proof) :
    counts pp proof =
      match proof.values.val with
      | [left, right] => decide (proof.evaluations.val.length = 2 ∧ proof.ntt.val.length = 2 ∧
          proof.openings.val.length = 2 ∧ left.val.length = pp.width.val ∧ right.val.length = pp.width.val)
      | _ => false := by
  cases rows : proof.values.val with
  | nil => simp [counts, rows]
  | cons left tail =>
    cases tail with
    | nil => simp [counts, rows]
    | cons right tail =>
      cases tail with
      | nil => simp [counts, rows, Bool.and_assoc]
      | cons extra tail => simp [counts, rows]

theorem binding_origin (tables : Tables) (parent : Transcript) (plan : Plan) (pp : Parameters Stored)
    (coefficients : Vector (Oracle Stored)) (world : World) (out : Bound)
    (computed : (run (binding tables parent plan pp coefficients) world).run.1 = some out) :
    variableCount plan pp.width = some out.variableCount ∧ valid pp coefficients out.variableCount = true ∧ table tables plan.n = some out.root ∧
      (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row coefficients.val) world).run.1 = some out.keys.val ∧
      (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row pp) world).run.1 = some out.evaluationContext ∧
      planBytes plan = some out.plan ∧ out.parent = append parent out.plan out.root out.evaluationContext out.keys := by
  unfold binding at computed
  split at computed
  · cases computed
  · cases varsAt : variableCount plan pp.width with
    | none => simp only [varsAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
    | some vars =>
        simp only [varsAt] at computed
        split at computed
        · rename_i valid
          cases rootAt : table tables plan.n with
          | none => simp only [rootAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
          | some root =>
              simp only [rootAt,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
              cases keysAt : (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row coefficients.val) world).run.1 with
              | none => simp only [keysAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
              | some keys =>
                  simp only [keysAt] at computed
                  split at computed
                  · simp only [OracleProgram.run_bind,ObservationReplay.run_bind] at computed
                    cases evaluationAt : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row pp) world).run.1 with
                    | none => simp only [evaluationAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
                    | some evaluation =>
                        simp only [evaluationAt] at computed
                        cases planAt : planBytes plan with
                        | none => simp only [planAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
                        | some bytes =>
                            simp only [planAt,run,CanonicalTranscriptSampler.run_pure] at computed
                            cases Option.some.inj computed
                            exact ⟨rfl,valid,rfl,rfl,rfl,rfl,rfl⟩
                  · cases computed
        · cases computed

end FormalProof4FHE.HasteBoots.NativeGoldMonomialWire
