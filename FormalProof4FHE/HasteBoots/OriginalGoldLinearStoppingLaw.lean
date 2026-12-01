module
public import FormalProof4FHE.HasteBoots.OriginalGoldLinearResidualFiber
public import FormalProof4FHE.HasteBoots.NativeGoldLinearFoldLaw
public import FormalProof4FHE.HasteBoots.EqualityCollectorInputCongruence
@[expose] public section

/-! The original stopping table supplies the fixed event for the actual
receipt-completed posterior. Original allocated widths are recovered from
the context cuts; no independent nonzero table or collector law is supplied. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open NativeGoldRadixProgram (Context Reached linearContext)
open NativeGoldRadixLayout (Spec)
open NativeGoldLinearPairFiber (Ready)
open NativeGoldLinearReaders (Reader)
open NativeGoldLinearReaderCuts (phase)
open NativeFields (Goldilocks goldilocksModulus)
open NativeRootMessage (Digest)
open InputIndexedOracle (World law)
open OracleProgram (Program run runPrefix)
open OracleSpec OracleComp MeasureTheory ProbabilityTheory
noncomputable section

theorem small (bundle : Bundle) (stage : Stage) : 2*(parameters bundle stage).width.val ≤ goldilocksModulus := by
  have bound := ClassicalGoldParameterBounds.stage_width bundle stage
  change 2*(parameters bundle stage).width.val ≤ 18446744069414584321
  omega

def rate (bundle : Bundle) (stage : Stage) : ENNReal :=
  (((2*(parameters bundle stage).width.val-1 : ℕ) : ENNReal)/Fintype.card Goldilocks)^(parameters bundle stage).width.val

def killed (bundle : Bundle) (stage : Stage) (remaining : ℕ) (field : NativeTranscript.FieldPhase)
    (table : MatrixFold.Cube (remaining+1) → Fin (parameters bundle stage).width.val → Goldilocks) (world : World) : Prop :=
  ∃ budget, (NativeFieldVectorLaw.values goldilocksModulus budget (parameters bundle stage).width.val field world).elim False
    (fun coefficients => MatrixFold.foldFirst (PackedSumcheckRound.challengePair
      (NativePackedInterpolation.nodes goldilocksModulus (small bundle stage)) coefficients) table = 0)

theorem conditional {A Memory : Type} (program : Program A) (bundle : Bundle) (stage : Stage) (ctx : Context)
    (world : World) (reached : Reached Memory) (layout : Spec ctx reached) (single : NativeGoldPcsProgram.Scheduler Memory) (dummy : Digest)
    (common : OriginalGoldLinearValues.Common bundle stage program dummy (linearContext ctx reached.assembly reached.relations)
      single world reached.linearWork reached.linear)
    (ready : Ready program bundle stage (linearContext ctx reached.assembly reached.relations) world reached.linearWork)
    (stop : OriginalGoldLinearFirstZero.Stop bundle stage ctx world reached layout program dummy single common)
    (index : Fin reached.linearWork.bound.first.parameters.numVariables.val)
    (reader : Reader reached.linearWork.bound.first.parameters.width ctx.runtime.fieldFuel world reached.linearWork.bound.parent
      reached.linearWork.compression (run program world).run.2 index.val)
    (first : ProgramFirstStreamRead.First program world (phase reader).pending.input) :
    (law[|{other | (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) world).run}])
      {other | killed bundle stage stop.remaining (phase reader) stop.table other} ≤ rate bundle stage := by
  have uniform := NativeFieldVectorLaw.eventual_le_uniform
    (ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay first.position program)) world
    NativeGoldColumnAuthentication.encoding (fun _ => 0) NativeMerkleShapeFamily.shape
    (NativeGoldLinearReaderLaw.samplerState (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) world).run.2)
    rfl goldilocksModulus (by decide +kernel) (parameters bundle stage).width.val (phase reader)
    (NativeGoldLinearPrefixFiber.fresh program _ world _ ready.1 index reader first)
    (fun coefficients => MatrixFold.foldFirst (PackedSumcheckRound.challengePair
      (NativePackedInterpolation.nodes goldilocksModulus (small bundle stage)) coefficients) stop.table = 0)
  exact uniform.trans (MatrixCompression.first_zero_bound (NativePackedInterpolation.nodes goldilocksModulus (small bundle stage)) stop.table stop.nonzero)

theorem actual {A Memory : Type} (program : Program A) (bundle : Bundle) (stage : Stage) (ctx : Context)
    (world : World) (reached : Reached Memory) (layout : Spec ctx reached) (single : NativeGoldPcsProgram.Scheduler Memory) (dummy : Digest)
    (common : OriginalGoldLinearValues.Common bundle stage program dummy (linearContext ctx reached.assembly reached.relations)
      single world reached.linearWork reached.linear)
    (ready : Ready program bundle stage (linearContext ctx reached.assembly reached.relations) world reached.linearWork)
    (stop : OriginalGoldLinearFirstZero.Stop bundle stage ctx world reached layout program dummy single common)
    (index : Fin reached.linearWork.bound.first.parameters.numVariables.val)
    (reader : Reader reached.linearWork.bound.first.parameters.width ctx.runtime.fieldFuel world reached.linearWork.bound.parent
      reached.linearWork.compression (run program world).run.2 index.val)
    (atStop : index.val = stop.index) : killed bundle stage stop.remaining (phase reader) stop.table world := by
  have width : reached.linearWork.bound.first.parameters.width.val = (parameters bundle stage).width.val :=
    congrArg (fun value : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored => value.width.val) ready.2.2.2.2.1
  have transferValues (n m : ℕ) (equal : n = m) :
      NativeFieldVectorLaw.values goldilocksModulus ctx.runtime.fieldFuel n (phase reader) world =
        some (fun i : Fin n => (reader.entry.1.state.values[i.val]?.getD 0 : Goldilocks)) →
      NativeFieldVectorLaw.values goldilocksModulus ctx.runtime.fieldFuel m (phase reader) world =
        some (fun i : Fin m => (reader.entry.1.state.values[i.val]?.getD 0 : Goldilocks)) := by
    cases equal
    exact id
  have values := transferValues _ _ width (NativeGoldLinearReaderLaw.values reader)
  have nativeSmall : 2*reached.linearWork.bound.first.parameters.width.val ≤ goldilocksModulus := by rw [width]; exact small bundle stage
  have semantic := NativeGoldLinearReaderMeaning.pair_value reader nativeSmall
  rw [NativeGoldLinearReaderMeaning.words_value] at semantic
  have transferPair (n m : ℕ) (equal : n = m) (leftSmall : 2*n ≤ goldilocksModulus) (rightSmall : 2*m ≤ goldilocksModulus) :
      NativeGoldPackedMeaning.pairValue n reader.entry.2 = PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes goldilocksModulus leftSmall)
        (fun i : Fin n => (reader.entry.1.state.values[i.val]?.getD 0 : Goldilocks)) →
      NativeGoldPackedMeaning.pairValue m reader.entry.2 = PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes goldilocksModulus rightSmall)
        (fun i : Fin m => (reader.entry.1.state.values[i.val]?.getD 0 : Goldilocks)) := by
    cases equal
    exact id
  have pair := transferPair _ _ width nativeSmall (small bundle stage) semantic
  obtain ⟨entry,atEntry,current⟩ := OriginalGoldLinearFirstZero.native_entry bundle stage ctx world reached layout program dummy single common stop
  have selected : reader.entry = entry := Option.some.inj (reader.atEntry.symm.trans
    ((congrArg (fun i => reached.linearWork.compression.entries[i]?) atStop).trans atEntry))
  have currentPair : stop.pair = NativeGoldPackedMeaning.pairValue (parameters bundle stage).width.val reader.entry.2 := by rw [selected]; exact current
  refine ⟨ctx.runtime.fieldFuel,?_⟩
  rw [values]
  change MatrixFold.foldFirst _ stop.table = 0
  rw [←pair,←currentPair]
  exact stop.zero

theorem input_congr (bundle : Bundle) (stage : Stage) (remaining : ℕ) (left right : NativeTranscript.FieldPhase)
    (table : MatrixFold.Cube (remaining+1) → Fin (parameters bundle stage).width.val → Goldilocks) (world : World)
    (input : left.pending.input = right.pending.input) (cursor : left.consumed.length = right.consumed.length) :
    killed bundle stage remaining left table world ↔ killed bundle stage remaining right table world := by
  unfold killed
  simp only [EqualityCollectorInputCongruence.coefficients goldilocksModulus _ _ left right world input cursor]

end
end FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw
