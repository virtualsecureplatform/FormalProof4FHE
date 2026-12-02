module
public import FormalProof4FHE.HasteBoots.NativeGoldRelationAccepted
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroRecovery
public import FormalProof4FHE.HasteBoots.NativeGoldSingleTerminalTruth
@[expose] public section

/-! Accepted single canonical relation on candidate factor tables that violate
the relation on the cube. Generic in the packed shape and the number of
factors: the ZeroCheck is the single-ZeroCheck machine of the extraction.

Claimed: if every received terminal factor value is the fold, at the returned
ZeroCheck point, of the corresponding candidate table, and the candidate
tables do not satisfy the relation on the cube, then the equality points miss
a nonzero slice, the first reduction hides, or a tail round heals (`Algebraic`).
The candidate tables are arbitrary and stay fixed through every fold.

Not claimed: that the received values are folds of any tables (this is the
opening obligation of each factor), or any probability bound. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRelationRecovery
open NativeGoldRelationVerification (Context program)
open NativeGoldRelationPreflight (Prepared)
open NativeGoldPackedShape (Shape Admitted)
open NativeGoldPackedZeroVerifier (Draw Subclaim)
open NativeGoldPackedExpressionMeaning (arity coefficient factorIndex)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldPcsWire (Query)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- Candidate tables of all factors, addressed by natural cell position. -/
abbrev Source (shape : Shape) := Fin shape.numFactors.val → ℕ → Fin shape.width.val → Goldilocks

/-- Every received terminal factor value is the fold of its candidate table
at the returned ZeroCheck point. -/
def Matched (ctx : Context) (claim : Subclaim) (source : Source ctx.shape) : Prop :=
  ctx.proof.values.val.map (fun row => row.val.map goldValue) =
    List.ofFn (fun factor => List.ofFn (NativeGoldTailSource.fold ctx.shape.width.val claim.query (source factor) 0))

/-- The candidate tables violate the relation at some cube cell and lane. -/
def Violated (shape : Shape) (admitted : Admitted shape) (source : Source shape) : Prop :=
  ¬PackedZeroFirst.Vanishes (arity shape) (coefficient shape) (factorIndex shape admitted)
    (NativeGoldTailSource.roundTables shape.width.val (shape.numVariables.val-1) source)

/-- The three ZeroCheck events of the relation for fixed candidate tables. -/
def Algebraic (world : World) (ctx : Context) (machine : NativeGoldPackedZeroVerifier.Machine)
    (info : NativeGoldPackedZeroPreflight.Info) (admitted : Admitted ctx.shape)
    (draw : Draw) (first : Pair) (initial : List GoldWord) (points : List (List GoldWord))
    (facts : NativeGoldSingleFirstData.Facts world ctx.shape ctx.proof.zero machine draw first initial points)
    (count : ctx.proof.zero.first.val.length = ctx.shape.width.val)
    (widths : ∀ message ∈ ctx.proof.zero.first.val, message.val.length = info.degree+1)
    (source : Source ctx.shape) : Prop :=
  NativeGoldSingleZeroRecovery.EqualityMiss ctx.shape admitted points facts.equalityCount facts.equalityWidths source ∨
    NativeGoldSingleZeroRecovery.FirstHiding world ctx.shape ctx.proof.zero machine info admitted
      draw first initial points facts count widths source ∨
    NativeGoldSingleTailRecovery.RootEvent world ctx.shape ctx.proof.zero machine info admitted
      (NativeGoldSingleFirstTailSource.reduced world ctx.shape ctx.proof.zero machine draw first initial points facts source)

/-- An accepted relation whose candidate tables match the received values and
violate the relation has one of the three ZeroCheck events. All witnesses are
those of the actual ZeroCheck run; the equality stream starts from the
transcript that binds the source keys. -/
theorem initialized {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : NativeGoldSingleZeroVerifier.Machine)
    (claim : Subclaim) (query : Query) (parent : Transcript) (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent (.done progress)) :
    ∃ info, NativeGoldPackedZeroPreflight.metadata ctx.shape = some info ∧ ∃ admitted : Admitted ctx.shape,
      ∃ draw first initial points,
        ∃ facts : NativeGoldSingleFirstData.Facts world ctx.shape ctx.proof.zero machine.inner draw first initial points,
          ∃ equalityDraw, NativeGoldSingleEqualityData.Facts world prepared.parent ctx.shape machine.inner equalityDraw points ∧
          ∃ (count : ctx.proof.zero.first.val.length = ctx.shape.width.val)
            (widths : ∀ message ∈ ctx.proof.zero.first.val, message.val.length = info.degree+1),
            claim.query.length = ctx.shape.numVariables.val-1+1 ∧
            ∀ source : Source ctx.shape, Violated ctx.shape admitted source → Matched ctx claim source →
              Algebraic world ctx machine.inner info admitted draw first initial points facts count widths source := by
  classical
  obtain ⟨_,_,machineAt,finished,_,_,_⟩ := NativeGoldRelationVerification.program_origin ctx choose memory world prepared machine
    claim query parent _ executed
  have checked := (NativeGoldRelationAccepted.algebra_contract ctx choose memory world prepared machine claim query parent progress
    executed).2.1
  subst machineAt
  obtain ⟨info,metadata,admitted,draw,first,initial,points,facts,equalityDraw,equalityFacts,count,widths,recovery⟩ :=
    NativeGoldSingleZeroRecovery.initialized prepared.parent ctx.shape ctx.proof.zero ctx.zeroFuel world [claim] finished
  have returned := (NativeGoldSingleTerminalTruth.returned prepared.parent ctx.shape ctx.proof.zero ctx.zeroFuel world claim
    finished draw first initial points facts).1
  have length : claim.query.length = ctx.shape.numVariables.val-1+1 := by rw [returned,List.length_cons,facts.tailSize]
  refine ⟨info,metadata,admitted,draw,first,initial,points,facts,equalityDraw,equalityFacts,count,widths,length,?_⟩
  intro source violated matched
  exact recovery source violated
    (NativeGoldSingleTerminalTruth.terminal prepared.parent ctx.shape ctx.proof.zero ctx.zeroFuel world claim finished draw first
      initial points facts admitted ctx.proof.values.val checked source matched)

end
end FormalProof4FHE.HasteBoots.NativeGoldRelationRecovery
