module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearPrefixFiber
public import FormalProof4FHE.HasteBoots.NativeGoldLinearReaderMeaning
public import FormalProof4FHE.HasteBoots.MatrixCompression
@[expose] public section

/-! One original native matrix fold on the receipt-completed first-read
fiber. The residual table is fixed on that fiber, not selected after the
current coefficient draw. A complete adaptive first-zero stopping argument
and source-family instantiation remain separate obligations. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearFoldLaw
open NativeGoldLinearProgram (Context Prepared)
open NativeGoldLinearReaders (Reader)
open NativeGoldLinearReaderCuts (phase)
open NativeFields (Goldilocks goldilocksModulus)
open InputIndexedOracle (World law)
open OracleProgram (Program run runPrefix)
open OracleSpec OracleComp MeasureTheory ProbabilityTheory
noncomputable section

theorem conditional_first_zero {A : Type} (program : Program A) (ctx : Context) (world : World) (work : Prepared)
    (views : NativeGoldLinearProgramViews.Views program ctx world work)
    (index : Fin work.bound.first.parameters.numVariables.val)
    (reader : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression (run program world).run.2 index.val)
    (first : ProgramFirstStreamRead.First program world (phase reader).pending.input)
    (small : 2*work.bound.first.parameters.width.val ≤ goldilocksModulus) (c : ℕ)
    (table : MatrixFold.Cube (c+1) → Fin work.bound.first.parameters.width.val → Goldilocks) (nonzero : table ≠ 0) :
    (law[|{other | (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => runPrefix first.position program candidate) world).run}])
      {other | ∃ budget, (NativeFieldVectorLaw.values goldilocksModulus budget work.bound.first.parameters.width.val (phase reader) other).elim False
        (fun coefficients => MatrixFold.foldFirst (PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes goldilocksModulus small) coefficients) table = 0)} ≤
      (((2*work.bound.first.parameters.width.val-1 : ℕ) : ENNReal)/Fintype.card Goldilocks)^work.bound.first.parameters.width.val :=
  (NativeGoldLinearPrefixFiber.eventual_le_uniform program ctx world work views index reader first _).trans
    (MatrixCompression.first_zero_bound (NativePackedInterpolation.nodes goldilocksModulus small) table nonzero)

theorem actual_zero {A : Type} (program : Program A) (ctx : Context) (world : World) (work : Prepared)
    (index : Fin work.bound.first.parameters.numVariables.val)
    (reader : Reader work.bound.first.parameters.width ctx.fieldFuel world work.bound.parent work.compression (run program world).run.2 index.val)
    (small : 2*work.bound.first.parameters.width.val ≤ goldilocksModulus) (c : ℕ)
    (table : MatrixFold.Cube (c+1) → Fin work.bound.first.parameters.width.val → Goldilocks)
    (zero : MatrixFold.foldFirst (NativeGoldPackedMeaning.pairValue work.bound.first.parameters.width.val reader.entry.2) table = 0) :
    ∃ budget, (NativeFieldVectorLaw.values goldilocksModulus budget work.bound.first.parameters.width.val (phase reader) world).elim False
      (fun coefficients => MatrixFold.foldFirst (PackedSumcheckRound.challengePair (NativePackedInterpolation.nodes goldilocksModulus small) coefficients) table = 0) := by
  refine ⟨ctx.fieldFuel,?_⟩
  rw [NativeGoldLinearReaderMeaning.values reader]
  change MatrixFold.foldFirst _ table = 0
  rw [←NativeGoldLinearReaderMeaning.pair_value reader small]
  exact zero

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearFoldLaw
