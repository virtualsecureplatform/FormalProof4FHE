module

public import FormalProof4FHE.HasteBoots.NativeBabyBearBatchTranscript
public import FormalProof4FHE.HasteBoots.ExtensionQuery
public import FormalProof4FHE.HasteBoots.LookupSourceFlattening
public import FormalProof4FHE.HasteBoots.NativeTerminalBits

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearLookupProjection

open NativeFields (BabyBear)
open NativeExtensionFields (BabyBear6 babyBearBasis)
open NativeFieldRepresentation (babyOfValue babyValue)
open NativeBabyBearColumnAuthentication (Row)
open NativeBabyBearColumnChecks (RawMatrix RawQuery QueryPair)
open NativeUsizeMessage (Usize)
open scoped Matrix

noncomputable section

/-- Store the matrix in native row-major order, with canonical Montgomery
coefficients and the checked native allocation size. -/
def rawMatrix (width : ℕ) (fits : width * width < 2 ^ 64)
    (matrix : Matrix (Fin width) (Fin width) BabyBear) : RawMatrix :=
  (⟨width, lt_of_le_of_lt (by
    cases width with
    | zero => simp
    | succ width => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) fits⟩,
   ⟨List.ofFn (fun index => babyOfValue
      (matrix (finProdFinEquiv.symm index).1 (finProdFinEquiv.symm index).2)),
     by simpa only [List.length_ofFn] using fits⟩)

theorem interpret_rawMatrix (width : ℕ) (fits : width * width < 2 ^ 64)
    (matrix : Matrix (Fin width) (Fin width) BabyBear) :
    NativeBabyBearColumnChecks.interpretMatrix width (rawMatrix width fits matrix) =
      some (fun index => babyOfValue (matrix (finProdFinEquiv.symm index).1 (finProdFinEquiv.symm index).2)) := by
  unfold NativeBabyBearColumnChecks.interpretMatrix
  rw [ite_eq_left (show (rawMatrix width fits matrix).1.val = width from rfl)]
  have size : (rawMatrix width fits matrix).2.val.length = width * width := List.length_ofFn
  rw [dite_eq_left size]
  congr 1
  funext index
  exact List.getElem_ofFn _

/-- Build the helper multiplication pairs from the original scalar point. -/
def helperPairs (padding : ℕ) (fits : (6 + padding) * (6 + padding) < 2 ^ 64)
    (point : List BabyBear6) : List (RawMatrix × RawMatrix) :=
  point.map fun x =>
    (rawMatrix (6 + padding) fits (PaddedExtension.multiplication babyBearBasis (1 - x)),
     rawMatrix (6 + padding) fits (PaddedExtension.multiplication babyBearBasis x))

def helperQuery (padding : ℕ) (fits : (6 + padding) * (6 + padding) < 2 ^ 64)
    (point : List BabyBear6) (pointFits : point.length < 2 ^ 64) : RawQuery :=
  ⟨helperPairs padding fits point, by simpa only [helperPairs, List.length_map] using pointFits⟩

def helperClaim (padding : ℕ) (fits : (6 + padding) * (6 + padding) < 2 ^ 64) (value : BabyBear6) : Row :=
  ⟨List.ofFn (fun lane : Fin (6 + padding) => babyOfValue (PaddedExtension.encode babyBearBasis value lane)),
    by
      rw [List.length_ofFn]
      exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) fits⟩

theorem helperClaim_values (padding : ℕ) (fits : (6 + padding) * (6 + padding) < 2 ^ 64)
    (value : BabyBear6) :
    (helperClaim padding fits value).val.map babyValue =
      List.ofFn (PaddedExtension.encode (padding := padding) babyBearBasis value) := by
  simp only [helperClaim, List.map_ofFn, Function.comp_def, NativeFieldRepresentation.babyValue_ofValue]

/-- The scalar-source lane map acts on the right of the first remaining
multiplication pair. The empty row point retains the lane map locally. -/
structure ScalarProjection (width : ℕ) where
  query : RawQuery
  post : Option (Matrix (Fin width) (Fin width) BabyBear)

def laneWeight {width : ℕ} (low : List BabyBear6) (lane : Fin width) : BabyBear6 :=
  low.zipIdx.foldl (fun weight (x, bit) => weight * if lane.val.testBit bit then x else 1 - x) 1

def scalarProjection (padding : ℕ) (fits : (6 + padding) * (6 + padding) < 2 ^ 64)
    (sourceVars : ℕ) (point : List BabyBear6) : Option (ScalarProjection (6 + padding)) :=
  let width := 6 + padding
  let bits := Nat.log2 width
  if width = 2 ^ bits ∧ sourceVars + bits = point.length then
    let lanes := ExtensionQuery.laneMatrix babyBearBasis (laneWeight (point.take bits))
    match point.drop bits with
    | [] => some ⟨⟨[], by decide⟩, some lanes⟩
    | x :: rest =>
      let pairs := (rawMatrix width fits (PaddedExtension.multiplication babyBearBasis (1 - x) * lanes),
        rawMatrix width fits (PaddedExtension.multiplication babyBearBasis x * lanes)) :: helperPairs padding fits rest
      if bound : pairs.length < 2 ^ 64 then some ⟨⟨pairs, bound⟩, none⟩ else none
  else none

theorem scalarProjection_length (padding : ℕ) (fits : (6 + padding) * (6 + padding) < 2 ^ 64)
    (sourceVars : ℕ) (point : List BabyBear6) (projection : ScalarProjection (6 + padding))
    (accepted : scalarProjection padding fits sourceVars point = some projection) :
    projection.query.val.length = sourceVars := by
  unfold scalarProjection at accepted
  dsimp only at accepted
  split at accepted
  · rename_i shape
    have length : (point.drop (Nat.log2 (6 + padding))).length = sourceVars := by
      rw [List.length_drop]
      omega
    split at accepted
    · rename_i empty
      cases Option.some.inj accepted
      rw [empty] at length
      exact length
    · rename_i x rest dropped
      split at accepted
      · cases Option.some.inj accepted
        rw [dropped] at length
        simpa only [helperPairs, List.length_map, List.length_cons] using length
      · contradiction
  · contradiction

theorem interpret_helperPairs (padding : ℕ) (fits : (6 + padding) * (6 + padding) < 2 ^ 64)
    (point : List BabyBear6) :
    (helperPairs padding fits point).mapM (NativeBabyBearColumnChecks.interpretPair (6 + padding)) =
      some (point.map fun x (bit : Bool) (index : Fin ((6 + padding) * (6 + padding))) =>
        babyOfValue (PaddedExtension.multiplication babyBearBasis (if bit then x else 1 - x)
          (finProdFinEquiv.symm index).1 (finProdFinEquiv.symm index).2)) := by
  induction point with
  | nil => rfl
  | cons x rest ih =>
    have pair : NativeBabyBearColumnChecks.interpretPair (6 + padding)
        (rawMatrix _ fits (PaddedExtension.multiplication babyBearBasis (1 - x)),
         rawMatrix _ fits (PaddedExtension.multiplication babyBearBasis x)) =
        some (fun bit index => babyOfValue
          (PaddedExtension.multiplication babyBearBasis (if bit then x else 1 - x)
            (finProdFinEquiv.symm index).1 (finProdFinEquiv.symm index).2)) := by
      simp only [NativeBabyBearColumnChecks.interpretPair, interpret_rawMatrix, Option.bind_eq_bind, Option.bind_some]
      congr 1
      funext bit index
      cases bit <;> rfl
    change List.mapM _ (_ :: helperPairs padding fits rest) = some (_ :: _)
    simp only [List.mapM_cons, pair, ih]
    rfl

/-- Derive both native opening queries from one terminal point. The
source projection also keeps its local terminal map for the algebra check. -/
structure OpeningInputs (sourceWidth : ℕ) where
  helperQuery : RawQuery
  helperClaims : List Row
  source : ScalarProjection sourceWidth

def openingInputs (helperPadding sourcePadding sourceVars : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (point : List BabyBear6) (pointFits : point.length < 2 ^ 64) (helperValues : List BabyBear6) :
    Option (OpeningInputs (6 + sourcePadding)) :=
  (scalarProjection sourcePadding sourceFits sourceVars point).map (fun source =>
    ⟨helperQuery helperPadding helperFits point pointFits, helperValues.map (helperClaim helperPadding helperFits), source⟩)

theorem openingInputs_spec (helperPadding sourcePadding sourceVars : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (point : List BabyBear6) (pointFits : point.length < 2 ^ 64) (helperValues : List BabyBear6)
    (inputs : OpeningInputs (6 + sourcePadding))
    (built : openingInputs helperPadding sourcePadding sourceVars helperFits sourceFits point pointFits helperValues =
      some inputs) :
    inputs.helperQuery.val.length = point.length ∧ inputs.helperClaims.length = helperValues.length ∧
      inputs.source.query.val.length = sourceVars := by
  obtain ⟨source, accepted, equal⟩ := Option.map_eq_some_iff.mp built
  subst inputs
  refine ⟨by simp only [helperQuery, helperPairs, List.length_map],
    List.length_map _ , scalarProjection_length sourcePadding sourceFits sourceVars point source accepted⟩

open NativeBabyBearColumnChecks (BatchParameters)
open NativeBabyBearColumnAuthentication (Column)
open NativeRootMessage (Digest)
open NativeBabyBearBatchTranscript (SourceOpening LookupClaimFramesFit SourceFramesFit)
open NativeDeferredOpeningBatch (State)
open NativePrefixCodec (Vector)
open NativeLookupRequestWire (Request)
open InputIndexedOracle (World)
open NativeTranscript (Transcript)
open OracleProgram (Program run)
open NativeBabyBearSingleIndexCut (ColumnKeyBudget)

/-- The opening phase uses queries computed from the terminal point and
pads the checked extension helper values into their base-field rows. -/
def verifyTerminalOpenings (helperPadding sourcePadding : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (sourceVars : ℕ) (point : List BabyBear6) (pointFits : point.length < 2 ^ 64)
    (helperValues : List BabyBear6) (helper : BatchParameters) (helperFuel : ℕ)
    (repetitions : List ℕ) (roots : List Digest) (helpers : List (NativeBabyBearSingleOpening.Responses × List Column))
    (state : State) (parameters : ℕ → BatchParameters) (sourceFuel : ℕ) (requests : Vector Request)
    (sourceValues : Vector Row) (sourceOpenings : List SourceOpening) : Program (Option Transcript) :=
  match openingInputs helperPadding sourcePadding sourceVars helperFits sourceFits point pointFits helperValues with
  | none => .pure none
  | some inputs =>
    NativeBabyBearBatchTranscript.verifySharedLookupOpenings helper helperFuel inputs.helperQuery repetitions roots
      inputs.helperClaims helpers state parameters sourceFuel requests inputs.source.query sourceValues sourceOpenings

theorem verifyTerminalOpenings_columnKeyBudget (helperPadding sourcePadding : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (sourceVars : ℕ) (point : List BabyBear6) (pointFits : point.length < 2 ^ 64)
    (helperValues : List BabyBear6) (helper : BatchParameters) (helperFuel : ℕ)
    (repetitions : List ℕ) (roots : List Digest) (helpers : List (NativeBabyBearSingleOpening.Responses × List Column))
    (state : State) (parameters : ℕ → BatchParameters) (sourceFuel : ℕ) (requests : Vector Request)
    (sourceValues : Vector Row) (sourceOpenings : List SourceOpening)
    (framed : NativeTranscriptFraming.Framed state.parent) (world : World)
    (frameFits : ∀ inputs,
      openingInputs helperPadding sourcePadding sourceVars helperFits sourceFits point pointFits helperValues = some inputs →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems repetitions roots inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      LookupClaimFramesFit inputs.source.query sourceValues ∧
      (∀ parent after, (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := parent }
        parameters requests inputs.source.query sourceValues) world).run.1 = some after →
        SourceFramesFit after.state sourceOpenings)) :
    ColumnKeyBudget (verifyTerminalOpenings helperPadding sourcePadding helperFits sourceFits sourceVars point pointFits
      helperValues helper helperFuel repetitions roots helpers state parameters sourceFuel requests sourceValues sourceOpenings)
      world repetitions.sum := by
  unfold verifyTerminalOpenings
  split
  · exact ColumnKeyBudget.pure none world _
  next inputs built =>
    obtain ⟨helpersFit, sourcesFit, batchesFit⟩ := frameFits inputs built
    exact NativeBabyBearBatchTranscript.sharedLookupOpenings_columnKeyBudget helper helperFuel inputs.helperQuery
      repetitions roots inputs.helperClaims helpers helpersFit state parameters sourceFuel requests inputs.source.query
      sourceValues sourceOpenings sourcesFit framed world batchesFit

theorem verifyTerminalOpenings_suppliedColumnKeyBudget (helperPadding sourcePadding : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (sourceVars : ℕ) (point : List BabyBear6) (pointFits : point.length < 2 ^ 64)
    (helperValues : List BabyBear6) (helper : BatchParameters) (helperFuel : ℕ)
    (repetitions : List ℕ) (roots : List Digest) (helpers : List (NativeBabyBearSingleOpening.Responses × List Column))
    (state : State) (parameters : ℕ → BatchParameters) (sourceFuel : ℕ) (requests : Vector Request)
    (sourceValues : Vector Row) (sourceOpenings : List SourceOpening)
    (framed : NativeTranscriptFraming.Framed state.parent) (world : World)
    (frameFits : ∀ inputs,
      openingInputs helperPadding sourcePadding sourceVars helperFits sourceFits point pointFits helperValues = some inputs →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems repetitions roots inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      LookupClaimFramesFit inputs.source.query sourceValues ∧
      (∀ parent after, (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := parent }
        parameters requests inputs.source.query sourceValues) world).run.1 = some after →
        SourceFramesFit after.state sourceOpenings)) :
    ColumnKeyBudget (verifyTerminalOpenings helperPadding sourcePadding helperFits sourceFits sourceVars point pointFits
      helperValues helper helperFuel repetitions roots helpers state parameters sourceFuel requests sourceValues sourceOpenings)
      world (if helpers.length = repetitions.sum then helpers.length else 0) := by
  by_cases size : helpers.length = repetitions.sum
  · rw [ite_eq_left size, size]
    exact verifyTerminalOpenings_columnKeyBudget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ framed world frameFits
  · rw [ite_eq_right size]
    unfold verifyTerminalOpenings
    split
    · exact ColumnKeyBudget.pure none world 0
    next inputs built =>
      simp only [NativeBabyBearBatchTranscript.verifySharedLookupOpenings,
        NativeBabyBearSingleOpening.verifySharedHelpers, NativeBabyBearSingleOpening.checkedHelperItems,
        size, and_false, ite_false]
      exact ColumnKeyBudget.pure none world 0

theorem verifyTerminalOpenings_batchIndexKeyBudget (helperPadding sourcePadding : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (sourceVars : ℕ) (point : List BabyBear6) (pointFits : point.length < 2 ^ 64)
    (helperValues : List BabyBear6) (helper : BatchParameters) (helperFuel : ℕ)
    (repetitions : List ℕ) (roots : List Digest) (helpers : List (NativeBabyBearSingleOpening.Responses × List Column))
    (state : State) (parameters : ℕ → BatchParameters) (sourceFuel : ℕ) (requests : Vector Request)
    (sourceValues : Vector Row) (sourceOpenings : List SourceOpening)
    (framed : NativeTranscriptFraming.Framed state.parent) (world : World)
    (frameFits : ∀ inputs,
      openingInputs helperPadding sourcePadding sourceVars helperFits sourceFits point pointFits helperValues = some inputs →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems repetitions roots inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      LookupClaimFramesFit inputs.source.query sourceValues ∧
      (∀ parent after, (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := parent }
        parameters requests inputs.source.query sourceValues) world).run.1 = some after →
        SourceFramesFit after.state sourceOpenings)) :
    NativeBabyBearBatchIndexKey.KeyBudget (verifyTerminalOpenings helperPadding sourcePadding helperFits sourceFits sourceVars point pointFits
      helperValues helper helperFuel repetitions roots helpers state parameters sourceFuel requests sourceValues sourceOpenings)
      world sourceOpenings.length := by
  unfold verifyTerminalOpenings
  split
  · exact NativeBabyBearBatchIndexKey.KeyBudget.pure none world _
  next inputs built =>
    obtain ⟨helpersFit, sourcesFit, batchesFit⟩ := frameFits inputs built
    exact NativeBabyBearBatchTranscript.sharedLookupOpenings_batchIndexKeyBudget helper helperFuel inputs.helperQuery
      repetitions roots inputs.helperClaims helpers helpersFit state parameters sourceFuel requests inputs.source.query
      sourceValues sourceOpenings sourcesFit framed world batchesFit

def multiplicationPair (padding : ℕ) (x : BabyBear6) : MatrixFold.Pair (F := BabyBear) (Lane := Fin (6 + padding)) :=
  fun bit => PaddedExtension.multiplication babyBearBasis (if bit then x else 1 - x)

def projectedPairs (padding : ℕ) (lanes : Matrix (Fin (6 + padding)) (Fin (6 + padding)) BabyBear) :
    List BabyBear6 → List (MatrixFold.Pair (F := BabyBear) (Lane := Fin (6 + padding)))
  | [] => []
  | x :: rest => (fun bit => multiplicationPair padding x bit * lanes) :: rest.map (multiplicationPair padding)

def fieldPairs (width : ℕ) (query : RawQuery) :
    Option (List (MatrixFold.Pair (F := BabyBear) (Lane := Fin width))) :=
  (query.val.mapM (NativeBabyBearColumnChecks.interpretPair width)).map
    (List.map NativeBabyBearColumnChecks.queryPairValue)

private theorem queryPairValue_encode (width : ℕ) (pair : MatrixFold.Pair (F := BabyBear) (Lane := Fin width)) :
    NativeBabyBearColumnChecks.queryPairValue
      (fun bit index => babyOfValue (pair bit (finProdFinEquiv.symm index).1 (finProdFinEquiv.symm index).2)) = pair := by
  funext bit row column
  simp only [NativeBabyBearColumnChecks.queryPairValue, Equiv.symm_apply_apply,
    NativeFieldRepresentation.babyValue_ofValue]

theorem helperQuery_fieldPairs (padding : ℕ) (fits : (6 + padding) * (6 + padding) < 2 ^ 64)
    (point : List BabyBear6) (pointFits : point.length < 2 ^ 64) :
    fieldPairs (6 + padding) (helperQuery padding fits point pointFits) =
      some (point.map (multiplicationPair padding)) := by
  unfold fieldPairs
  change Option.map (List.map NativeBabyBearColumnChecks.queryPairValue)
    ((helperPairs padding fits point).mapM (NativeBabyBearColumnChecks.interpretPair (6 + padding))) = _
  rw [interpret_helperPairs, Option.map_some, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  exact queryPairValue_encode _ (multiplicationPair padding x)

theorem scalarProjection_fieldPairs (padding : ℕ) (fits : (6 + padding) * (6 + padding) < 2 ^ 64)
    (sourceVars : ℕ) (point : List BabyBear6) (projection : ScalarProjection (6 + padding))
    (accepted : scalarProjection padding fits sourceVars point = some projection) :
    let bits := Nat.log2 (6 + padding)
    let lanes := ExtensionQuery.laneMatrix babyBearBasis
      (laneWeight (width := 6 + padding) (point.take bits))
    let rowPoint := point.drop bits
    fieldPairs (6 + padding) projection.query = some (projectedPairs padding lanes rowPoint) ∧
      projection.post = if rowPoint.isEmpty then some lanes else none := by
  unfold scalarProjection at accepted
  dsimp only at accepted ⊢
  split at accepted
  · split at accepted
    · rename_i empty
      cases Option.some.inj accepted
      rw [empty]
      exact ⟨rfl, rfl⟩
    · rename_i x rest dropped
      split at accepted
      · cases Option.some.inj accepted
        rw [dropped]
        refine ⟨?_, rfl⟩
        let lanes := ExtensionQuery.laneMatrix babyBearBasis
          (laneWeight (width := 6 + padding) (point.take (Nat.log2 (6 + padding))))
        let first := fun bit => multiplicationPair padding x bit * lanes
        have pair : NativeBabyBearColumnChecks.interpretPair (6 + padding)
            (rawMatrix _ fits (PaddedExtension.multiplication babyBearBasis (1 - x) * lanes),
             rawMatrix _ fits (PaddedExtension.multiplication babyBearBasis x * lanes)) =
            some (fun bit index => babyOfValue
              (first bit (finProdFinEquiv.symm index).1 (finProdFinEquiv.symm index).2)) := by
          simp only [NativeBabyBearColumnChecks.interpretPair, interpret_rawMatrix, Option.bind_eq_bind, Option.bind_some]
          congr 1
          funext bit index
          cases bit <;> rfl
        unfold fieldPairs
        change Option.map (List.map NativeBabyBearColumnChecks.queryPairValue)
          (List.mapM (NativeBabyBearColumnChecks.interpretPair (6 + padding))
            ((rawMatrix _ fits (PaddedExtension.multiplication babyBearBasis (1 - x) * lanes),
              rawMatrix _ fits (PaddedExtension.multiplication babyBearBasis x * lanes)) ::
              helperPairs padding fits rest)) =
            some (first :: rest.map (multiplicationPair padding))
        simp only [List.mapM_cons, pair, interpret_helperPairs, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.map_some, List.map_cons, queryPairValue_encode, List.map_map]
        congr 1
        apply congrArg (List.cons first)
        apply List.map_congr_left
        intro value _
        exact queryPairValue_encode _ (multiplicationPair padding value)
      · contradiction
  · contradiction

open scoped BigOperators

private theorem laneWeight_from {width n : ℕ} (lane : Fin width) (offset : ℕ)
    (point : Fin n → BabyBear6) (initial : BabyBear6) :
    ((List.ofFn point).zipIdx offset).foldl
      (fun acc (x, bit) => acc * if lane.val.testBit bit then x else 1 - x) initial =
      initial * ∏ i : Fin n, if lane.val.testBit (offset + i.val) then point i else 1 - point i := by
  induction n generalizing offset initial with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.zipIdx_cons, List.foldl_cons, ih, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, mul_assoc, Nat.add_assoc, Nat.add_comm 1]
    rfl

theorem laneWeight_native {padding c : ℕ} (shape : 6 + padding = 2 ^ c)
    (point : Fin c → BabyBear6) (lane : Fin (6 + padding)) :
    laneWeight (List.ofFn point) lane = ExtensionQuery.laneWeights (ExtensionQuery.nativeLanes shape) point lane := by
  rw [laneWeight, laneWeight_from, one_mul, ExtensionQuery.laneWeights, PackedEqualityCube.weight,
    PackedZeroEquality.equality_prod]
  apply Finset.prod_congr rfl
  intro i _
  have address : (NativeEqualityTable.address c
      (PackedEqualityCube.bits c (ExtensionQuery.nativeLanes shape lane))).val = lane.val := by
    simp only [NativeEqualityTable.address, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact ExtensionQuery.nativeLanes_index shape lane
  rw [Nat.zero_add, ← address, NativeTerminalBits.address_testBit]
  generalize PackedEqualityCube.bits c (ExtensionQuery.nativeLanes shape lane) i = selected
  fin_cases selected <;> rfl

theorem coefficients_toList {padding n : ℕ} (point : Fin n → BabyBear6) :
    (ExtensionQuery.coefficients (padding := padding) babyBearBasis n point).toList =
      (List.ofFn point).map (multiplicationPair padding) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ExtensionQuery.coefficients, PackedSumcheckSubclaim.Query.toList, ih, List.ofFn_succ, List.map_cons]
    rfl

/-- Native scalar-source matrices and the optional terminal map are the
query for the original packed table's low-bit-first scalar MLE. -/
theorem scalarProjection_sourceQuery {padding c rows : ℕ} (shape : 6 + padding = 2 ^ c)
    (fits : (6 + padding) * (6 + padding) < 2 ^ 64)
    (point : Fin (c + rows) → BabyBear6) (projection : ScalarProjection (6 + padding))
    (accepted : scalarProjection padding fits rows (List.ofFn point) = some projection) :
    let query := ExtensionLookupTerminal.sourceQuery babyBearBasis shape point
    fieldPairs (6 + padding) projection.query = some query.query.toList ∧ projection.post = query.post := by
  have bits : Nat.log2 (6 + padding) = c := by rw [shape, Nat.log2_two_pow]
  have low : (List.ofFn point).take c = List.ofFn (fun i : Fin c => point (i.castAdd rows)) := by
    rw [List.ofFn_add]
    simpa only [List.length_ofFn, Fin.castLE, Fin.castAdd] using
      (List.take_left (l₁ := List.ofFn (fun i : Fin c => point (i.castAdd rows)))
        (l₂ := List.ofFn (fun i : Fin rows => point (Fin.natAdd c i))))
  have high : (List.ofFn point).drop c = List.ofFn (fun i : Fin rows => point (Fin.natAdd c i)) := by
    rw [List.ofFn_add]
    simpa only [List.length_ofFn, Fin.castLE, Fin.castAdd] using
      (List.drop_left (l₁ := List.ofFn (fun i : Fin c => point (i.castAdd rows)))
        (l₂ := List.ofFn (fun i : Fin rows => point (Fin.natAdd c i))))
  have weights : laneWeight (width := 6 + padding) (List.ofFn (fun i : Fin c => point (i.castAdd rows))) =
      ExtensionQuery.laneWeights (ExtensionQuery.nativeLanes shape) (fun i : Fin c => point (i.castAdd rows)) :=
    funext (laneWeight_native shape _)
  have actual := scalarProjection_fieldPairs padding fits rows (List.ofFn point) projection accepted
  dsimp only at actual
  rw [bits, low, high, weights] at actual
  unfold ExtensionLookupTerminal.sourceQuery
  cases rows with
  | zero => exact actual
  | succ rows =>
    rw [List.ofFn_succ] at actual
    simpa only [ExtensionQuery.scalarQuery, PackedSumcheckSubclaim.Query.toList, coefficients_toList,
      projectedPairs, multiplicationPair, List.isEmpty_cons, Bool.false_eq_true, ite_false] using actual

end

end FormalProof4FHE.HasteBoots.NativeBabyBearLookupProjection
