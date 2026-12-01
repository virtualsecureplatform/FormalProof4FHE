module

public import FormalProof4FHE.HasteBoots.NativeBabyBearLookupPrelude
public import FormalProof4FHE.HasteBoots.ScalarLookupExpression
public import FormalProof4FHE.HasteBoots.TupleHash

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearLookupPolynomial

open scoped BigOperators
open MatrixFold (Cube)
open NativeExtensionFields (BabyBear6)
open NativeFields (BabyBear)
open NativeUsizeMessage (Usize)
open NativeBabyBearScalarMeaning (HonestRound)
open ScalarLookupExpression (sumArity sumCoefficient sumIndices)

noncomputable section

/-- Tables for one native lookup repetition, obtained from the original
source tables and the repetition's committed reciprocal helper. -/
structure Tables (n : ℕ) where
  columns : ℕ
  logicalLength : Usize
  equalityPoint : Fin n → BabyBear6
  compression : BabyBear6
  reciprocal : BabyBear6
  sources : Fin columns → Cube n → BabyBear
  helper : Cube n → BabyBear6

def Tables.degree {n : ℕ} (tables : Tables n) : ℕ :=
  if tables.logicalLength.val = 2 ^ n then 3 else 4

def Tables.identityTruth {n : ℕ} (tables : Tables n) (point : List BabyBear6) : BabyBear6 :=
  if tables.logicalLength.val = 2 ^ n then
    ScalarSourcePolynomial.truth ExtensionLookupIdentity.fullArity ExtensionLookupIdentity.fullCoefficient
      ExtensionLookupIdentity.fullIndices n point (LookupPairArithmetic.fullTables tables.equalityPoint
        tables.reciprocal tables.compression tables.sources tables.helper)
  else
    ScalarSourcePolynomial.truth ExtensionLookupIdentity.partialArity
      (ExtensionLookupIdentity.partialCoefficient tables.reciprocal) ExtensionLookupIdentity.partialIndices n point
      (ExtensionLookupIdentity.factors tables.equalityPoint tables.compression tables.sources tables.helper
        tables.logicalLength.val)

def Tables.identityPolynomial {n : ℕ} (tables : Tables n) (point : List BabyBear6) : Polynomial BabyBear6 :=
  if tables.logicalLength.val = 2 ^ n then
    ScalarSourcePolynomial.honest ExtensionLookupIdentity.fullArity ExtensionLookupIdentity.fullCoefficient
      ExtensionLookupIdentity.fullIndices n point (LookupPairArithmetic.fullTables tables.equalityPoint
        tables.reciprocal tables.compression tables.sources tables.helper)
  else
    ScalarSourcePolynomial.honest ExtensionLookupIdentity.partialArity
      (ExtensionLookupIdentity.partialCoefficient tables.reciprocal) ExtensionLookupIdentity.partialIndices n point
      (ExtensionLookupIdentity.factors tables.equalityPoint tables.compression tables.sources tables.helper
        tables.logicalLength.val)

theorem Tables.identity_degree {n : ℕ} (tables : Tables n) (point : List BabyBear6) :
    (tables.identityPolynomial point).natDegree ≤ tables.degree := by
  by_cases full : tables.logicalLength.val = 2 ^ n
  · simpa only [Tables.identityPolynomial, Tables.degree, ite_eq_left full] using
      ScalarLookupExpression.full_degree tables.equalityPoint tables.reciprocal tables.compression
        tables.sources tables.helper point
  · simpa only [Tables.identityPolynomial, Tables.degree, ite_eq_right full] using
      ScalarLookupExpression.partial_degree tables.equalityPoint tables.reciprocal tables.compression
        tables.sources tables.helper tables.logicalLength.val point

theorem Tables.identity_check {n : ℕ} (tables : Tables n) (point : List BabyBear6) (pending : point.length < n) :
    (tables.identityPolynomial point).eval 0 + (tables.identityPolynomial point).eval 1 =
      tables.identityTruth point := by
  unfold Tables.identityPolynomial Tables.identityTruth
  split <;> exact ScalarSourcePolynomial.check _ _ _ n point _ pending

theorem Tables.identity_next {n : ℕ} (tables : Tables n) (point : List BabyBear6)
    (pending : point.length < n) (challenge : BabyBear6) :
    (tables.identityPolynomial point).eval challenge = tables.identityTruth (point ++ [challenge]) := by
  unfold Tables.identityPolynomial Tables.identityTruth
  split <;> exact ScalarSourcePolynomial.challenge _ _ _ n point _ pending challenge

def degrees {n : ℕ} (jobs : List (Tables n)) : List ℕ :=
  jobs.flatMap fun tables => [1, tables.degree]

def truth {n : ℕ} (jobs : List (Tables n)) (point : List BabyBear6) : List BabyBear6 :=
  jobs.flatMap fun tables =>
    [ScalarSourcePolynomial.truth sumArity sumCoefficient sumIndices n point (fun _ => tables.helper),
      tables.identityTruth point]

def polynomials {n : ℕ} (jobs : List (Tables n)) (point : List BabyBear6) : List (Polynomial BabyBear6) :=
  jobs.flatMap fun tables =>
    [ScalarSourcePolynomial.honest sumArity sumCoefficient sumIndices n point (fun _ => tables.helper),
      tables.identityPolynomial point]

/-- Build the aligned honest recurrence for the actual native pair order. -/
theorem degrees_cap {n : ℕ} (tables : List (Tables n)) : (degrees tables).foldr max 0 ≤ 4 := by
  unfold degrees
  induction tables with
  | nil => exact Nat.zero_le _
  | cons table rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldr_cons]
    apply max_le (show (1 : ℕ) ≤ 4 by decide)
    refine max_le ?_ ih
    unfold Tables.degree
    split <;> decide

open NativeBabyBearScalarKey (View ReceiptTrace) in
open NativeBabyBearScalarBatch (checkRound) in
open NativeBabyBearScalarMeaning (Widths healingRoots healingRoots_card) in
open InputIndexedOracle (Input World) in
open TranscriptFrame (Frame) in
/-- The parsed key supplies the packet, degrees, and running claims. Once
the same tables are available on the completed history fiber, the receipts
supply the point needed to fix the full healing test, up to collision. -/
theorem healing_test_on_key_fiber {n : ℕ} {A : Type} {past : World → NativeTranscript.Execution A}
    (replay : ObservationReplay.Replayable past) {world other : World}
    {left right : List Frame} (view : View) (tables : List (Tables n))
    {payloads otherPayloads messages otherMessages : List Input}
    {point otherPoint : List BabyBear6} (otherClaims : List BabyBear6)
    (trace : ReceiptTrace world left payloads messages point view.before)
    (comparison : ReceiptTrace other right otherPayloads otherMessages otherPoint view.before)
    (numbered : messages.length = view.packet.1.val)
    (otherNumbered : otherMessages.length = view.packet.1.val)
    (named : ∀ raw ∈ payloads, raw ∈ ReceiptPayloadView.payloads (past world).run.2)
    (otherNamed : ∀ raw ∈ otherPayloads, raw ∈ ReceiptPayloadView.payloads (past other).run.2)
    (fiber : (ReceiptCandidateCompletion.extend past other).run =
      (ReceiptCandidateCompletion.extend past world).run)
    (widths : Widths (degrees tables) view.packet.2.val)
    (checked : checkRound view.packet.2 otherClaims = true) :
    (view.roots (polynomials tables point)).card ≤ 4 ∧
      (healingRoots (degrees tables) view.packet.2.val otherClaims (polynomials tables otherPoint) =
        view.roots (polynomials tables point) ∨ ReceiptDigestFixation.Collision (past world).run.2 world) := by
  have bound := view.roots_eq _ _ (polynomials tables point) widths checked
  refine ⟨?_, ?_⟩
  · rw [bound]
    exact (healingRoots_card _ _ _ _).trans (degrees_cap tables)
  · rcases trace.point_on_key_fiber replay comparison numbered otherNumbered named otherNamed fiber with
      same | collision
    · subst otherPoint
      exact Or.inl bound.symm
    · exact Or.inr collision

/-- The scalar terminal stores the two claims for each job consecutively. -/
theorem truth_of_indexed_pairs {n : ℕ} (tables : List (Tables n)) (point : List BabyBear6)
    (claims : List BabyBear6) (count : claims.length = 2 * tables.length)
    (agrees : ∀ index table sum identity,
      tables[index]? = some table →
      claims[2 * index]? = some sum →
      claims[2 * index + 1]? = some identity →
      [sum, identity] = truth [table] point) :
    claims = truth tables point := by
  induction tables generalizing claims with
  | nil =>
    have empty : claims.length = 0 := by simpa using count
    rw [List.length_eq_zero_iff.mp empty]
    rfl
  | cons table tables ih =>
    cases claims with
    | nil => simp at count
    | cons sum tail =>
      cases tail with
      | nil => simp at count; omega
      | cons identity claims =>
        have head := agrees 0 table sum identity rfl rfl rfl
        have tailCount : claims.length = 2 * tables.length := by
          simp only [List.length_cons] at count
          omega
        have tail := ih claims tailCount (by
          intro index next s r atTable atSum atIdentity
          apply agrees (index + 1) next s r
          · exact atTable
          · rw [show 2 * (index + 1) = 2 * index + 1 + 1 by omega]
            exact atSum
          · rw [show 2 * (index + 1) + 1 = (2 * index + 1) + 1 + 1 by omega]
            exact atIdentity)
        change [sum, identity] ++ claims = truth [table] point ++ truth tables point
        exact congrArg₂ List.append head tail

theorem honest_round {n : ℕ} (jobs : List (Tables n)) (point : List BabyBear6)
    (pending : point.length < n) (challenge : BabyBear6) :
    HonestRound challenge (degrees jobs) (polynomials jobs point)
      (truth jobs point) (truth jobs (point ++ [challenge])) := by
  induction jobs with
  | nil => exact .nil
  | cons tables jobs ih =>
    exact .cons _ (ScalarLookupExpression.sum_degree tables.helper point)
      (ScalarSourcePolynomial.check _ _ _ n point _ pending)
      (ScalarSourcePolynomial.challenge _ _ _ n point _ pending challenge)
      (.cons _ (tables.identity_degree point) (tables.identity_check point pending)
        (tables.identity_next point pending challenge) ih)

theorem equationPair_degrees (n : Usize) (request : NativeBabyBearLookupPrelude.Request)
    (tables : Tables n.val) (same : tables.logicalLength = request.logicalLength) :
    (NativeBabyBearLookupPrelude.equationPair n request).map (fun info => info.maxMultiplicands.val) =
      degrees [tables] := by
  simp only [NativeBabyBearLookupPrelude.equationPair, degrees, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_cons, List.map_nil, Tables.degree, same]
  split <;> rfl

theorem Tables.identity_terminal {n : ℕ} (tables : Tables n) (point : Fin n → BabyBear6)
    (fits : tables.logicalLength.val ≤ 2 ^ n) :
    tables.identityTruth (List.ofFn point) =
      ExtensionLookupIdentity.terminal tables.equalityPoint point tables.reciprocal
        (∑ column, tables.compression ^ column.val * ExtensionQuery.evaluate n point
          (fun cell => algebraMap BabyBear BabyBear6 (tables.sources column cell)))
        (ExtensionQuery.evaluate n point tables.helper) tables.logicalLength.val fits := by
  unfold Tables.identityTruth
  split
  · rename_i full
    simpa only [full] using ScalarLookupExpression.full_terminal tables.equalityPoint point
      tables.reciprocal tables.compression tables.sources tables.helper
  · exact ScalarLookupExpression.partial_terminal tables.equalityPoint point tables.reciprocal
      tables.compression tables.sources tables.helper _ fits

theorem truth_terminal {n : ℕ} (jobs : List (Tables n)) (point : Fin n → BabyBear6)
    (fits : ∀ tables ∈ jobs, tables.logicalLength.val ≤ 2 ^ n) :
    truth jobs (List.ofFn point) = jobs.attach.flatMap (fun entry =>
      let tables := entry.val
      [ExtensionQuery.evaluate n point tables.helper,
        ExtensionLookupIdentity.terminal tables.equalityPoint point tables.reciprocal
          (∑ column, tables.compression ^ column.val * ExtensionQuery.evaluate n point
            (fun cell => algebraMap BabyBear BabyBear6 (tables.sources column cell)))
          (ExtensionQuery.evaluate n point tables.helper) tables.logicalLength.val (fits tables entry.property)]) := by
  induction jobs with
  | nil => rfl
  | cons tables jobs ih =>
    simp only [truth, List.flatMap_cons, List.attach_cons, List.flatMap_map]
    rw [ScalarLookupExpression.sum_terminal, tables.identity_terminal point (fits tables List.mem_cons_self)]
    exact congrArg (fun tail => _ :: _ :: tail)
      (ih (fun table member => fits table (List.mem_cons_of_mem _ member)))

open OracleProgram (run)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open NativeBabyBearScalarBatch (Statement Proof Terminal verify verifyRounds roundMessages roundStep roundBytes Message)
open NativeBabyBearScalarMeaning (verify_trace healingRoots)
open NativeScalarBatchWire (roundLabel challengeLabel statementLabel)
open NativeFields (babyBearModulus)
open NativeExtensionFields (babyBearBasis)

/-- A false native initial batch claim with a correct terminal evaluation
forces a root hit for the honest lookup polynomials of an actual round. -/
theorem verified_root_hit {n : ℕ} (jobs : List (Tables n))
    (statement : Statement) (proof : Proof) (fuel : ℕ) (parent : Transcript)
    (terminal : Terminal) (world : World)
    (accepted : (run (verify statement proof fuel parent) world).run.1 = some terminal)
    (dimension : ∀ first, statement.infos.val.head? = some first → first.numVariables.val = n)
    (matching : (statement.infos.val.map fun info => info.maxMultiplicands.val) = degrees jobs)
    (wrong : statement.claims.val.map NativeFieldWire.babyExtensionValue ≠ truth jobs [])
    (correct : terminal.expected = truth jobs terminal.point) :
    ∃ (r : ℕ) (before after : Terminal) (index : Usize)
      (packet : NativePrefixCodec.Vector Message) (state : NativeFieldVector.State),
      r < n ∧ index.val = r ∧ roundMessages index proof = some packet ∧
      (run (verifyRounds proof fuel r 0
        ⟨[], statement.claims.val.map NativeFieldWire.babyExtensionValue,
          NativeTranscript.appendBytes parent statementLabel
            (NativeBabyBearScalarBatch.statementBytes statement)⟩) world).run.1 = some before ∧
      (run (roundStep proof fuel r before) world).run.1 = some after ∧
      (NativeFieldVector.driveExecute babyBearModulus fuel (TypedFieldRequest.beginExecute babyBearModulus 6 31
        (NativeTranscript.appendBytes before.transcript roundLabel (roundBytes index packet)) challengeLabel).1 world).1
        = .finished state after.transcript ∧
      TypedFieldRequest.scalarValue babyBearBasis state.values ∈
        healingRoots (degrees jobs) packet.val before.expected (polynomials jobs before.point) := by
  obtain ⟨first, atStart, trace⟩ := verify_trace statement proof fuel parent terminal world accepted
  have size := dimension first atStart
  have fits : ([] : List BabyBear6).length + first.numVariables.val ≤ n := by
    simpa only [List.length_nil, Nat.zero_add, size] using Nat.le_refl n
  have honest (point : List BabyBear6) (pending : point.length < n) (challenge : BabyBear6) :
      HonestRound challenge (statement.infos.val.map fun info => info.maxMultiplicands.val)
        (polynomials jobs point) (truth jobs point) (truth jobs (point ++ [challenge])) := by
    rw [matching]
    exact honest_round jobs point pending challenge
  obtain ⟨r, before, after, index, packet, state, _, upper, numbered, found, priorRun,
    roundRun, sampled, _, _, _, hit⟩ :=
    trace.healing n fits (truth jobs) (polynomials jobs) honest wrong correct
  rw [matching] at hit
  exact ⟨r, before, after, index, packet, state, by simpa only [Nat.zero_add, size] using upper,
    numbered, found, by simpa only [Nat.sub_zero] using priorRun, roundRun, sampled, hit⟩

open NativeBabyBearLookupTerminal (Job sourceElements terminalValue checkJob checkJobs)
open NativeBabyBearLookupProjection (ScalarProjection)
open NativeBabyBearColumnAuthentication (Row)

private theorem compress_evaluations {columns : ℕ} (values weights : Fin columns → BabyBear6) :
    NativeBabyBearLookupTerminal.compress (List.ofFn values) (List.ofFn weights) =
      ∑ column, weights column * values column := by
  induction columns with
  | zero => simp [NativeBabyBearLookupTerminal.compress]
  | succ columns ih =>
    have accumulate (pairs : List (BabyBear6 × BabyBear6)) (initial : BabyBear6) :
        pairs.foldl (fun acc pair => acc + pair.2 * pair.1) initial =
          initial + pairs.foldl (fun acc pair => acc + pair.2 * pair.1) 0 := by
      induction pairs generalizing initial with
      | nil => simp
      | cons pair rest ih =>
        simp only [List.foldl_cons, ih (initial + pair.2 * pair.1), zero_add, add_assoc]
        rw [ih (pair.2 * pair.1)]
    rw [NativeBabyBearLookupTerminal.compress, List.ofFn_succ, List.ofFn_succ, List.zip_cons_cons,
      List.foldl_cons]
    change (((List.ofFn fun i => values i.succ).zip (List.ofFn fun i => weights i.succ)).foldl
      (fun acc pair => acc + pair.2 * pair.1) (0 + weights 0 * values 0)) = _
    rw [zero_add, accumulate, Fin.sum_univ_succ]
    exact congrArg (fun rest => weights 0 * values 0 + rest)
      (ih (fun i => values i.succ) (fun i => weights i.succ))

def Tables.sourceEval {n : ℕ} (tables : Tables n) (point : Fin n → BabyBear6)
    (column : Fin tables.columns) : BabyBear6 :=
  ExtensionQuery.evaluate n point (fun cell => algebraMap BabyBear BabyBear6 (tables.sources column cell))

/-- Build one repetition's tables from the same ordered source slots used
by the terminal guard and the committed helper allocated to that repetition. -/
def Tables.ofJob {n : ℕ} (job : Job) (point : Fin n → BabyBear6)
    (compression : BabyBear6) (source : Usize → Cube n → BabyBear) (helper : Cube n → BabyBear6) : Tables n :=
  { columns := job.sourceSlots.length
    logicalLength := job.logicalLength
    equalityPoint := point
    compression := compression
    reciprocal := job.reciprocal
    sources := fun column => source (job.sourceSlots.get column)
    helper := helper }

private theorem mapM_eq_some_map {A B : Type} (decode : A → Option B) (reference : A → B)
    (entries : List A) (agrees : ∀ entry ∈ entries, decode entry = some (reference entry)) :
    entries.mapM decode = some (entries.map reference) := by
  induction entries with
  | nil => rfl
  | cons entry tail ih =>
    simp [List.mapM_cons, agrees entry List.mem_cons_self,
      ih (fun item member => agrees item (List.mem_cons_of_mem _ member))]

theorem sourceElements_of_reference {n padding : ℕ} (projection : ScalarProjection (6 + padding))
    (point : Fin n → BabyBear6) (values : List Row) (job : Job) (equalityPoint : Fin n → BabyBear6)
    (compression : BabyBear6) (source : Usize → Cube n → BabyBear) (helper : Cube n → BabyBear6)
    (agrees : ∀ slot ∈ job.sourceSlots, values[slot.val]?.bind
      (NativeBabyBearLookupTerminal.sourceElement padding projection) =
      some (ExtensionQuery.evaluate n point (fun cell => algebraMap BabyBear BabyBear6 (source slot cell)))) :
    sourceElements padding projection values job.sourceSlots =
      some (List.ofFn ((Tables.ofJob job equalityPoint compression source helper).sourceEval point)) := by
  unfold sourceElements
  rw [mapM_eq_some_map _ _ _ agrees]
  congr 1
  rw [← List.ofFn_get job.sourceSlots, List.map_ofFn]; rfl

/-- Correct openings give the terminal guard the source evaluations,
helper evaluation, and compression powers used by the honest polynomials. -/
structure JobEvaluation {n padding : ℕ} (projection : ScalarProjection (6 + padding))
    (point : Fin n → BabyBear6) (values : List Row) (tables : Tables n) (job : Job) (helper : BabyBear6) : Prop where
  length : job.logicalLength = tables.logicalLength
  equality : job.equalityPoint = List.ofFn tables.equalityPoint
  reciprocal : job.reciprocal = tables.reciprocal
  weights : job.powers = List.ofFn (fun i : Fin tables.columns => tables.compression ^ i.val)
  sources : sourceElements padding projection values job.sourceSlots = some (List.ofFn (tables.sourceEval point))
  helperValue : helper = ExtensionQuery.evaluate n point tables.helper
  fits : tables.logicalLength.val ≤ 2 ^ n

theorem native_powers_eq (compression : BabyBear6) (columns : ℕ) :
    NativeLookupChallenge.powers compression columns = List.ofFn (fun i : Fin columns => compression ^ i.val) := by
  have same (count : ℕ) (start : BabyBear6) :
      NativeLookupChallenge.powersFrom compression count start = TupleHash.powers compression start count := by
    induction count generalizing start with
    | zero => rfl
    | succ count ih => simp only [NativeLookupChallenge.powersFrom, TupleHash.powers, ih]
  unfold NativeLookupChallenge.powers
  rw [same, TupleHash.powers_eq]
  simp only [one_mul]

/-- Matching the decoded source and helper evaluations constructs the
reference witness consumed by the terminal guard. -/
theorem JobEvaluation.of_reference {n padding : ℕ} (projection : ScalarProjection (6 + padding))
    (point equalityPoint : Fin n → BabyBear6) (values : List Row) (job : Job) (compression advertised : BabyBear6)
    (source : Usize → Cube n → BabyBear) (helper : Cube n → BabyBear6)
    (equality : job.equalityPoint = List.ofFn equalityPoint)
    (weights : job.powers = NativeLookupChallenge.powers compression job.sourceSlots.length)
    (sourceMatches : ∀ slot ∈ job.sourceSlots, values[slot.val]?.bind
      (NativeBabyBearLookupTerminal.sourceElement padding projection) =
      some (ExtensionQuery.evaluate n point (fun cell => algebraMap BabyBear BabyBear6 (source slot cell))))
    (helperMatches : advertised = ExtensionQuery.evaluate n point helper)
    (fits : job.logicalLength.val ≤ 2 ^ n) :
    JobEvaluation projection point values (Tables.ofJob job equalityPoint compression source helper) job advertised := by
  refine ⟨rfl, equality, rfl, ?_,
    sourceElements_of_reference projection point values job equalityPoint compression source helper sourceMatches,
    helperMatches, fits⟩
  exact weights.trans (native_powers_eq compression job.sourceSlots.length)

open NativeBrakedownCalibration (Role left roleVariables)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input)
open NativeBabyBearLookupTerminal (sourceReferenceTable sourceReferenceValue helperReferenceTable)

theorem evaluate_cast {m n : ℕ} (size : m = n) (point : Fin n → BabyBear6)
    (table : Cube m → BabyBear6) :
    ExtensionQuery.evaluate n point (fun cell => table (cast (congrArg Cube size.symm) cell)) =
      ExtensionQuery.evaluate m (fun i => point (Fin.cast size i)) table := by
  cases size
  rfl

/-- Canonical tables for a job, derived from its original registry slots
and the helper root at that repetition. The log selects the commitment
snapshot once for the entire table, independently of the scalar query. -/
def Tables.ofCommitments {n : ℕ} (job : Job) (equalityPoint : Fin n → BabyBear6) (compression : BabyBear6)
    (sourceRole helperRole : Role)
    (isSource : sourceRole = .source ∨ sourceRole = .finalSource)
    (isHelper : helperRole = .helper ∨ helperRole = .finalHelper)
    (sourceSize : 3 + (left .babyBear sourceRole + (roleVariables .babyBear sourceRole - left .babyBear sourceRole)) = n)
    (helperSize : left .babyBear helperRole + (roleVariables .babyBear helperRole - left .babyBear helperRole) = n)
    (registry : NativeDeferredOpeningBatch.State) (dummy helperRoot : Digest)
    (log : MerkleTreeExtractor.QueryLog Input Digest) : Tables n :=
  Tables.ofJob job equalityPoint compression
    (fun slot cell => (registry.sources.val[slot.val]?).elim 0 (fun key =>
      sourceReferenceTable sourceRole isSource dummy key.2 log (cast (congrArg Cube sourceSize.symm) cell)))
    (fun cell => helperReferenceTable helperRole isHelper dummy helperRoot log (cast (congrArg Cube helperSize.symm) cell))

/-- One ordered table per scalar job. The accepted prelude supplies both
option lookups at every job index. -/
def commitmentTables (n : Usize) (jobs : List Job) (roots : List Digest)
    (groups : List (List (List ℕ))) (equalities : List (List ℕ))
    (sourceRole helperRole : Role)
    (isSource : sourceRole = .source ∨ sourceRole = .finalSource)
    (isHelper : helperRole = .helper ∨ helperRole = .finalHelper)
    (sourceSize : 3 + (left .babyBear sourceRole + (roleVariables .babyBear sourceRole - left .babyBear sourceRole)) = n.val)
    (helperSize : left .babyBear helperRole + (roleVariables .babyBear helperRole - left .babyBear helperRole) = n.val)
    (registry : NativeDeferredOpeningBatch.State) (dummy : Digest)
    (log : MerkleTreeExtractor.QueryLog Input Digest) : List (Tables n.val) :=
  List.ofFn fun i : Fin jobs.length =>
    let parameters := (NativeBabyBearLookupPrelude.parametersAt n groups equalities i.val).getD (fun _ => 0, 0)
    Tables.ofCommitments (jobs.get i) parameters.1 parameters.2 sourceRole helperRole isSource isHelper
      sourceSize helperSize registry dummy (roots[i.val]?.getD dummy) log

set_option maxHeartbeats 800000 in
/-- Equality of the selected source and helper words transports a whole job
table between two commitment checkpoints. Unused registry slots play no role. -/
theorem Tables.ofCommitments_eq_of_snapshots {n : ℕ} (job : Job)
    (equalityPoint : Fin n → BabyBear6) (compression : BabyBear6) (sourceRole helperRole : Role)
    (isSource : sourceRole = .source ∨ sourceRole = .finalSource)
    (isHelper : helperRole = .helper ∨ helperRole = .finalHelper)
    (sourceSize : 3 + (left .babyBear sourceRole + (roleVariables .babyBear sourceRole - left .babyBear sourceRole)) = n)
    (helperSize : left .babyBear helperRole + (roleVariables .babyBear helperRole - left .babyBear helperRole) = n)
    (registry : NativeDeferredOpeningBatch.State) (dummy helperRoot : Digest)
    (first later : MerkleTreeExtractor.QueryLog Input Digest)
    (sourceWords : ∀ slot ∈ job.sourceSlots, ∀ key, registry.sources.val[slot.val]? = some key →
      NativeBabyBearColumnChecks.snapshotWord (ClosedByteMachineBabyBearFieldWork.roleGeometry sourceRole)
        dummy key.2 first =
      NativeBabyBearColumnChecks.snapshotWord (ClosedByteMachineBabyBearFieldWork.roleGeometry sourceRole)
        dummy key.2 later)
    (helperWord : NativeBabyBearColumnChecks.snapshotWord
      (ClosedByteMachineBabyBearFieldWork.roleGeometry helperRole) dummy helperRoot first =
      NativeBabyBearColumnChecks.snapshotWord
        (ClosedByteMachineBabyBearFieldWork.roleGeometry helperRole) dummy helperRoot later) :
    Tables.ofCommitments job equalityPoint compression sourceRole helperRole isSource isHelper
      sourceSize helperSize registry dummy helperRoot first =
    Tables.ofCommitments job equalityPoint compression sourceRole helperRole isSource isHelper
      sourceSize helperSize registry dummy helperRoot later := by
  let sources (log : MerkleTreeExtractor.QueryLog Input Digest)
      (column : Fin job.sourceSlots.length) (cell : Cube n) : BabyBear :=
    (registry.sources.val[(job.sourceSlots.get column).val]?).elim 0 (fun key =>
      sourceReferenceTable sourceRole isSource dummy key.2 log (cast (congrArg Cube sourceSize.symm) cell))
  let helper (log : MerkleTreeExtractor.QueryLog Input Digest) (cell : Cube n) : BabyBear6 :=
    helperReferenceTable helperRole isHelper dummy helperRoot log (cast (congrArg Cube helperSize.symm) cell)
  have sourcesEq : sources first = sources later := by
    funext column cell
    dsimp only [sources]
    generalize named : registry.sources.val[(job.sourceSlots.get column).val]? = entry
    cases entry with
    | none => simp only [Option.elim_none]
    | some key =>
      have same := NativeBabyBearLookupTerminal.sourceReferenceTable_eq_of_snapshot sourceRole isSource
        dummy key.2 first later (sourceWords _ (List.get_mem _ column) key named)
      simp only [Option.elim_some, same]
  have helperEq : helper first = helper later := by
    dsimp only [helper]
    rw [NativeBabyBearLookupTerminal.helperReferenceTable_eq_of_snapshot helperRole isHelper
      dummy helperRoot first later helperWord]
  exact congrArg₂ (fun sources helper =>
    Tables.mk job.sourceSlots.length job.logicalLength equalityPoint compression job.reciprocal sources helper)
    sourcesEq helperEq

set_option maxHeartbeats 600000 in
/-- Once the parsed prelude fixes the word lists, job order, and root keys,
snapshot equality fixes the entire ordered table family across histories. -/
theorem commitmentTables_eq_of_snapshots (n : Usize) (jobs : List Job) (roots : List Digest)
    (groups : List (List (List ℕ))) (equalities : List (List ℕ))
    (sourceRole helperRole : Role)
    (isSource : sourceRole = .source ∨ sourceRole = .finalSource)
    (isHelper : helperRole = .helper ∨ helperRole = .finalHelper)
    (sourceSize : 3 + (left .babyBear sourceRole + (roleVariables .babyBear sourceRole - left .babyBear sourceRole)) = n.val)
    (helperSize : left .babyBear helperRole + (roleVariables .babyBear helperRole - left .babyBear helperRole) = n.val)
    (registry otherRegistry : NativeDeferredOpeningBatch.State) (dummy : Digest)
    (first later : MerkleTreeExtractor.QueryLog Input Digest)
    (registered : registry.sources = otherRegistry.sources)
    (sourceWords : ∀ job ∈ jobs, ∀ slot ∈ job.sourceSlots, ∀ key, registry.sources.val[slot.val]? = some key →
      NativeBabyBearColumnChecks.snapshotWord (ClosedByteMachineBabyBearFieldWork.roleGeometry sourceRole)
        dummy key.2 first =
      NativeBabyBearColumnChecks.snapshotWord (ClosedByteMachineBabyBearFieldWork.roleGeometry sourceRole)
        dummy key.2 later)
    (rootCount : jobs.length ≤ roots.length)
    (helperWords : ∀ root ∈ roots, NativeBabyBearColumnChecks.snapshotWord
      (ClosedByteMachineBabyBearFieldWork.roleGeometry helperRole) dummy root first =
      NativeBabyBearColumnChecks.snapshotWord
        (ClosedByteMachineBabyBearFieldWork.roleGeometry helperRole) dummy root later) :
    commitmentTables n jobs roots groups equalities sourceRole helperRole isSource isHelper sourceSize helperSize
      registry dummy first =
    commitmentTables n jobs roots groups equalities sourceRole helperRole isSource isHelper sourceSize helperSize
      otherRegistry dummy later := by
  unfold commitmentTables
  apply congrArg List.ofFn
  funext i
  let job := jobs.get i
  let pair := (NativeBabyBearLookupPrelude.parametersAt n groups equalities i.val).getD (fun _ => 0, 0)
  have inside : i.val < roots.length := i.isLt.trans_le rootCount
  let root := roots[i.val]'inside
  have found : roots[i.val]? = some root := List.getElem?_eq_getElem inside
  simp only [found, Option.getD_some]
  change Tables.ofCommitments job pair.1 pair.2 sourceRole helperRole isSource isHelper sourceSize helperSize
      registry dummy root first =
    Tables.ofCommitments job pair.1 pair.2 sourceRole helperRole isSource isHelper sourceSize helperSize
      otherRegistry dummy root later
  refine (Tables.ofCommitments_eq_of_snapshots job pair.1 pair.2 sourceRole helperRole isSource isHelper
    sourceSize helperSize registry dummy root first later (sourceWords job (List.get_mem _ i))
    (helperWords root (List.get_mem roots ⟨i.val, inside⟩))).trans ?_
  unfold Tables.ofCommitments
  rw [registered]

/-- The commitment references used by the native mismatch tests supply
the guard's reference witness when the original slot claims match. -/
theorem JobEvaluation.of_commitments {n : ℕ} (projection : ScalarProjection 8)
    (point equalityPoint : Fin n → BabyBear6) (values : List Row) (job : Job)
    (compression advertised : BabyBear6) (sourceRole helperRole : Role)
    (isSource : sourceRole = .source ∨ sourceRole = .finalSource)
    (isHelper : helperRole = .helper ∨ helperRole = .finalHelper)
    (sourceSize : 3 + (left .babyBear sourceRole + (roleVariables .babyBear sourceRole - left .babyBear sourceRole)) = n)
    (helperSize : left .babyBear helperRole + (roleVariables .babyBear helperRole - left .babyBear helperRole) = n)
    (registry : NativeDeferredOpeningBatch.State) (dummy helperRoot : Digest)
    (log : MerkleTreeExtractor.QueryLog Input Digest)
    (equality : job.equalityPoint = List.ofFn equalityPoint)
    (weights : job.powers = NativeLookupChallenge.powers compression job.sourceSlots.length)
    (sourceMatches : ∀ slot ∈ job.sourceSlots, ∃ key, registry.sources.val[slot.val]? = some key ∧
      values[slot.val]?.bind (NativeBabyBearLookupTerminal.sourceElement 2 projection) =
        some (sourceReferenceValue sourceRole isSource dummy key.2 log (fun i => point (Fin.cast sourceSize i))))
    (helperMatches : advertised = ExtensionQuery.evaluate _ (fun i => point (Fin.cast helperSize i))
      (helperReferenceTable helperRole isHelper dummy helperRoot log))
    (fits : job.logicalLength.val ≤ 2 ^ n) :
    JobEvaluation (padding := 2) projection point values
      (Tables.ofCommitments job equalityPoint compression sourceRole helperRole isSource isHelper
        sourceSize helperSize registry dummy helperRoot log) job advertised := by
  unfold Tables.ofCommitments
  refine JobEvaluation.of_reference (padding := 2) projection point equalityPoint values job compression advertised _ _
    equality weights ?_ ?_ fits
  · intro slot member
    obtain ⟨key, registered, matched⟩ := sourceMatches slot member
    simp only [registered, Option.elim_some]
    rw [evaluate_cast sourceSize point (fun cell => algebraMap BabyBear BabyBear6
      (sourceReferenceTable sourceRole isSource dummy key.2 log cell))]
    exact matched
  · rw [evaluate_cast helperSize]
    exact helperMatches

/-- A terminal equation can be checked against the reconstructed tables
after source substitution, even when individual source rows are not compared. -/
theorem truth_of_terminal_reference {n : ℕ}
    (point : Fin n → BabyBear6) (tables : Tables n) (job : Job) (helper sum identity : BabyBear6)
    (logical : job.logicalLength = tables.logicalLength)
    (equality : job.equalityPoint = List.ofFn tables.equalityPoint)
    (reciprocal : job.reciprocal = tables.reciprocal)
    (weights : job.powers = List.ofFn (fun i : Fin tables.columns => tables.compression ^ i.val))
    (helperValue : helper = ExtensionQuery.evaluate n point tables.helper)
    (fits : tables.logicalLength.val ≤ 2 ^ n) (shift : n < 64)
    (helperSum : sum = helper)
    (accepted : terminalValue (List.ofFn point) job (List.ofFn (tables.sourceEval point)) helper = some identity) :
    [sum, identity] = truth [tables] (List.ofFn point) := by
  rcases job with ⟨count, slots, powers, r, eq⟩
  dsimp only at logical equality reciprocal weights
  subst count eq r powers
  rw [NativeBabyBearLookupTerminal.terminalValue_field _ _ _ _ _ _ _ _
      (by simp only [List.length_ofFn]) shift fits, compress_evaluations, helperValue] at accepted
  simp only [truth, List.flatMap_cons, List.flatMap_nil, List.append_nil, ScalarLookupExpression.sum_terminal,
    tables.identity_terminal point fits]
  rw [helperSum, helperValue, ← Option.some.inj accepted]
  rfl

set_option maxHeartbeats 800000 in
/-- The source-substitution test uses the evaluations of the corresponding
root-indexed job tables, in original source-slot order. -/
theorem Tables.ofCommitments_source_eval {n : ℕ} (job : Job) (point equalityPoint : Fin n → BabyBear6)
    (compression : BabyBear6) (sourceRole helperRole : Role)
    (isSource : sourceRole = .source ∨ sourceRole = .finalSource)
    (isHelper : helperRole = .helper ∨ helperRole = .finalHelper)
    (sourceSize : 3 + (left .babyBear sourceRole + (roleVariables .babyBear sourceRole - left .babyBear sourceRole)) = n)
    (helperSize : left .babyBear helperRole + (roleVariables .babyBear helperRole - left .babyBear helperRole) = n)
    (registry : NativeDeferredOpeningBatch.State) (dummy helperRoot : Digest)
    (log : MerkleTreeExtractor.QueryLog Input Digest)
    (registered : ∀ slot ∈ job.sourceSlots, ∃ key, registry.sources.val[slot.val]? = some key) :
    List.ofFn ((Tables.ofCommitments job equalityPoint compression sourceRole helperRole isSource isHelper
      sourceSize helperSize registry dummy helperRoot log).sourceEval point) =
      job.sourceSlots.map (NativeBabyBearLookupTerminal.registrySourceValue sourceRole isSource dummy log
        (fun i => point (Fin.cast sourceSize i)) registry) := by
  conv_rhs => rw [← List.ofFn_get job.sourceSlots, List.map_ofFn]
  apply congrArg List.ofFn
  funext column
  change Fin job.sourceSlots.length at column
  let slot := job.sourceSlots.get column
  obtain ⟨key, present⟩ := registered slot (List.get_mem _ column)
  change ExtensionQuery.evaluate n point (fun cell => algebraMap BabyBear BabyBear6
    ((registry.sources.val[slot.val]?).elim 0 (fun key => sourceReferenceTable sourceRole isSource dummy key.2 log
      (cast (congrArg Cube sourceSize.symm) cell)))) =
      NativeBabyBearLookupTerminal.registrySourceValue sourceRole isSource dummy log
        (fun i => point (Fin.cast sourceSize i)) registry slot
  rw [NativeBabyBearLookupTerminal.registrySourceValue_at _ _ _ _ _ _ _ _ present]
  simp only [present, Option.elim_some]
  exact evaluate_cast sourceSize point (fun cell => algebraMap BabyBear BabyBear6
    (sourceReferenceTable sourceRole isSource dummy key.2 log cell))

theorem JobEvaluation.checked_truth {n padding : ℕ} {projection : ScalarProjection (6 + padding)}
    {point : Fin n → BabyBear6} {values : List Row} {tables : Tables n} {job : Job}
    {helper sum identity : BabyBear6}
    (evaluated : JobEvaluation projection point values tables job helper)
    (shift : n < 64)
    (checked : checkJob padding projection (List.ofFn point) values job helper sum identity = true) :
    [sum, identity] = truth [tables] (List.ofFn point) := by
  obtain ⟨helperSum, sources, selected, accepted⟩ :=
    NativeBabyBearLookupTerminal.checkJob_sound padding projection (List.ofFn point) values job helper sum identity checked
  have sameSources := Option.some.inj (selected.symm.trans evaluated.sources)
  subst sources
  exact truth_of_terminal_reference point tables job helper sum identity evaluated.length evaluated.equality
    evaluated.reciprocal evaluated.weights evaluated.helperValue evaluated.fits shift helperSum accepted

theorem checked_truth {n padding : ℕ} (projection : ScalarProjection (6 + padding))
    (point : Fin n → BabyBear6) (values : List Row) (tables : List (Tables n))
    (jobs : List Job) (helpers claims : List BabyBear6)
    (evaluated : List.Forall₂ (fun table (pair : Job × BabyBear6) =>
      JobEvaluation projection point values table pair.1 pair.2) tables (jobs.zip helpers))
    (shift : n < 64)
    (checked : checkJobs padding projection (List.ofFn point) values jobs helpers claims = true) :
    claims = truth tables (List.ofFn point) := by
  induction jobs generalizing tables helpers claims with
  | nil =>
    cases helpers <;> cases claims <;> simp only [checkJobs] at checked
    · cases evaluated
      rfl
    all_goals contradiction
  | cons job jobs ih =>
    cases helpers with
    | nil => contradiction
    | cons helper helpers =>
      cases claims with
      | nil => contradiction
      | cons sum remainder =>
        cases remainder with
        | nil => contradiction
        | cons identity claims =>
          simp only [checkJobs, Bool.and_eq_true] at checked
          cases evaluated with
          | @cons table _ remaining _ head tail =>
            have first := head.checked_truth shift checked.1
            have rest := ih remaining helpers claims tail checked.2
            change [sum, identity] ++ claims = truth [table] (List.ofFn point) ++ truth remaining (List.ofFn point)
            exact congrArg₂ List.append first rest

/-- When the authenticated opening evaluations match the underlying tables,
the actual accepted terminal guard returns the honest batch claims. -/
theorem guard_checked_truth {n : ℕ} (helperPadding sourcePadding sourceVars : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (jobs : List Job) (advertised : List NativeFieldWire.BabyExtension) (values : List Row)
    (terminal : Terminal) (inputs : NativeBabyBearLookupProjection.OpeningInputs (6 + sourcePadding))
    (accepted : NativeBabyBearLookupTerminal.guardOpeningInputs helperPadding sourcePadding sourceVars
      helperFits sourceFits jobs advertised values terminal = some inputs)
    (tables : List (Tables n)) (point : Fin n → BabyBear6) (samePoint : terminal.point = List.ofFn point)
    (evaluated : List.Forall₂ (fun table (pair : Job × BabyBear6) =>
      JobEvaluation inputs.source point values table pair.1 pair.2)
      tables (jobs.zip (advertised.map NativeFieldWire.babyExtensionValue)))
    (shift : n < 64) :
    terminal.expected = truth tables terminal.point := by
  have checked := (NativeBabyBearLookupTerminal.guardOpeningInputs_checked helperPadding sourcePadding
    sourceVars helperFits sourceFits jobs advertised values terminal inputs accepted).1
  rw [samePoint] at checked ⊢
  exact checked_truth inputs.source point values tables jobs _ terminal.expected evaluated shift checked

end

end FormalProof4FHE.HasteBoots.NativeBabyBearLookupPolynomial
