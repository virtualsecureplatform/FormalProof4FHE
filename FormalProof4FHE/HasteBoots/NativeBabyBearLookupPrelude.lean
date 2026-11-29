module

public import FormalProof4FHE.HasteBoots.NativeBabyBearLookupTerminal
public import FormalProof4FHE.HasteBoots.NativeLookupEquality
public import FormalProof4FHE.HasteBoots.LookupReceiptBatchLineage
public import FormalProof4FHE.HasteBoots.LookupBatchReceiptLogs
public import FormalProof4FHE.HasteBoots.LookupConsumedBatch
public import FormalProof4FHE.HasteBoots.NativeLookupDrawHistory
public import FormalProof4FHE.HasteBoots.HelperRootsBoundary
public import FormalProof4FHE.HasteBoots.RootSafeEquality
public import FormalProof4FHE.HasteBoots.EqualityReceiptLineage
public import FormalProof4FHE.HasteBoots.EqualityReceiptLogs
public import FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead
public import FormalProof4FHE.HasteBoots.NativeTranscriptFraming
public import FormalProof4FHE.HasteBoots.OriginalReceiptSegmentation
public import FormalProof4FHE.HasteBoots.NativeBabyBearScalarKey
public import FormalProof4FHE.HasteBoots.NativeFinalColumnWork
import all Init.Data.String.Defs

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearLookupPrelude

open NativeExtensionFields (BabyBear6 babyBearBasis)
open NativeFields (babyBearModulus)
open NativeFieldRepresentation (babyValue babyOfValue)
open NativeBabyBearColumnAuthentication (Row)
open NativeFieldWire (BabyExtension)
open NativeRootMessage (Digest)
open NativeUsizeMessage (Usize)
open NativeTranscript (Transcript)
open NativeBabyBearScalarBatch (Statement Proof)
open NativeBabyBearLookupTerminal (Job)
open OracleProgram (Program bind run)
open InputIndexedOracle (World)

noncomputable section

structure Request where
  sourceSlots : List Usize
  logicalLength : Usize
  repetitions : ℕ
  table : List Row
  multiplicities : Row

def Request.sample (request : Request) : NativeLookupBatch.Request babyBearModulus :=
  ⟨request.sourceSlots.length, request.table.map (fun row => row.val.map babyValue), request.repetitions⟩

def schedule (requests : NativePrefixCodec.Vector Request) : List (NativeLookupBatch.Action babyBearModulus) :=
  NativeLookupBatch.schedule requests.property.le (fun slot => (requests.val.get slot).sample)

def encode (value : BabyBear6) : BabyExtension :=
  fun i => babyOfValue (babyBearBasis.equivFun value i)

theorem encode_value (value : BabyBear6) : NativeFieldWire.babyExtensionValue (encode value) = value := by
  apply babyBearBasis.equivFun.injective
  funext i
  rw [NativeFieldWire.babyExtension_coordinate, encode, NativeFieldRepresentation.babyValue_ofValue]

/-- Use the accepted reciprocal and the exact compressed table from its
completed challenge. The public multiplicity dot product retains table order. -/
def tableSum (request : Request) (reciprocal : BabyBear6) (table : List BabyBear6) : BabyBear6 :=
  (table.zip request.multiplicities.val).foldl
    (fun acc (entry, count) => acc + (reciprocal + entry)⁻¹ *
      algebraMap (ZMod babyBearModulus) BabyBear6 (babyValue count)) 0

def equationPair (n : Usize) (request : Request) : List NativeScalarBatchWire.Info :=
  [⟨⟨1, by decide⟩, n⟩, ⟨if request.logicalLength.val = 2 ^ n.val then ⟨3, by decide⟩ else ⟨4, by decide⟩, n⟩]

structure Equation where
  infos : List NativeScalarBatchWire.Info
  claims : List BabyExtension
  job : Job

def equation (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (completed : NativeLookupBatch.Completed babyBearModulus BabyBear6)
    (equality : NativeLookupEquality.Draw n.val BabyBear6) : Option Equation := do
  let request ← requests.val[completed.job.ordinal.val]?
  match completed.selection.control with
  | .finished _ reciprocal powers table _ =>
    some ⟨equationPair n request, [encode (tableSum request reciprocal table), encode 0],
      ⟨request.logicalLength, request.sourceSlots, powers, reciprocal, List.ofFn equality.point⟩⟩
  | _ => none

/-- A finished repetition's first and final coefficient vectors recover
the compression and accepted reciprocal. All intervening draws were rejected. -/
theorem finished_coefficients (entry : NativeLookupBatch.Completed babyBearModulus BabyBear6)
    (valid : NativeLookupBatch.GoodSelection babyBearBasis entry.job entry.selection)
    (roles : NativeLookupDrawHistory.Roles entry.selection)
    {compression reciprocal : BabyBear6} {powers table : List BabyBear6} {next : Transcript}
    (finished : entry.selection.control = .finished compression reciprocal powers table next) :
    let words := entry.selection.draws.map (fun draw => draw.coefficients.values)
    words.head?.map (TypedFieldRequest.scalarValue babyBearBasis) = some compression ∧
    words.getLast?.map (TypedFieldRequest.scalarValue babyBearBasis) = some reciprocal ∧
    powers = NativeLookupChallenge.powers compression entry.job.request.width ∧
    table = entry.job.request.rows.map (NativeLookupChallenge.compress powers) := by
  have ordered := roles
  unfold NativeLookupDrawHistory.Roles at ordered
  rw [finished] at ordered
  obtain ⟨first, middle, last, draws, y, r, _, _, _⟩ := ordered
  have firstValue := (valid.1.2 first (by rw [draws]; exact List.mem_cons_self)).2.2
  have lastValue := (valid.1.2 last (by rw [draws]; simp)).2.2
  have selection := valid.2.1
  unfold NativeLookupChallenge.SelectionValid at selection
  rw [finished] at selection
  refine ⟨?_, ?_, selection.1, selection.2.1⟩
  · simp only [draws, List.map_cons, List.head?_cons, Option.map_some]
    exact congrArg some (firstValue.symm.trans y)
  · rw [draws, ← List.cons_append, List.map_append]
    change Option.map (TypedFieldRequest.scalarValue babyBearBasis)
      ((first.coefficients.values :: middle.map (fun draw => draw.coefficients.values)) ++
        [last.coefficients.values]).getLast? = some reciprocal
    rw [List.getLast?_append_of_ne_nil _ (show [last.coefficients.values] ≠ [] from by simp)]
    exact congrArg some (lastValue.symm.trans r)

theorem equation_eq_of_coefficients (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (left right : NativeLookupBatch.Completed babyBearModulus BabyBear6)
    (leftDraw rightDraw : NativeLookupEquality.Draw n.val BabyBear6)
    (job : left.job = right.job)
    (leftValid : NativeLookupBatch.GoodSelection babyBearBasis left.job left.selection)
    (rightValid : NativeLookupBatch.GoodSelection babyBearBasis right.job right.selection)
    (leftDone : NativeLookupBatch.Terminal left.selection) (rightDone : NativeLookupBatch.Terminal right.selection)
    (leftRoles : NativeLookupDrawHistory.Roles left.selection)
    (rightRoles : NativeLookupDrawHistory.Roles right.selection)
    (words : left.selection.draws.map (fun draw => draw.coefficients.values) =
      right.selection.draws.map (fun draw => draw.coefficients.values))
    (leftPoint : leftDraw.point = TypedFieldVector.value babyBearBasis n.val leftDraw.coefficients.values)
    (rightPoint : rightDraw.point = TypedFieldVector.value babyBearBasis n.val rightDraw.coefficients.values)
    (pointWords : leftDraw.coefficients.values = rightDraw.coefficients.values) :
    equation n requests left leftDraw = equation n requests right rightDraw := by
  have pointEq : leftDraw.point = rightDraw.point := by rw [leftPoint, rightPoint, pointWords]
  unfold NativeLookupBatch.Terminal at leftDone rightDone
  cases l : left.selection.control <;> rw [l] at leftDone <;> try contradiction
  cases r : right.selection.control <;> rw [r] at rightDone <;> try contradiction
  obtain ⟨leftFirst, leftLast, leftPowers, leftTable⟩ := finished_coefficients left leftValid leftRoles l
  obtain ⟨rightFirst, rightLast, rightPowers, rightTable⟩ := finished_coefficients right rightValid rightRoles r
  rw [words] at leftFirst leftLast
  have compression := Option.some.inj (leftFirst.symm.trans rightFirst)
  have reciprocal := Option.some.inj (leftLast.symm.trans rightLast)
  have powersEq := leftPowers.trans (by rw [compression, job, ← rightPowers])
  have tableEq := leftTable.trans (by rw [powersEq, job, ← rightTable])
  simp only [equation, l, r, job, pointEq, reciprocal, powersEq, tableEq]

def equations (n : Usize) (requests : NativePrefixCodec.Vector Request) :
    List (NativeLookupBatch.Completed babyBearModulus BabyBear6) →
    List (NativeLookupEquality.Draw n.val BabyBear6) → Option (List Equation)
  | [], [] => some []
  | completed :: later, draw :: draws => do
    let first ← equation n requests completed draw
    let rest ← equations n requests later draws
    some (first :: rest)
  | _, _ => none

theorem equations_eq_of_coefficients (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (left right : List (NativeLookupBatch.Completed babyBearModulus BabyBear6))
    (leftDraws rightDraws : List (NativeLookupEquality.Draw n.val BabyBear6))
    (jobs : left.map NativeLookupBatch.Completed.job = right.map NativeLookupBatch.Completed.job)
    (words : left.map (fun entry => entry.selection.draws.map (fun draw => draw.coefficients.values)) =
      right.map (fun entry => entry.selection.draws.map (fun draw => draw.coefficients.values)))
    (pointWords : leftDraws.map (fun draw => draw.coefficients.values) =
      rightDraws.map (fun draw => draw.coefficients.values))
    (leftValid : ∀ entry ∈ left, NativeLookupBatch.GoodSelection babyBearBasis entry.job entry.selection ∧
      NativeLookupBatch.Terminal entry.selection ∧ NativeLookupDrawHistory.Roles entry.selection)
    (rightValid : ∀ entry ∈ right, NativeLookupBatch.GoodSelection babyBearBasis entry.job entry.selection ∧
      NativeLookupBatch.Terminal entry.selection ∧ NativeLookupDrawHistory.Roles entry.selection)
    (leftPoint : ∀ draw ∈ leftDraws, draw.point = TypedFieldVector.value babyBearBasis n.val draw.coefficients.values)
    (rightPoint : ∀ draw ∈ rightDraws, draw.point = TypedFieldVector.value babyBearBasis n.val draw.coefficients.values) :
    equations n requests left leftDraws = equations n requests right rightDraws := by
  induction left generalizing right leftDraws rightDraws with
  | nil =>
    cases right
    · cases leftDraws <;> cases rightDraws <;> first | rfl | contradiction
    · contradiction
  | cons l ls ih =>
    cases right with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨job, jobs⟩ := List.cons.inj jobs
      obtain ⟨head, words⟩ := List.cons.inj words
      cases leftDraws with
      | nil =>
        cases rightDraws <;> first | rfl | contradiction
      | cons lp lps =>
        cases rightDraws with
        | nil => contradiction
        | cons rp rps =>
          obtain ⟨point, pointWords⟩ := List.cons.inj pointWords
          obtain ⟨lv, ld, lr⟩ := leftValid l List.mem_cons_self
          obtain ⟨rv, rd, rr⟩ := rightValid r List.mem_cons_self
          rw [equations, equations, equation_eq_of_coefficients n requests l r lp rp job lv rv ld rd lr rr head
            (leftPoint lp List.mem_cons_self) (rightPoint rp List.mem_cons_self) point,
            ih rs lps rps jobs words pointWords
              (fun entry present => leftValid entry (List.mem_cons_of_mem _ present))
              (fun entry present => rightValid entry (List.mem_cons_of_mem _ present))
              (fun draw present => leftPoint draw (List.mem_cons_of_mem _ present))
              (fun draw present => rightPoint draw (List.mem_cons_of_mem _ present))]

structure Ready where
  statement : Statement
  jobs : List Job
  transcript : Transcript

def assemble (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (completed : List (NativeLookupBatch.Completed babyBearModulus BabyBear6))
    (equality : NativeLookupEquality.Machine n.val BabyBear6) : Option Ready := do
  if equality.remaining ≠ 0 then none else
    let items ← equations n requests completed equality.draws
    let infos := items.flatMap Equation.infos
    let claims := items.flatMap Equation.claims
    if fits : infos.length < 2 ^ 64 ∧ claims.length < 2 ^ 64 then
      some ⟨⟨⟨infos, fits.1⟩, ⟨claims, fits.2⟩⟩, items.map Equation.job, equality.transcript⟩
    else none

/-- From the bound algebra child, run the ordered compression and
reciprocal sampler, absorb helper roots, then sample equality points.
Suspended prefixes cannot enter the scalar verifier. -/
def prepare (n : Usize) (requests : NativePrefixCodec.Vector Request) (roots : NativePrefixCodec.Vector Digest)
    (lookupFuel equalityFuel : ℕ) (child : Transcript) : Program (Option Ready) :=
  if roots.val.length = (requests.val.map Request.repetitions).sum &&
      requests.val.all (fun request => decide (request.table.length = request.multiplicities.val.length)) then
    bind (NativeLookupBatch.steps babyBearBasis 31 lookupFuel (NativeLookupBatch.initial (schedule requests) child))
      fun machine => match machine.control with
      | .finished next => bind (NativeLookupEquality.request babyBearBasis 31 n.val equalityFuel next roots.val roots.property)
          fun equality => .pure (assemble n requests machine.completed equality)
      | _ => .pure none
  else .pure none

/-- A produced equation contains exactly the independent sum and identity
slots for the original request and the actual equality draw. -/
theorem equation_spec (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (completed : NativeLookupBatch.Completed babyBearModulus BabyBear6)
    (equality : NativeLookupEquality.Draw n.val BabyBear6) (output : Equation)
    (built : equation n requests completed equality = some output) :
    ∃ request y reciprocal powers table transcript,
      requests.val[completed.job.ordinal.val]? = some request ∧
      completed.selection.control = .finished y reciprocal powers table transcript ∧
      output.infos = equationPair n request ∧
      output.claims = [encode (tableSum request reciprocal table), encode 0] ∧
      output.job = ⟨request.logicalLength, request.sourceSlots, powers, reciprocal, List.ofFn equality.point⟩ := by
  obtain ⟨request, selected, built⟩ := Option.bind_eq_some_iff.mp built
  split at built
  · rename_i y reciprocal powers table transcript finished
    cases Option.some.inj built
    exact ⟨request, y, reciprocal, powers, table, transcript, selected, finished, rfl, rfl, rfl⟩
  · contradiction

theorem equations_count (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (completed : List (NativeLookupBatch.Completed babyBearModulus BabyBear6))
    (draws : List (NativeLookupEquality.Draw n.val BabyBear6)) (items : List Equation)
    (built : equations n requests completed draws = some items) :
    items.length = completed.length ∧ items.length = draws.length ∧
      (items.flatMap Equation.infos).length = 2 * items.length ∧
      (items.flatMap Equation.claims).length = 2 * items.length := by
  induction completed generalizing draws items with
  | nil =>
    cases draws with
    | nil =>
      cases Option.some.inj built
      simp
    | cons => contradiction
  | cons completed later ih =>
    cases draws with
    | nil => contradiction
    | cons draw draws =>
      obtain ⟨first, firstBuilt, result⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨rest, restBuilt, same⟩ := Option.bind_eq_some_iff.mp result
      cases Option.some.inj same
      obtain ⟨_, _, _, _, _, _, _, _, infos, claims, _⟩ := equation_spec n requests completed draw first firstBuilt
      obtain ⟨restJobs, restDraws, restInfos, restClaims⟩ := ih draws rest restBuilt
      simp only [List.flatMap_cons, List.length_append, infos, claims, equationPair, List.length_cons, List.length_nil]
      omega

theorem equations_at (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (completed : List (NativeLookupBatch.Completed babyBearModulus BabyBear6))
    (draws : List (NativeLookupEquality.Draw n.val BabyBear6)) (items : List Equation)
    (built : equations n requests completed draws = some items)
    (index : ℕ) (item : Equation) (named : items[index]? = some item) :
    ∃ entry draw, completed[index]? = some entry ∧ draws[index]? = some draw ∧
      equation n requests entry draw = some item := by
  induction completed generalizing draws items index with
  | nil =>
    cases draws with
    | nil =>
      change some [] = some items at built
      cases Option.some.inj built
      contradiction
    | cons => contradiction
  | cons first rest ih =>
    cases draws with
    | nil => contradiction
    | cons draw later =>
      simp only [equations] at built
      obtain ⟨head, computed, bound⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨tail, continued, bound⟩ := Option.bind_eq_some_iff.mp bound
      cases Option.some.inj bound
      cases index with
      | zero =>
        cases Option.some.inj named
        exact ⟨first, draw, rfl, rfl, computed⟩
      | succ index =>
        exact ih later tail continued index named

theorem assemble_counts (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (completed : List (NativeLookupBatch.Completed babyBearModulus BabyBear6))
    (equality : NativeLookupEquality.Machine n.val BabyBear6) (ready : Ready)
    (accepted : assemble n requests completed equality = some ready) :
    equality.remaining = 0 ∧ ready.transcript = equality.transcript ∧
      ready.jobs.length = completed.length ∧ ready.jobs.length = equality.draws.length ∧
      ready.statement.infos.val.length = 2 * ready.jobs.length ∧
      ready.statement.claims.val.length = 2 * ready.jobs.length := by
  unfold assemble at accepted
  split at accepted
  · contradiction
  · rename_i complete
    obtain ⟨items, built, checked⟩ := Option.bind_eq_some_iff.mp accepted
    dsimp only at checked
    split at checked
    · cases Option.some.inj checked
      obtain ⟨jobs, draws, infos, claims⟩ := equations_count n requests completed equality.draws items built
      exact ⟨not_ne_iff.mp complete, rfl, by simpa only [List.length_map] using jobs,
        by simpa only [List.length_map] using draws, by simpa only [List.length_map] using infos,
        by simpa only [List.length_map] using claims⟩
    · contradiction

/-- A successful prelude supplies the actual completed sampler, its fixed
job order, and the equality machine started from that sampler's transcript. -/
theorem prepare_origin (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel : ℕ) (child : Transcript)
    (world : World) (ready : Ready)
    (accepted : (run (prepare n requests roots lookupFuel equalityFuel child) world).run.1 = some ready) :
    let machine := (run (NativeLookupBatch.steps babyBearBasis 31 lookupFuel
      (NativeLookupBatch.initial (schedule requests) child)) world).run.1
    ∃ next,
      machine.control = .finished next ∧
      machine.completed.map (fun entry => entry.job) = NativeLookupBatch.jobs (schedule requests) ∧
      let equality := (run (NativeLookupEquality.request babyBearBasis 31 n.val equalityFuel
        next roots.val roots.property) world).run.1
      assemble n requests machine.completed equality = some ready := by
  intro machine
  unfold prepare at accepted
  split at accepted
  · simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    change (run (match machine.control with
      | .finished next => bind (NativeLookupEquality.request babyBearBasis 31 n.val equalityFuel next roots.val roots.property)
          fun equality => .pure (assemble n requests machine.completed equality)
      | _ => .pure none) world).run.1 = some ready at accepted
    cases finished : machine.control with
    | ready todo transcript =>
      rw [finished] at accepted
      contradiction
    | sampling job todo selection =>
      rw [finished] at accepted
      contradiction
    | finished next =>
      rw [finished] at accepted
      simp only [OracleProgram.run_bind, ObservationReplay.run_bind, OracleProgram.run,
        CanonicalTranscriptSampler.run_pure] at accepted
      have ordered : machine.completed.map (fun entry => entry.job) = NativeLookupBatch.jobs (schedule requests) := by
        unfold machine at finished ⊢
        rw [NativeLookupBatch.run_steps] at finished ⊢
        exact NativeLookupBatch.finished_jobs babyBearBasis 31 lookupFuel (schedule requests) child world next finished
      exact ⟨next, rfl, ordered, accepted⟩
  · contradiction

theorem schedule_request_at (requests : NativePrefixCodec.Vector Request)
    (job : NativeLookupBatch.Job babyBearModulus)
    (member : job ∈ NativeLookupBatch.jobs (schedule requests)) :
    ∃ request, requests.val[job.ordinal.val]? = some request ∧ job.request = request.sample := by
  unfold NativeLookupBatch.jobs schedule NativeLookupBatch.schedule at member
  obtain ⟨action, before, same⟩ := List.mem_filterMap.mp member
  cases action with
  | request => contradiction
  | sample tagged =>
    cases Option.some.inj same
    obtain ⟨group, present, inGroup⟩ := List.mem_flatten.mp before
    obtain ⟨index, generates⟩ := List.mem_ofFn.mp present
    subst group
    simp only [List.mem_cons] at inGroup
    rcases inGroup with impossible | included
    · contradiction
    · obtain ⟨repetition, same⟩ := List.mem_ofFn.mp included
      cases same
      exact ⟨requests.val.get index, List.getElem?_eq_getElem index.isLt, rfl⟩

/-- Decode the actual compression and equality point from the first
compression draw and the corresponding equality draw. -/
def parametersAt (n : Usize) (groups : List (List (List ℕ))) (equalities : List (List ℕ))
    (index : ℕ) : Option ((Fin n.val → BabyBear6) × BabyBear6) := do
  let group ← groups[index]?
  let first ← group.head?
  let equality ← equalities[index]?
  pure (TypedFieldVector.value babyBearBasis n.val equality, TypedFieldRequest.scalarValue babyBearBasis first)

/-- The accepted prelude determines a job's compression and equality
point from the sampler entries at the same ordinal as its helper root. -/
theorem prepare_job_parameters_at (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel : ℕ) (child : Transcript)
    (world : World) (ready : Ready)
    (accepted : (run (prepare n requests roots lookupFuel equalityFuel child) world).run.1 = some ready)
    (index : ℕ) (job : Job) (atJob : ready.jobs[index]? = some job) :
    let machine := (NativeLookupBatch.execute babyBearBasis 31 lookupFuel
      (NativeLookupBatch.initial (schedule requests) child) world).1
    ∃ next, machine.control = .finished next ∧
      ∃ (equalityPoint : Fin n.val → BabyBear6) (compression : BabyBear6),
      parametersAt n
        (machine.completed.map fun entry => entry.selection.draws.map fun draw => draw.coefficients.values)
        ((run (NativeLookupEquality.request babyBearBasis 31 n.val equalityFuel next
          roots.val roots.property) world).run.1.draws.map fun draw => draw.coefficients.values) index =
        some (equalityPoint, compression) ∧
      job.equalityPoint = List.ofFn equalityPoint ∧
      job.powers = NativeLookupChallenge.powers compression job.sourceSlots.length := by
  obtain ⟨next, done, ordered, assembled⟩ := prepare_origin n requests roots lookupFuel equalityFuel child world ready accepted
  rw [NativeLookupBatch.run_steps] at done ordered assembled
  let machine := (NativeLookupBatch.execute babyBearBasis 31 lookupFuel
    (NativeLookupBatch.initial (schedule requests) child) world).1
  let equality := (run (NativeLookupEquality.request babyBearBasis 31 n.val equalityFuel
    next roots.val roots.property) world).run.1
  change assemble n requests machine.completed equality = some ready at assembled
  unfold assemble at assembled
  split at assembled
  · contradiction
  · obtain ⟨items, built, result⟩ := Option.bind_eq_some_iff.mp assembled
    dsimp only at result
    split at result
    · cases Option.some.inj result
      change (items.map Equation.job)[index]? = some job at atJob
      rw [List.getElem?_map] at atJob
      cases itemAt : items[index]? with
      | none => rw [itemAt] at atJob; contradiction
      | some item =>
        rw [itemAt, Option.map_some] at atJob
        cases Option.some.inj atJob
        obtain ⟨entry, draw, entryAt, drawAt, computed⟩ :=
          equations_at n requests machine.completed equality.draws items built index item itemAt
        obtain ⟨request, compression, reciprocal, powers, table, transcript, requestAt, finished, _, _, jobEq⟩ :=
          equation_spec n requests entry draw item computed
        have entryMember := List.mem_of_getElem? entryAt
        have scheduled : entry.job ∈ NativeLookupBatch.jobs (schedule requests) := by
          rw [← ordered]
          exact List.mem_map.mpr ⟨entry, entryMember, rfl⟩
        obtain ⟨scheduledRequest, named, same⟩ := schedule_request_at requests entry.job scheduled
        cases Option.some.inj (named.symm.trans requestAt)
        have valid := NativeLookupBatch.execute_valid babyBearBasis 31 lookupFuel _ world
          (NativeLookupBatch.initial_valid babyBearBasis (schedule requests) child)
        have roles := NativeLookupDrawHistory.completed_roles babyBearBasis 31 lookupFuel (schedule requests) child
          world entry entryMember
        have first := (finished_coefficients entry (valid.2 entry entryMember).1 roles finished).1
        have validDraws := NativeLookupEquality.request_valid babyBearBasis 31 n.val equalityFuel
          next roots.val roots.property world
        have drawPoint := (validDraws.2 draw (List.mem_of_getElem? drawAt)).2.2
        have selected := (valid.2 entry entryMember).1.2.1
        unfold NativeLookupChallenge.SelectionValid at selected
        rw [finished] at selected
        refine ⟨next, done, draw.point, compression, ?_, by rw [jobEq], ?_⟩
        · change parametersAt n
            (machine.completed.map fun entry => entry.selection.draws.map fun draw => draw.coefficients.values)
            (equality.draws.map fun draw => draw.coefficients.values) index = some (draw.point, compression)
          unfold parametersAt
          simp only [List.getElem?_map, entryAt, drawAt, Option.map_some, Option.bind_eq_bind, Option.bind_some]
          cases head : (entry.selection.draws.map fun draw => draw.coefficients.values).head? with
          | none => rw [head] at first; contradiction
          | some raw =>
            rw [head, Option.map_some] at first
            simp only [Option.bind_some, drawPoint, Option.some.inj first]
            rfl
        · rw [jobEq]
          rw [same] at selected
          exact selected.1
    · contradiction

/-- The prelude's public scalar infos follow the exact order of its jobs. -/
theorem prepare_info_layout (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel : ℕ) (child : Transcript)
    (world : World) (ready : Ready)
    (accepted : (run (prepare n requests roots lookupFuel equalityFuel child) world).run.1 = some ready) :
    ready.statement.infos.val = ready.jobs.flatMap (fun job =>
      [⟨⟨1, by decide⟩, n⟩,
       ⟨if job.logicalLength.val = 2 ^ n.val then ⟨3, by decide⟩ else ⟨4, by decide⟩, n⟩]) := by
  obtain ⟨_, _, _, assembled⟩ := prepare_origin n requests roots lookupFuel equalityFuel child world ready accepted
  dsimp only at assembled
  unfold assemble at assembled
  split at assembled
  · contradiction
  · obtain ⟨items, built, result⟩ := Option.bind_eq_some_iff.mp assembled
    dsimp only at result
    split at result
    · cases Option.some.inj result
      simp only [List.flatMap_map]
      apply congrArg List.flatten
      apply List.ext_getElem?
      intro index
      simp only [List.getElem?_map]
      cases named : items[index]? with
      | none => rfl
      | some item =>
        obtain ⟨entry, draw, _, _, computed⟩ := equations_at n requests _ _ items built index item named
        obtain ⟨request, _, _, _, _, _, _, _, infos, _, job⟩ := equation_spec n requests entry draw item computed
        simp only [Option.map_some, infos, job, equationPair]
    · contradiction

/-- For two accepted preludes with the same request schedule, fixing the
ordered receipt words fixes the statement and actual opening jobs. -/
theorem prepare_eq_of_coefficients (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots otherRoots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel : ℕ)
    (child otherChild next otherNext : Transcript) (world other : World) (ready otherReady : Ready)
    (accepted : (run (prepare n requests roots lookupFuel equalityFuel child) world).run.1 = some ready)
    (otherAccepted : (run (prepare n requests otherRoots lookupFuel equalityFuel otherChild) other).run.1 = some otherReady) :
    let machine := (NativeLookupBatch.execute babyBearBasis 31 lookupFuel
      (NativeLookupBatch.initial (schedule requests) child) world).1
    let otherMachine := (NativeLookupBatch.execute babyBearBasis 31 lookupFuel
      (NativeLookupBatch.initial (schedule requests) otherChild) other).1
    let equality := (run (NativeLookupEquality.request babyBearBasis 31 n.val equalityFuel next
      roots.val roots.property) world).run.1
    let otherEquality := (run (NativeLookupEquality.request babyBearBasis 31 n.val equalityFuel otherNext
      otherRoots.val otherRoots.property) other).run.1
    machine.control = .finished next →
    otherMachine.control = .finished otherNext →
    machine.completed.map (fun entry => entry.selection.draws.map (fun draw => draw.coefficients.values)) =
      otherMachine.completed.map (fun entry => entry.selection.draws.map (fun draw => draw.coefficients.values)) →
    equality.draws.map (fun draw => draw.coefficients.values) =
      otherEquality.draws.map (fun draw => draw.coefficients.values) →
    ready.statement = otherReady.statement ∧ ready.jobs = otherReady.jobs := by
  intro machine otherMachine equality otherEquality finished otherFinished words pointWords
  obtain ⟨endLeft, doneLeft, jobs, assembled⟩ :=
    prepare_origin n requests roots lookupFuel equalityFuel child world ready accepted
  obtain ⟨endRight, doneRight, otherJobs, otherAssembled⟩ :=
    prepare_origin n requests otherRoots lookupFuel equalityFuel otherChild other otherReady otherAccepted
  rw [NativeLookupBatch.run_steps] at doneLeft jobs assembled
  rw [NativeLookupBatch.run_steps] at doneRight otherJobs otherAssembled
  have same := NativeLookupBatch.Control.finished.inj (doneLeft.symm.trans finished)
  have otherSame := NativeLookupBatch.Control.finished.inj (doneRight.symm.trans otherFinished)
  subst endLeft
  subst endRight
  change assemble n requests machine.completed equality = some ready at assembled
  change assemble n requests otherMachine.completed otherEquality = some otherReady at otherAssembled
  have valid := NativeLookupBatch.execute_valid babyBearBasis 31 lookupFuel _ world
    (NativeLookupBatch.initial_valid babyBearBasis (schedule requests) child)
  have otherValid := NativeLookupBatch.execute_valid babyBearBasis 31 lookupFuel _ other
    (NativeLookupBatch.initial_valid babyBearBasis (schedule requests) otherChild)
  have points := NativeLookupEquality.request_valid babyBearBasis 31 n.val equalityFuel next roots.val roots.property world
  have otherPoints := NativeLookupEquality.request_valid babyBearBasis 31 n.val equalityFuel otherNext
    otherRoots.val otherRoots.property other
  have equationsEq := equations_eq_of_coefficients n requests machine.completed otherMachine.completed
    equality.draws otherEquality.draws (jobs.trans otherJobs.symm) words pointWords
    (fun entry member => ⟨(valid.2 entry member).1, (valid.2 entry member).2,
      NativeLookupDrawHistory.completed_roles babyBearBasis 31 lookupFuel (schedule requests) child world entry member⟩)
    (fun entry member => ⟨(otherValid.2 entry member).1, (otherValid.2 entry member).2,
      NativeLookupDrawHistory.completed_roles babyBearBasis 31 lookupFuel (schedule requests) otherChild other entry member⟩)
    (fun draw member => (points.2 draw member).2.2)
    (fun draw member => (otherPoints.2 draw member).2.2)
  have complete := (assemble_counts n requests machine.completed equality ready assembled).1
  have otherComplete := (assemble_counts n requests otherMachine.completed otherEquality otherReady otherAssembled).1
  unfold assemble at assembled otherAssembled
  simp only [complete, otherComplete, ne_eq, not_true_eq_false, ite_false] at assembled otherAssembled
  obtain ⟨items, built, returned⟩ := Option.bind_eq_some_iff.mp assembled
  obtain ⟨otherItems, otherBuilt, otherReturned⟩ := Option.bind_eq_some_iff.mp otherAssembled
  have sameItems := Option.some.inj (built.symm.trans (equationsEq.trans otherBuilt))
  subst otherItems
  split at returned
  · rename_i fits
    rw [dite_eq_left fits] at otherReturned
    cases Option.some.inj returned
    cases Option.some.inj otherReturned
    exact ⟨rfl, rfl⟩
  · contradiction

/-- The scalar statement and reciprocal jobs at the opening boundary
come from the same actual lookup and equality execution. -/
theorem equations_job_request (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (completed : List (NativeLookupBatch.Completed babyBearModulus BabyBear6))
    (draws : List (NativeLookupEquality.Draw n.val BabyBear6)) (items : List Equation)
    (built : equations n requests completed draws = some items)
    (job : Job) (member : job ∈ items.map Equation.job) :
    ∃ request ∈ requests.val, job.logicalLength = request.logicalLength ∧ job.sourceSlots = request.sourceSlots := by
  induction completed generalizing draws items with
  | nil =>
    cases draws <;> simp [equations] at built
    subst items
    simp at member
  | cons current rest ih =>
    cases draws with
    | nil => contradiction
    | cons draw later =>
      simp only [equations] at built
      obtain ⟨head, encoded, built⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨tail, continued, built⟩ := Option.bind_eq_some_iff.mp built
      cases Option.some.inj built
      simp only [List.map_cons, List.mem_cons] at member
      rcases member with rfl | present
      · obtain ⟨request, _, _, _, _, _, atRequest, _, _, _, same⟩ :=
          equation_spec n requests current draw head encoded
        refine ⟨request, List.mem_of_getElem? atRequest, ?_, ?_⟩ <;> rw [same]
      · exact ih later tail continued present

theorem prepare_job_request (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel : ℕ) (child : Transcript)
    (world : World) (ready : Ready)
    (accepted : (run (prepare n requests roots lookupFuel equalityFuel child) world).run.1 = some ready)
    (job : Job) (member : job ∈ ready.jobs) :
    ∃ request ∈ requests.val, job.logicalLength = request.logicalLength ∧ job.sourceSlots = request.sourceSlots := by
  obtain ⟨_, _, _, assembled⟩ := prepare_origin n requests roots lookupFuel equalityFuel child world ready accepted
  dsimp only at assembled
  unfold assemble at assembled
  split at assembled
  · contradiction
  · obtain ⟨items, built, result⟩ := Option.bind_eq_some_iff.mp assembled
    dsimp only at result
    split at result
    · cases Option.some.inj result
      exact equations_job_request n requests _ _ items built job member
    · contradiction

def prepareOpeningInputs (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel scalarFuel : ℕ) (child : Transcript)
    (proof : Proof) (helperPadding sourcePadding sourceVars : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (advertised : List BabyExtension) (values : List Row) :
    Program (Option (NativeBabyBearScalarBatch.Terminal × NativeBabyBearLookupProjection.OpeningInputs (6 + sourcePadding))) :=
  bind (prepare n requests roots lookupFuel equalityFuel child) fun result =>
    result.elim (.pure none) fun ready =>
      NativeBabyBearLookupTerminal.prepareOpeningInputs ready.statement proof scalarFuel ready.transcript
        helperPadding sourcePadding sourceVars helperFits sourceFits ready.jobs advertised values

open NativeTranscriptExtension (Extends StateExtends)

open NativeFinalColumnWork (IndexKeyBound index_key_bound_bind index_key_bound_pure)

theorem prepare_finished_extends (requests : NativePrefixCodec.Vector Request)
    (fuel : ℕ) (child : Transcript) (world : World) (next : Transcript)
    (finished : (run (NativeLookupBatch.steps babyBearBasis 31 fuel
      (NativeLookupBatch.initial (schedule requests) child)) world).run.1.control = .finished next) :
    Extends child next := by
  let initial := NativeLookupBatch.initial (K := BabyBear6) (schedule requests) child
  have valid := NativeLookupTranscriptExtension.batch_execute child babyBearBasis 31 fuel initial world
    (by decide +kernel) (NativeLookupTranscriptExtension.batch_initial _ _)
  rw [← NativeLookupBatch.run_steps] at valid
  change (run (NativeLookupBatch.steps babyBearBasis 31 fuel initial) world).run.1.control = .finished next at finished
  simpa only [NativeLookupTranscriptExtension.Batch, finished] using valid.1

theorem prepare_extends (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel : ℕ) (child : Transcript)
    (world : World) (ready : Ready)
    (rootsFit : (NativeRootMessage.encode roots.val roots.property).length < TranscriptFrame.lengthLimit)
    (accepted : (run (prepare n requests roots lookupFuel equalityFuel child) world).run.1 = some ready) :
    Extends child ready.transcript := by
  obtain ⟨next, finished, _, assembled⟩ :=
    prepare_origin n requests roots lookupFuel equalityFuel child world ready accepted
  have transcript := (assemble_counts _ _ _ _ ready assembled).2.1
  have equality := NativeLookupTranscriptExtension.equality_request babyBearBasis 31 n.val equalityFuel
    next roots.val roots.property world (by decide +kernel)
  rw [transcript]
  exact (prepare_finished_extends requests lookupFuel child world next finished).trans
    ((NativeLookupTranscriptExtension.bind_roots next roots.val roots.property rootsFit).trans equality.1)

/-- The equality sampler leaves the actual helper-root binder as the
last such binder in the prelude transcript. -/
theorem prepare_helper_root_boundary (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel : ℕ) (child : Transcript)
    (world : World) (ready : Ready)
    (framed : NativeTranscriptFraming.Framed child)
    (rootsFit : (NativeRootMessage.encode roots.val roots.property).length < TranscriptFrame.lengthLimit)
    (accepted : (run (prepare n requests roots lookupFuel equalityFuel child) world).run.1 = some ready) :
    ∃ before, HelperRootsBoundary.parse ready.transcript.input = some (roots, before) := by
  obtain ⟨next, finished, _, assembled⟩ := prepare_origin n requests roots lookupFuel equalityFuel child world ready accepted
  have transcript := (assemble_counts _ _ _ _ ready assembled).2.1
  obtain ⟨frames, encoded, valid⟩ := NativeTranscriptFraming.of_extension framed
    (prepare_finished_extends requests lookupFuel child world next finished)
  have parsed := HelperRootsBoundary.bound next frames encoded valid roots rootsFit
  have boundExt := NativeLookupTranscriptExtension.bind_roots next roots.val roots.property rootsFit
  obtain ⟨boundFrames, boundBytes, boundValid⟩ := NativeTranscriptFraming.of_extension ⟨frames, encoded, valid⟩ boundExt
  have decoded := TranscriptFrame.decodeAll_encodeMany _ boundValid
  rw [← boundBytes] at decoded
  have suffix := RootSafeEquality.equality_request babyBearBasis 31 n.val equalityFuel
    next roots.val roots.property world (by decide +kernel)
  rw [transcript, HelperRootsBoundary.preserved suffix.1 _ decoded]
  exact ⟨frames, parsed⟩

open TranscriptFrame (Frame encodeMany) in
/-- Two successful preludes below the same parsed scalar key have the
same helper roots, preserving every repetition and duplicate. -/
theorem helper_roots_on_scalar_key {world other : World} {view : NativeBabyBearScalarKey.View}
    {left right : Ready} {leftRoots rightRoots : NativePrefixCodec.Vector Digest}
    {leftFrames rightFrames leftBefore rightBefore : List Frame}
    {leftStatement rightStatement : Frame}
    {leftPayloads rightPayloads leftMessages rightMessages : List InputIndexedOracle.Input}
    {leftPoint rightPoint : List BabyBear6}
    (leftTrace : NativeBabyBearScalarKey.ReceiptTrace world (leftFrames ++ [leftStatement])
      leftPayloads leftMessages leftPoint view.before)
    (rightTrace : NativeBabyBearScalarKey.ReceiptTrace other (rightFrames ++ [rightStatement])
      rightPayloads rightMessages rightPoint view.before)
    (leftNumbered : leftMessages.length = view.packet.1.val)
    (rightNumbered : rightMessages.length = view.packet.1.val)
    (leftEncoded : left.transcript.input = encodeMany leftFrames)
    (rightEncoded : right.transcript.input = encodeMany rightFrames)
    (leftParsed : HelperRootsBoundary.parse left.transcript.input = some (leftRoots, leftBefore))
    (rightParsed : HelperRootsBoundary.parse right.transcript.input = some (rightRoots, rightBefore)) :
    leftRoots = rightRoots ∧ leftBefore = rightBefore := by
  have frames := (leftTrace.prelude_from_view leftNumbered).symm.trans
    (rightTrace.prelude_from_view rightNumbered)
  have input := leftEncoded.trans ((congrArg encodeMany frames).trans rightEncoded.symm)
  rw [input] at leftParsed
  exact Prod.mk.inj (Option.some.inj (leftParsed.symm.trans rightParsed))

/-- Every helper root bound by the accepted prelude is quoted in any
framed extension of its returned transcript. -/
theorem prepare_roots_in_extension (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel : ℕ) (child : Transcript)
    (world : World) (ready : Ready) (target : Transcript)
    (framed : NativeTranscriptFraming.Framed child)
    (rootsFit : (NativeRootMessage.encode roots.val roots.property).length < TranscriptFrame.lengthLimit)
    (accepted : (run (prepare n requests roots lookupFuel equalityFuel child) world).run.1 = some ready)
    (descendant : Extends ready.transcript target) (root : Digest) (member : root ∈ roots.val) :
    root ∈ NativeParentLedger.roots target.input := by
  obtain ⟨next, finished, _, assembled⟩ := prepare_origin n requests roots lookupFuel equalityFuel child world ready accepted
  have transcript := (assemble_counts _ _ _ _ ready assembled).2.1
  have nextFramed := NativeTranscriptFraming.of_extension framed
    (prepare_finished_extends requests lookupFuel child world next finished)
  obtain ⟨before, encoded, valid⟩ := nextFramed
  let frame : TranscriptFrame.Frame :=
    ⟨1, NativeLookupEquality.rootsLabel, NativeRootMessage.encode roots.val roots.property⟩
  let bound := NativeLookupEquality.bindRoots next roots.val roots.property
  have bytes : bound.input = TranscriptFrame.encodeMany (before ++ [frame]) := by
    simp only [bound, frame, NativeLookupEquality.bindRoots, NativeTranscript.appendBytes, NativeTranscript.absorb,
      encoded, SingleOpeningExposure.encodeMany_append, TranscriptFrame.encodeMany, List.append_nil]
  have decoded : TranscriptFrame.decodeAll bound.input = some (before ++ [frame]) := by
    rw [bytes]
    apply TranscriptFrame.decodeAll_encodeMany
    intro entry present
    rcases List.mem_append.mp present with earlier | last
    · exact valid entry earlier
    · cases List.mem_singleton.mp last
      exact ⟨by change NativeLookupEquality.rootsLabel.length < _; decide +kernel, rootsFit⟩
  have boundRoots := NativeParentLedger.roots_frame bound.input _ decoded frame
    (List.mem_append_right _ List.mem_cons_self) roots.val
    (NativeParentInputView.helperRoots_complete roots.val roots.property) root member
  have equality := NativeLookupTranscriptExtension.equality_request babyBearBasis 31 n.val equalityFuel
    next roots.val roots.property world (by decide +kernel)
  have extension : Extends bound target := equality.1.trans (transcript ▸ descendant)
  exact (extension.roots _ decoded).subset boundRoots

open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget decodeOpeningFieldRequest
  decodeOpeningFieldRequest_other_field)

theorem bind_zero_openingKeyBudget {A B : Type} (profile : Digest) (world : World)
    (first : Program A) (next : A → Program B)
    (head : OpeningKeyBudget profile first world 0)
    (tail : OpeningKeyBudget profile (next (run first world).run.1) world 0) :
    OpeningKeyBudget profile (OracleProgram.bind first next) world 0 := by
  simpa only [add_zero] using OpeningKeyBudget.bind profile world first next 0 0 head tail

open InputIndexedOracle (Input)
open NativeTranscript (Observation utf8)

private def LookupBatchFieldLabel (label : Input) : Prop :=
  label = NativeLookupChallenge.hashLabel ∨ label = NativeLookupChallenge.reciprocalLabel

private def LookupFieldLabel (label : Input) : Prop :=
  LookupBatchFieldLabel label ∨ label = NativeLookupEquality.pointLabel

private structure LookupOutputScope (labels : Input → Prop) where
  allowed : Input → Prop
  field (parent : Transcript) (framed : NativeTranscriptFraming.Framed parent) (label : Input)
    (fits : label.length < TranscriptFrame.lengthLimit) (lookup : labels label) (prime count : ℕ) :
    allowed (NativeTranscript.beginField parent label prime count).run.1.pending.input
  receipt (consumed : Input) : allowed (utf8 "HasteBoots consumed field bytes v1" ++ consumed)

private def OutputsAllowed {A : Type} {labels : Input → Prop} (scope : LookupOutputScope labels) (program : Program A) (world : World) : Prop :=
  ∀ key offset raw, Observation.output key offset raw ∈ (run program world).run.2 → scope.allowed key

private theorem OutputsAllowed.pure {A : Type} {labels : Input → Prop} (scope : LookupOutputScope labels) (value : A) (world : World) :
    OutputsAllowed scope (.pure value) world := by
  intro key offset raw observed
  cases observed

private theorem OutputsAllowed.bind {A B : Type} {labels : Input → Prop} (scope : LookupOutputScope labels) (world : World)
    (first : Program A) (next : A → Program B) (head : OutputsAllowed scope first world)
    (tail : OutputsAllowed scope (next (run first world).run.1) world) :
    OutputsAllowed scope (OracleProgram.bind first next) world := by
  intro key offset raw observed
  rw [OracleProgram.run_bind, ObservationReplay.run_bind, List.mem_append] at observed
  exact observed.elim (head key offset raw) (tail key offset raw)

private theorem outputsAllowed_fieldDrive {labels : Input → Prop} (scope : LookupOutputScope labels) (prime fuel : ℕ)
    (state : NativeFieldVector.State) (world : World) (pending : scope.allowed state.phase.pending.input) :
    OutputsAllowed scope (NativeFieldVector.drive prime fuel state) world := by
  intro key offset raw observed
  rw [NativeFieldVector.run_drive, NativeFieldVector.driveExecute, List.mem_append] at observed
  rcases observed with trial | receipt
  · obtain ⟨_, _, same⟩ := NativeFieldObservationScope.execute_only prime fuel state world _ trial
    rwa [(Observation.output.inj same).1]
  · unfold NativeFieldVector.finishExecute at receipt
    split at receipt
    · simp only [NativeTranscript.finishField, NativeTranscript.receipt, ObservationReplay.run_bind,
        NativeTranscript.query, WriterT.run_mk, CanonicalTranscriptSampler.run_pure, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at receipt
      rcases receipt with impossible | receipt
      · cases impossible
      · rw [(Observation.output.inj receipt).1]
        exact scope.receipt _
    · cases receipt

private def SelectionPendingAllowed {K : Type} (scope : LookupOutputScope LookupBatchFieldLabel) (machine : NativeLookupChallenge.Machine K) : Prop :=
  match machine.control with
  | .compression field | .reciprocal _ _ _ field => scope.allowed field.phase.pending.input
  | .finished _ _ _ _ _ => True

private theorem scalar_pending_clean (scope : LookupOutputScope LookupBatchFieldLabel) (prime degree w : ℕ)
    (parent : Transcript) (label : InputIndexedOracle.Input)
    (framed : NativeTranscriptFraming.Framed parent)
    (labelFits : label.length < TranscriptFrame.lengthLimit)
    (lookupLabel : LookupBatchFieldLabel label)
    (descriptorFits : (NativeExtensionDescriptor.descriptor degree w).length < TranscriptFrame.lengthLimit) :
    scope.allowed (TypedFieldRequest.beginExecute prime degree w parent label).1.phase.pending.input := by
  have prepared := NativeTranscriptFraming.of_extension framed
    ((NativeTranscriptExtension.typed_prepare parent .scalar).trans
      (NativeTranscriptExtension.extension_prepare _ degree w descriptorFits))
  exact scope.field _ prepared label labelFits lookupLabel prime degree

private theorem lookup_selection_tick_allowed {p degree : ℕ} {K : Type}
    [Field K] [Algebra (ZMod p) K] [DecidableEq K]
    (scope : LookupOutputScope LookupBatchFieldLabel) (basis : Module.Basis (Fin degree) (ZMod p) K) (w width : ℕ) (rows : List (List (ZMod p)))
    (base : NativeTranscript.Transcript) (machine : NativeLookupChallenge.Machine K) (world : World)
    (framed : NativeTranscriptFraming.Framed base)
    (descriptor : (NativeExtensionDescriptor.descriptor degree w).length < TranscriptFrame.lengthLimit)
    (valid : NativeLookupTranscriptExtension.Selection base machine)
    (pending : SelectionPendingAllowed scope machine) :
    OutputsAllowed scope (NativeLookupChallenge.tick basis w width rows machine) world ∧
      SelectionPendingAllowed scope (NativeLookupChallenge.tickExecute basis w width rows machine world).1 := by
  have drive (field : NativeFieldVector.State) (clean : scope.allowed field.phase.pending.input) :
      OutputsAllowed scope (NativeFieldVector.drive p 1 field) world :=
    outputsAllowed_fieldDrive scope p 1 field world clean
  have suspend (field next : NativeFieldVector.State)
      (clean : scope.allowed field.phase.pending.input)
      (status : (NativeFieldVector.driveExecute p 1 field world).1 = .suspended next) :
      scope.allowed next.phase.pending.input := by
    unfold NativeFieldVector.driveExecute NativeFieldVector.finishExecute at status
    by_cases complete : (NativeFieldVector.execute p 1 field world).1.remaining = 0
    · simp only [complete, ite_true] at status
      cases status
    · simp only [complete, ite_false] at status
      cases status
      rw [(NativeTranscriptExtension.execute_fields p 1 field world).1]
      exact clean
  have beginFree (transcript : NativeTranscript.Transcript) :
      OutputsAllowed scope (TypedFieldRequest.beginScalar p degree w transcript NativeLookupChallenge.reciprocalLabel) world := by
    intro key offset raw observed
    rw [TypedFieldRequest.run_beginScalar] at observed
    simp [TypedFieldRequest.beginExecute] at observed
  have restart (field next : NativeFieldVector.State) (transcript : NativeTranscript.Transcript)
      (active : NativeTranscriptExtension.StateExtends base field)
      (status : (NativeFieldVector.driveExecute p 1 field world).1 = .finished next transcript) :
      scope.allowed (TypedFieldRequest.beginExecute p degree w transcript
        NativeLookupChallenge.reciprocalLabel).1.phase.pending.input := by
    have updated := NativeTranscriptExtension.drive_status base p 1 field world active
    rw [status] at updated
    exact scalar_pending_clean scope p degree w transcript _ (NativeTranscriptFraming.of_extension framed updated.2)
      (by decide +kernel) (Or.inr rfl) descriptor
  cases control : machine.control with
  | finished y r weights table transcript =>
    exact ⟨by simpa only [NativeLookupChallenge.tick, control] using OutputsAllowed.pure scope machine world, by
      simp only [NativeLookupChallenge.tickExecute, control, SelectionPendingAllowed]⟩
  | compression field =>
    have clean : scope.allowed field.phase.pending.input := by
      simpa only [SelectionPendingAllowed, control] using pending
    have active : NativeTranscriptExtension.StateExtends base field := by simpa only [control] using valid.1
    constructor
    · unfold NativeLookupChallenge.tick
      rw [control]
      apply OutputsAllowed.bind scope world _ _ (drive field clean)
      rw [NativeFieldVector.run_drive]
      cases status : (NativeFieldVector.driveExecute p 1 field world).1 with
      | suspended => exact OutputsAllowed.pure scope _ _
      | finished next transcript =>
        exact OutputsAllowed.bind scope world _ _ (beginFree transcript) (OutputsAllowed.pure scope _ _)
    · cases status : (NativeFieldVector.driveExecute p 1 field world).1 with
      | suspended next =>
        simpa only [NativeLookupChallenge.tickExecute, control, status, SelectionPendingAllowed] using
          suspend field next clean status
      | finished next transcript =>
        simpa only [NativeLookupChallenge.tickExecute, control, status, SelectionPendingAllowed] using
          restart field next transcript active status
  | reciprocal y weights table field =>
    have clean : scope.allowed field.phase.pending.input := by
      simpa only [SelectionPendingAllowed, control] using pending
    have active : NativeTranscriptExtension.StateExtends base field := by simpa only [control] using valid.1
    constructor
    · unfold NativeLookupChallenge.tick
      rw [control]
      apply OutputsAllowed.bind scope world _ _ (drive field clean)
      rw [NativeFieldVector.run_drive]
      cases status : (NativeFieldVector.driveExecute p 1 field world).1 with
      | suspended => exact OutputsAllowed.pure scope _ _
      | finished next transcript =>
        dsimp only
        split
        · exact OutputsAllowed.pure scope _ _
        · exact OutputsAllowed.bind scope world _ _ (beginFree transcript) (OutputsAllowed.pure scope _ _)
    · cases status : (NativeFieldVector.driveExecute p 1 field world).1 with
      | suspended next =>
        simpa only [NativeLookupChallenge.tickExecute, control, status, SelectionPendingAllowed] using
          suspend field next clean status
      | finished next transcript =>
        simp only [NativeLookupChallenge.tickExecute, control, status]
        split
        · exact True.intro
        · exact restart field next transcript active status

set_option maxHeartbeats 800000 in
private theorem lookup_batch_allowed {p degree : ℕ} {K : Type} [Field K] [Algebra (ZMod p) K]
    [DecidableEq K] (scope : LookupOutputScope LookupBatchFieldLabel) (basis : Module.Basis (Fin degree) (ZMod p) K) (w fuel : ℕ)
    (actions : List (NativeLookupBatch.Action p)) (base : NativeTranscript.Transcript) (world : World)
    (framed : NativeTranscriptFraming.Framed base)
    (descriptor : (NativeExtensionDescriptor.descriptor degree w).length < TranscriptFrame.lengthLimit) :
    OutputsAllowed scope (NativeLookupBatch.steps basis w fuel (NativeLookupBatch.initial actions base)) world := by
  let Clean := fun (machine : NativeLookupBatch.Machine p K) =>
    match machine.control with
    | .sampling _ _ selection => SelectionPendingAllowed scope selection
    | _ => True
  have bounded (machine : NativeLookupBatch.Machine p K)
      (valid : NativeLookupTranscriptExtension.Batch base machine) (pending : Clean machine) :
      OutputsAllowed scope (NativeLookupBatch.steps basis w fuel machine) world := by
    induction fuel generalizing machine with
    | zero => exact OutputsAllowed.pure scope _ _
    | succ fuel ih =>
      let tick := NativeLookupBatch.tick basis w machine
      have nextValid : NativeLookupTranscriptExtension.Batch base (run tick world).run.1 := by
        rw [NativeLookupBatch.run_tick]
        exact NativeLookupTranscriptExtension.batch_tick base basis w machine world descriptor valid
      have step : OutputsAllowed scope tick world ∧ Clean (run tick world).run.1 := by
        cases control : machine.control with
        | finished transcript =>
          constructor
          · simpa only [tick, NativeLookupBatch.tick, control] using OutputsAllowed.pure scope machine world
          · simpa only [tick, NativeLookupBatch.run_tick, NativeLookupBatch.tickExecute, control] using pending
        | ready todo transcript =>
          cases todo with
          | nil =>
            constructor
            · unfold tick NativeLookupBatch.tick
              rw [control]
              exact OutputsAllowed.pure scope _ _
            · simp only [tick, NativeLookupBatch.run_tick, NativeLookupBatch.tickExecute, control, Clean]
          | cons action rest =>
            cases action with
            | request ordinal =>
              constructor
              · unfold tick NativeLookupBatch.tick
                rw [control]
                exact OutputsAllowed.pure scope _ _
              · simp only [tick, NativeLookupBatch.run_tick, NativeLookupBatch.tickExecute, control, Clean]
            | sample job =>
              have extension : NativeTranscriptExtension.Extends base transcript := by simpa only [control] using valid.1
              constructor
              · intro key offset raw observed
                change NativeTranscript.Observation.output key offset raw ∈ (run (NativeLookupBatch.tick basis w machine) world).run.2 at observed
                rw [NativeLookupBatch.run_tick] at observed
                simp [NativeLookupBatch.tickExecute, control, NativeLookupChallenge.initialExecute, TypedFieldRequest.beginExecute] at observed
              · simp only [tick, NativeLookupBatch.run_tick, NativeLookupBatch.tickExecute, control, Clean,
                  NativeLookupChallenge.initialExecute, SelectionPendingAllowed]
                exact scalar_pending_clean scope _ _ w transcript _
                  (NativeTranscriptFraming.of_extension framed extension) (by decide +kernel) (Or.inl rfl) descriptor
        | sampling job rest selection =>
          have selectionValid : NativeLookupTranscriptExtension.Selection base selection := by
            simpa only [control] using valid.1
          have selectionClean : SelectionPendingAllowed scope selection := by simpa only [Clean, control] using pending
          have bound := lookup_selection_tick_allowed scope basis w job.request.width job.request.rows
            base selection world framed descriptor selectionValid selectionClean
          constructor
          · unfold tick NativeLookupBatch.tick
            rw [control]
            exact OutputsAllowed.bind scope world _ _ bound.1 (OutputsAllowed.pure scope _ _)
          · rw [show tick = NativeLookupBatch.tick basis w machine from rfl, NativeLookupBatch.run_tick]
            simp only [NativeLookupBatch.tickExecute, control]
            let next := (NativeLookupChallenge.tickExecute basis w job.request.width job.request.rows selection world).1
            change Clean (NativeLookupBatch.afterSample machine job rest next)
            have nextClean : SelectionPendingAllowed scope next := bound.2
            cases sampled : next.control with
            | compression field =>
              simpa only [Clean, NativeLookupBatch.afterSample, sampled, SelectionPendingAllowed] using nextClean
            | reciprocal y weights table field =>
              simpa only [Clean, NativeLookupBatch.afterSample, sampled, SelectionPendingAllowed] using nextClean
            | finished y r weights table transcript =>
              simp only [Clean, NativeLookupBatch.afterSample, sampled]
      exact OutputsAllowed.bind scope world _ _ step.1 (ih _ nextValid step.2)
  exact bounded (NativeLookupBatch.initial actions base) (NativeLookupTranscriptExtension.batch_initial _ _) True.intro

/-- Compression and reciprocal reads use only their own field labels and
raw receipt keys, on rejecting as well as completing executions. -/
theorem lookup_batch_output_cases (requests : NativePrefixCodec.Vector Request) (fuel : ℕ)
    (child : Transcript) (world : World) (framed : NativeTranscriptFraming.Framed child)
    (key raw : Input) (offset : ℕ)
    (present : Observation.output key offset raw ∈
      (run (NativeLookupBatch.steps babyBearBasis 31 fuel
        (NativeLookupBatch.initial (schedule requests) child)) world).run.2) :
    (∃ parent label prime count, NativeTranscriptFraming.Framed parent ∧ label.length < TranscriptFrame.lengthLimit ∧
      (label = NativeLookupChallenge.hashLabel ∨ label = NativeLookupChallenge.reciprocalLabel) ∧
      key = (NativeTranscript.beginField parent label prime count).run.1.pending.input) ∨
      ∃ consumed, key = utf8 "HasteBoots consumed field bytes v1" ++ consumed := by
  let scope : LookupOutputScope LookupBatchFieldLabel := {
    allowed := fun input =>
      (∃ parent label prime count, NativeTranscriptFraming.Framed parent ∧ label.length < TranscriptFrame.lengthLimit ∧
        LookupBatchFieldLabel label ∧
        input = (NativeTranscript.beginField parent label prime count).run.1.pending.input) ∨
        ∃ consumed, input = utf8 "HasteBoots consumed field bytes v1" ++ consumed
    field := fun parent framed label fits selected prime count =>
      Or.inl ⟨parent, label, prime, count, framed, fits, selected, rfl⟩
    receipt := fun consumed => Or.inr ⟨consumed, rfl⟩ }
  exact lookup_batch_allowed scope babyBearBasis 31 fuel (schedule requests) child world framed
    (by decide +kernel) key offset raw present

private theorem lookup_equality_allowed {p degree count : ℕ} {labels : Input → Prop} {K : Type} [Field K] [Algebra (ZMod p) K]
    (scope : LookupOutputScope labels) (selectedLabel : labels NativeLookupEquality.pointLabel)
    (basis : Module.Basis (Fin degree) (ZMod p) K) (w fuel : ℕ)
    (parent : NativeTranscript.Transcript) (roots : List Digest) (fits : roots.length < 2^64)
    (world : World) (framed : NativeTranscriptFraming.Framed parent)
    (rootFits : (NativeRootMessage.encode roots fits).length < TranscriptFrame.lengthLimit)
    (descriptorFits : (NativeExtensionDescriptor.descriptor degree w).length < TranscriptFrame.lengthLimit) :
    OutputsAllowed scope (NativeLookupEquality.request basis w count fuel parent roots fits) world := by
  let Clean := fun (machine : NativeLookupEquality.Machine count K) =>
    ∀ field, machine.active = some field → scope.allowed field.phase.pending.input
  have bounded (machine : NativeLookupEquality.Machine count K)
      (valid : NativeLookupTranscriptExtension.Equality parent machine) (clean : Clean machine) :
      OutputsAllowed scope (NativeLookupEquality.steps basis w fuel machine) world := by
    induction fuel generalizing machine with
    | zero => exact OutputsAllowed.pure scope _ _
    | succ fuel ih =>
      let tick := NativeLookupEquality.tick basis w machine
      have nextValid : NativeLookupTranscriptExtension.Equality parent (run tick world).run.1 := by
        rw [NativeLookupEquality.run_tick]
        exact NativeLookupTranscriptExtension.equality_tick parent basis w machine world descriptorFits valid
      have thisTick : OutputsAllowed scope tick world ∧ Clean (run tick world).run.1 := by
        by_cases done : machine.remaining = 0
        · constructor
          · simpa only [tick, NativeLookupEquality.tick, done, ite_true] using OutputsAllowed.pure scope machine world
          · simpa only [tick, NativeLookupEquality.run_tick, NativeLookupEquality.tickExecute, done, ite_true] using clean
        · cases active : machine.active with
          | none =>
            have current := NativeTranscriptFraming.of_extension framed valid.1
            have fieldFramed := NativeTranscriptFraming.of_extension current
              ((NativeTranscriptExtension.typed_prepare machine.transcript .vector).trans
                (NativeTranscriptExtension.extension_prepare _ degree w descriptorFits))
            have key := scope.field _ fieldFramed
              NativeLookupEquality.pointLabel (by decide +kernel) selectedLabel
              p (count * degree)
            constructor
            · intro key offset raw observed
              change NativeTranscript.Observation.output key offset raw ∈
                (run (NativeLookupEquality.tick basis w machine) world).run.2 at observed
              rw [NativeLookupEquality.run_tick] at observed
              simp [NativeLookupEquality.tickExecute, done, active, TypedFieldVector.beginExecute] at observed
            · intro field selected
              change (run (NativeLookupEquality.tick basis w machine) world).run.1.active = some field at selected
              rw [NativeLookupEquality.run_tick] at selected
              simp only [NativeLookupEquality.tickExecute, done, ite_false, active] at selected
              rw [← Option.some.inj selected]
              exact key
          | some field =>
            have pending := clean field active
            constructor
            · unfold tick NativeLookupEquality.tick
              rw [ite_eq_right done, active]
              refine OutputsAllowed.bind scope world _ _ (outputsAllowed_fieldDrive scope p 1 field world pending) ?_
              cases (run (NativeFieldVector.drive p 1 field) world).run.1 <;> exact OutputsAllowed.pure scope _ _
            · intro next selected
              change (run (NativeLookupEquality.tick basis w machine) world).run.1.active = some next at selected
              rw [NativeLookupEquality.run_tick] at selected
              simp only [NativeLookupEquality.tickExecute, done, ite_false, active,
                NativeFieldVector.driveExecute, NativeFieldVector.finishExecute] at selected
              by_cases complete : (NativeFieldVector.execute p 1 field world).1.remaining = 0
              · simp only [complete, ite_true] at selected
                cases selected
              · simp only [complete, ite_false] at selected
                rw [← Option.some.inj selected, (NativeTranscriptExtension.execute_fields p 1 field world).1]
                exact pending
      exact OutputsAllowed.bind scope world _ _ thisTick.1 (ih _ nextValid thisTick.2)
  apply bounded
  · exact NativeLookupTranscriptExtension.equality_initial parent roots fits rootFits
  · intro field impossible
    cases impossible

/-- Equality sampling reads only equality field keys and raw receipt keys. -/
theorem lookup_equality_output_cases (n fuel : ℕ) (parent : Transcript)
    (roots : NativePrefixCodec.Vector Digest) (world : World)
    (framed : NativeTranscriptFraming.Framed parent)
    (rootsFit : (NativeRootMessage.encode roots.val roots.property).length < TranscriptFrame.lengthLimit)
    (key raw : Input) (offset : ℕ)
    (present : Observation.output key offset raw ∈
      (run (NativeLookupEquality.request babyBearBasis 31 n fuel parent roots.val roots.property) world).run.2) :
    (∃ base prime count, NativeTranscriptFraming.Framed base ∧
      key = (NativeTranscript.beginField base NativeLookupEquality.pointLabel prime count).run.1.pending.input) ∨
      ∃ consumed, key = utf8 "HasteBoots consumed field bytes v1" ++ consumed := by
  let allowed := fun input =>
    (∃ base prime count, NativeTranscriptFraming.Framed base ∧
      input = (NativeTranscript.beginField base NativeLookupEquality.pointLabel prime count).run.1.pending.input) ∨
      ∃ consumed, input = utf8 "HasteBoots consumed field bytes v1" ++ consumed
  let equalityScope : LookupOutputScope (fun label => label = NativeLookupEquality.pointLabel) := {
    allowed
    field := by
      intro base valid label _ selected prime count
      subst label
      exact Or.inl ⟨base, prime, count, valid, rfl⟩
    receipt := fun consumed => Or.inr ⟨consumed, rfl⟩ }
  exact lookup_equality_allowed equalityScope rfl babyBearBasis 31 fuel parent roots.val roots.property
    world framed rootsFit (by decide +kernel) key offset raw present

theorem prepare_index_free (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel : ℕ) (child : Transcript)
    (world : World) (framed : NativeTranscriptFraming.Framed child)
    (rootsFit : (NativeRootMessage.encode roots.val roots.property).length < TranscriptFrame.lengthLimit) :
    IndexKeyBound (prepare n requests roots lookupFuel equalityFuel child) world 0 := by
  unfold prepare
  split
  · let lookup := NativeLookupBatch.steps babyBearBasis 31 lookupFuel
      (NativeLookupBatch.initial (schedule requests) child)
    have bound := NativeFinalColumnWork.lookup_batch_index_free babyBearBasis 31 lookupFuel
      (schedule requests) child world framed (by decide +kernel)
    apply index_key_bound_bind lookup _ world 0 0 bound
    cases finished : (run lookup world).run.1.control with
    | ready => exact index_key_bound_pure _ _ _
    | sampling => exact index_key_bound_pure _ _ _
    | finished next =>
      have nextFramed := NativeTranscriptFraming.of_extension framed
        (prepare_finished_extends requests lookupFuel child world next finished)
      apply index_key_bound_bind _ _ world 0 0
        (NativeFinalColumnWork.lookup_equality_index_free babyBearBasis 31 equalityFuel next
          roots.val roots.property world nextFramed rootsFit (by decide +kernel))
      exact index_key_bound_pure _ _ _
  · exact index_key_bound_pure _ _ _

theorem prepareOpeningInputs_index_free (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel scalarFuel : ℕ) (child : Transcript)
    (proof : Proof) (helperPadding sourcePadding sourceVars : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (advertised : List BabyExtension) (values : List Row) (world : World)
    (framed : NativeTranscriptFraming.Framed child)
    (rootsFit : (NativeRootMessage.encode roots.val roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ ready, (run (prepare n requests roots lookupFuel equalityFuel child) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit) :
    IndexKeyBound (prepareOpeningInputs n requests roots lookupFuel equalityFuel scalarFuel child
      proof helperPadding sourcePadding sourceVars helperFits sourceFits advertised values) world 0 := by
  unfold prepareOpeningInputs
  apply index_key_bound_bind _ _ world 0 0
    (prepare_index_free n requests roots lookupFuel equalityFuel child world framed rootsFit)
  cases ready : (run (prepare n requests roots lookupFuel equalityFuel child) world).run.1 with
  | none => exact index_key_bound_pure _ _ _
  | some state =>
    have stateFramed := NativeTranscriptFraming.of_extension framed
      (prepare_extends n requests roots lookupFuel equalityFuel child world state rootsFit ready)
    refine ⟨∅, by simp, ?_⟩
    intro key offset bytes parsed observed
    exact False.elim (NativeBabyBearLookupTerminal.prepareOpeningInputs_noIndex state.statement proof scalarFuel
      state.transcript helperPadding sourcePadding sourceVars helperFits sourceFits state.jobs advertised values
      world stateFramed (statementFits state ready) roundFits key offset bytes parsed observed)

private theorem prepare_outputsAllowed (scope : LookupOutputScope LookupFieldLabel) (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel : ℕ) (child : Transcript)
    (world : World) (framed : NativeTranscriptFraming.Framed child)
    (rootsFit : (NativeRootMessage.encode roots.val roots.property).length < TranscriptFrame.lengthLimit) :
    OutputsAllowed scope (prepare n requests roots lookupFuel equalityFuel child) world := by
  unfold prepare
  split
  · let lookup := NativeLookupBatch.steps babyBearBasis 31 lookupFuel
      (NativeLookupBatch.initial (schedule requests) child)
    let batchScope : LookupOutputScope LookupBatchFieldLabel :=
      ⟨scope.allowed, fun parent framed label fits selected => scope.field parent framed label fits (Or.inl selected),
        scope.receipt⟩
    have bound := lookup_batch_allowed batchScope babyBearBasis 31 lookupFuel
      (schedule requests) child world framed (by decide +kernel)
    apply OutputsAllowed.bind scope world lookup _ bound
    cases finished : (run lookup world).run.1.control with
    | ready => exact OutputsAllowed.pure scope _ _
    | sampling => exact OutputsAllowed.pure scope _ _
    | finished next =>
      have nextFramed := NativeTranscriptFraming.of_extension framed
        (prepare_finished_extends requests lookupFuel child world next finished)
      apply OutputsAllowed.bind scope world _ _
        (lookup_equality_allowed scope (Or.inr rfl) babyBearBasis 31 equalityFuel next
          roots.val roots.property world nextFramed rootsFit (by decide +kernel))
      exact OutputsAllowed.pure scope _ _
  · exact OutputsAllowed.pure scope _ _

theorem prepare_openingKeyBudget (profile : Digest) (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel : ℕ) (child : Transcript)
    (world : World) (framed : NativeTranscriptFraming.Framed child)
    (rootsFit : (NativeRootMessage.encode roots.val roots.property).length < TranscriptFrame.lengthLimit) :
    OpeningKeyBudget profile (prepare n requests roots lookupFuel equalityFuel child) world 0 := by
  let scope : LookupOutputScope LookupFieldLabel := {
    allowed := fun key => decodeOpeningFieldRequest profile key = none
    field := by
      intro parent framed label fits lookup prime count
      unfold LookupFieldLabel LookupBatchFieldLabel at lookup
      rcases lookup with (rfl | rfl) | rfl <;>
        exact decodeOpeningFieldRequest_other_field profile parent framed _ fits
          (by decide +kernel) (by decide +kernel) prime count
    receipt := fun consumed => ClosedByteMachineBabyBearFieldWork.decodeOpeningFieldRequest_receipt profile consumed }
  have allowed := prepare_outputsAllowed scope n requests roots lookupFuel equalityFuel child world framed rootsFit
  refine ⟨∅, by simp, ?_⟩
  intro request offset raw parsed _ observed
  have excluded := allowed request.key offset raw observed
  change decodeOpeningFieldRequest profile request.key = none at excluded
  rw [excluded] at parsed
  cases parsed

theorem prepare_noScalar (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel : ℕ) (child : Transcript)
    (world : World) (framed : NativeTranscriptFraming.Framed child)
    (rootsFit : (NativeRootMessage.encode roots.val roots.property).length < TranscriptFrame.lengthLimit)
    (key : Input) (offset : ℕ) (raw : Input)
    (observed : Observation.output key offset raw ∈ (run (prepare n requests roots lookupFuel equalityFuel child) world).run.2) :
    NativeBabyBearScalarKey.parse key = none := by
  let scope : LookupOutputScope LookupFieldLabel := {
    allowed := fun key => NativeBabyBearScalarKey.parse key = none
    field := by
      intro parent framed label fits lookup prime count
      let message := TranscriptFrame.littleEndian 16 prime ++ TranscriptFrame.littleEndian 8 count
      have valid : TranscriptFrame.Valid ⟨4, label, message⟩ := by
        refine ⟨fits, ?_⟩
        simp only [message, List.length_append, TranscriptFrame.littleEndian_length]
        decide +kernel
      apply NativeBabyBearScalarKey.parse_none_of_absorb parent framed ⟨4, label, message⟩ valid
      intro equal
      have same := congrArg TranscriptFrame.Frame.label equal
      change label = NativeScalarBatchWire.challengeLabel at same
      unfold LookupFieldLabel LookupBatchFieldLabel at lookup
      rcases lookup with (rfl | rfl) | rfl
      · exact (by decide +kernel : NativeLookupChallenge.hashLabel ≠ NativeScalarBatchWire.challengeLabel) same
      · exact (by decide +kernel : NativeLookupChallenge.reciprocalLabel ≠ NativeScalarBatchWire.challengeLabel) same
      · exact (by decide +kernel : NativeLookupEquality.pointLabel ≠ NativeScalarBatchWire.challengeLabel) same
    receipt := NativeBabyBearScalarKey.receipt_parse_none }
  exact prepare_outputsAllowed scope n requests roots lookupFuel equalityFuel child world framed rootsFit key offset raw observed

theorem prepareOpeningInputs_openingKeyBudget (profile : Digest) (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel scalarFuel : ℕ) (child : Transcript)
    (proof : Proof) (helperPadding sourcePadding sourceVars : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (advertised : List BabyExtension) (values : List Row) (world : World)
    (framed : NativeTranscriptFraming.Framed child)
    (rootsFit : (NativeRootMessage.encode roots.val roots.property).length < TranscriptFrame.lengthLimit)
    (statementFits : ∀ ready, (run (prepare n requests roots lookupFuel equalityFuel child) world).run.1 = some ready →
      (NativeBabyBearScalarBatch.statementBytes ready.statement).length < TranscriptFrame.lengthLimit)
    (roundFits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit) :
    OpeningKeyBudget profile (prepareOpeningInputs n requests roots lookupFuel equalityFuel scalarFuel child
      proof helperPadding sourcePadding sourceVars helperFits sourceFits advertised values) world 0 := by
  unfold prepareOpeningInputs
  apply bind_zero_openingKeyBudget profile world _ _
    (prepare_openingKeyBudget profile n requests roots lookupFuel equalityFuel child world framed rootsFit)
  cases ready : (run (prepare n requests roots lookupFuel equalityFuel child) world).run.1 with
  | none => exact OpeningKeyBudget.pure profile _ _ _
  | some state =>
    have stateFramed := NativeTranscriptFraming.of_extension framed
      (prepare_extends n requests roots lookupFuel equalityFuel child world state rootsFit ready)
    exact NativeBabyBearLookupTerminal.prepareOpeningInputs_openingKeyBudget profile state.statement proof scalarFuel
      state.transcript helperPadding sourcePadding sourceVars helperFits sourceFits state.jobs advertised values
      world stateFramed (statementFits state ready) roundFits

structure ReceiptOrigin (world : World) (child : Transcript) (ready : Ready)
    (field : NativeFieldVector.State) (log : List NativeTranscript.Observation) : Prop where
  header : StateExtends child field
  retained : Extends (NativeTranscript.finishField world field.phase).run.1 ready.transcript
  logged : (NativeTranscript.finishField world field.phase).run.2.Sublist log
  traced : FieldConsumedReplay.Traced babyBearModulus field

set_option maxRecDepth 2048 in
/-- The actual BabyBear prelude retains the receipt ancestry and oracle reads
of all completed compression, reciprocal and equality draws. -/
theorem prepare_receipts (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel : ℕ) (child : Transcript)
    (world : World) (ready : Ready)
    (accepted : (run (prepare n requests roots lookupFuel equalityFuel child) world).run.1 = some ready)
    (rootsFit : (NativeRootMessage.encode roots.val roots.property).length < TranscriptFrame.lengthLimit) :
    let machine := (run (NativeLookupBatch.steps babyBearBasis 31 lookupFuel
      (NativeLookupBatch.initial (schedule requests) child)) world).run.1
    ∃ next, machine.control = .finished next ∧
      let equality := (run (NativeLookupEquality.request babyBearBasis 31 n.val equalityFuel
        next roots.val roots.property) world).run.1
      let log := (run (prepare n requests roots lookupFuel equalityFuel child) world).run.2
      (∀ entry ∈ machine.completed, ∀ draw ∈ entry.selection.draws,
        ReceiptOrigin world child ready draw.coefficients log) ∧
      (∀ draw ∈ equality.draws, ReceiptOrigin world child ready draw.coefficients log) := by
  obtain ⟨next, finished, _, assembled⟩ := prepare_origin n requests roots lookupFuel equalityFuel child world ready accepted
  let start : NativeLookupBatch.Machine babyBearModulus BabyBear6 := NativeLookupBatch.initial (schedule requests) child
  let lookup := run (NativeLookupBatch.steps babyBearBasis 31 lookupFuel start) world
  let equality := run (NativeLookupEquality.request babyBearBasis 31 n.val equalityFuel next roots.val roots.property) world
  change lookup.run.1.control = .finished next at finished
  have readyTranscript := (assemble_counts n requests lookup.run.1.completed equality.run.1 ready assembled).2.1
  have descriptorFits : (NativeExtensionDescriptor.descriptor 6 31).length < TranscriptFrame.lengthLimit := by decide +kernel
  have batch := NativeLookupTranscriptExtension.batch_execute child babyBearBasis 31 lookupFuel start world
    descriptorFits (NativeLookupTranscriptExtension.batch_initial child (schedule requests))
  have consumed := LookupConsumedBatch.execute babyBearBasis 31 lookupFuel start world
    (LookupConsumedBatch.initial (schedule requests) child)
  have lineage := LookupReceiptBatchLineage.execute babyBearBasis 31 lookupFuel start world descriptorFits
    (LookupReceiptBatchLineage.initial (schedule requests) child world)
  have lookupLog := LookupBatchReceiptLogs.initialized babyBearBasis 31 lookupFuel (schedule requests) child world
  have runLookup : lookup.run = NativeLookupBatch.execute babyBearBasis 31 lookupFuel start world :=
    NativeLookupBatch.run_steps babyBearBasis 31 lookupFuel start world
  rw [← runLookup] at batch lineage lookupLog consumed
  have childToNext : Extends child next := by simpa only [NativeLookupTranscriptExtension.Batch, finished] using batch.1
  have rootsBound := NativeLookupTranscriptExtension.bind_roots next roots.val roots.property rootsFit
  have equalityExtends := NativeLookupTranscriptExtension.equality_request babyBearBasis 31 n.val equalityFuel
    next roots.val roots.property world descriptorFits
  have equalityLineage := EqualityReceiptLineage.request babyBearBasis 31 n.val equalityFuel next
    roots.val roots.property world descriptorFits
  have equalityConsumed := LookupConsumedTrace.equality_request babyBearBasis 31 n.val equalityFuel next
    roots.val roots.property world
  have equalityLog := EqualityReceiptLogs.request babyBearBasis 31 n.val equalityFuel next roots.val roots.property world
  have log : (run (prepare n requests roots lookupFuel equalityFuel child) world).run.2 =
      lookup.run.2 ++ equality.run.2 := by
    unfold prepare at accepted ⊢
    split at accepted
    · rename_i valid
      rw [ite_eq_left valid]
      simp only [OracleProgram.run_bind, ObservationReplay.run_bind]
      change lookup.run.2 ++ (run (match lookup.run.1.control with
        | .finished next => bind (NativeLookupEquality.request babyBearBasis 31 n.val equalityFuel next roots.val roots.property)
            fun result => .pure (assemble n requests lookup.run.1.completed result)
        | _ => .pure none) world).run.2 = _
      rw [finished]
      simp only [OracleProgram.run_bind, ObservationReplay.run_bind, OracleProgram.run,
        CanonicalTranscriptSampler.run_pure, List.append_nil]
      rfl
    · change none = some ready at accepted
      cases accepted
  refine ⟨next, finished, ?_⟩
  constructor
  · intro entry member draw chosen
    have retained := lineage.2.2 entry member draw chosen
    change Extends _ (LookupReceiptBatchLineage.current lookup.run.1) at retained
    simp only [LookupReceiptBatchLineage.current, finished] at retained
    refine ⟨(batch.2 entry member).2 draw chosen, ?_, ?_, (consumed.2 entry member).2 draw chosen⟩
    · rw [readyTranscript]
      exact retained.trans (rootsBound.trans equalityExtends.1)
    · rw [log]
      exact (lookupLog.2 entry member draw chosen).trans (List.sublist_append_left _ _)
  · intro draw chosen
    refine ⟨NativeTranscriptExtension.StateExtends.trans (childToNext.trans rootsBound)
      (equalityExtends.2.2 draw chosen), ?_, ?_, equalityConsumed.2 draw chosen⟩
    · rw [readyTranscript]
      exact equalityLineage.2 draw chosen
    · rw [log]
      exact (equalityLog draw chosen).trans (List.sublist_append_right _ _)

/-- At the first read of a framed descendant key, each actual prelude
receipt payload is already named or the shared fresh-receipt event occurs. -/
theorem ReceiptOrigin.named_at_first {A : Type} (program : Program A) {world : World}
    {child : Transcript} {ready : Ready} {field : NativeFieldVector.State}
    {log : List NativeTranscript.Observation}
    (origin : ReceiptOrigin world child ready field log)
    (framed : NativeTranscriptFraming.Framed child)
    (target : Transcript) (descendant : Extends ready.transcript target)
    (first : ProgramFirstStreamRead.First program world target.input)
    (included : log.Sublist (run program world).run.2)
    (safe : ¬ ProgramReceiptCoverage.Bad program world) :
    field.phase.consumed ∈ ReceiptPayloadView.payloads (OracleProgram.runPrefix first.position program world).run.2 := by
  obtain ⟨frames, encoded, valid⟩ := NativeTranscriptFraming.of_extension framed origin.header.1
  have decoded := TranscriptFrame.decodeAll_encodeMany frames valid
  rw [← encoded] at decoded
  have quoted := ReceiptFrameView.member world field.phase target frames decoded origin.header.2
    (origin.retained.trans descendant)
  exact QuotedReceiptFirstRead.named program world target.input field.phase first quoted
    (included.subset (origin.logged.subset (LookupReceiptLogs.output_member world field.phase))) safe

open ReceiptFrameView (frames frame)

/-- The accepted BabyBear prelude supplies the ordered receipt groups
consumed by the shared label-based segmentation proof. -/
theorem prepare_receipt_view (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel : ℕ) (child : Transcript)
    (world : World) (ready : Ready)
    (accepted : (run (prepare n requests roots lookupFuel equalityFuel child) world).run.1 = some ready)
    (old : ReceiptSequence.Framed child) (initialCount : (frames child.input).length = 1)
    (rootsFit : (NativeRootMessage.encode roots.val roots.property).length < TranscriptFrame.lengthLimit) :
    ∃ (view : OriginalReceiptSegmentation.View) (next : Transcript),
      view.transcript = ready.transcript ∧
      (NativeLookupBatch.execute babyBearBasis 31 lookupFuel
        (NativeLookupBatch.initial (schedule requests) child) world).1.control = .finished next ∧
      view.groups = (NativeLookupBatch.execute babyBearBasis 31 lookupFuel
        (NativeLookupBatch.initial (schedule requests) child) world).1.completed.map
        (fun entry => entry.selection.draws.map (fun draw => frame world draw.coefficients.phase)) ∧
      view.equality = (run (NativeLookupEquality.request babyBearBasis 31 n.val equalityFuel
        next roots.val roots.property) world).run.1.draws.map (fun draw => frame world draw.coefficients.phase) := by
  obtain ⟨next, finished, _, assembled⟩ :=
    prepare_origin n requests roots lookupFuel equalityFuel child world ready accepted
  rw [NativeLookupBatch.run_steps] at finished assembled
  let machine := (NativeLookupBatch.execute babyBearBasis 31 lookupFuel
    (NativeLookupBatch.initial (schedule requests) child) world).1
  let eqProgram := NativeLookupEquality.request babyBearBasis 31 n.val equalityFuel next roots.val roots.property
  let equality := (run eqProgram world).run.1
  change machine.control = .finished next at finished
  have readyTranscript := (assemble_counts n requests machine.completed equality ready assembled).2.1
  have descriptorFits : (NativeExtensionDescriptor.descriptor 6 31).length < TranscriptFrame.lengthLimit := by decide +kernel
  have batch := LookupBatchReceiptOrder.execute babyBearBasis 31 lookupFuel _ world _ descriptorFits
    (LookupBatchReceiptOrder.initial (schedule requests) child world old)
  dsimp only [machine] at finished
  have batchFramed := batch.1
  have batchOrder := batch.2.2
  simp only [LookupReceiptBatchLineage.current, finished] at batchFramed
  simp only [LookupReceiptBatchLineage.current, LookupBatchReceiptOrder.activeFrames, finished,
    List.append_nil] at batchOrder
  have bound := ReceiptSequence.absorb next 1 NativeLookupEquality.rootsLabel
    (NativeRootMessage.encode roots.val roots.property) batchFramed
    ⟨by change (NativeTranscript.utf8 "shared lookup helper roots").length < _; decide +kernel, rootsFit⟩ (by decide)
  have eqOrder : EqualityReceiptOrder.Ordered world
      (frames (NativeLookupEquality.bindRoots next roots.val roots.property).input) equality := by
    unfold equality eqProgram
    rw [NativeLookupEquality.request, NativeLookupEquality.run_steps]
    exact EqualityReceiptOrder.execute babyBearBasis 31 equalityFuel _ world _ descriptorFits
      (EqualityReceiptOrder.initial n.val next roots.val roots.property world bound.1)
  let groups := machine.completed.map
    (fun entry => entry.selection.draws.map (fun draw => frame world draw.coefficients.phase))
  let eqFrames := equality.draws.map (fun draw => frame world draw.coefficients.phase)
  have sequence : frames ready.transcript.input = frames child.input ++ groups.flatten ++ eqFrames := by
    rw [readyTranscript, eqOrder.2.2.2]
    change frames (NativeTranscript.absorb next 1 NativeLookupEquality.rootsLabel
      (NativeRootMessage.encode roots.val roots.property)).input ++ _ = _
    rw [bound.2, batchOrder]
    have flattenMap {A B : Type} (f : A → List B) (items : List A) :
        items.flatMap f = (items.map f).flatten := by
      induction items with
      | nil => rfl
      | cons item rest ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, ih]
    simp only [LookupBatchReceiptOrder.completedFrames, groups, eqFrames, flattenMap, machine]
  have labels := LookupBatchReceiptLabels.execute babyBearBasis 31 lookupFuel _ world
    (LookupBatchReceiptLabels.initial (schedule requests) child)
  have eqLabels := EqualityReceiptLabels.request babyBearBasis 31 n.val equalityFuel next
    roots.val roots.property world
  refine ⟨⟨ready.transcript, frames child.input, groups, eqFrames, sequence, initialCount, ?_, ?_⟩,
    next, rfl, finished, rfl, rfl⟩
  · intro group member
    obtain ⟨entry, present, rfl⟩ := List.mem_map.mp member
    exact ReceiptLabelSegmentation.native_group world _ (labels.2 entry present)
  · intro entry member
    obtain ⟨draw, present, rfl⟩ := List.mem_map.mp member
    exact eqLabels.2 draw present

/-- The actual typed BabyBear fork starts its child with the single
extension-identity receipt required by the segmentation invariant. -/
theorem fork_receipt_boundary (parent : Transcript) (label context : InputIndexedOracle.Input)
    (world : World) (labelFits : label.length < TranscriptFrame.lengthLimit)
    (contextFits : context.length < TranscriptFrame.lengthLimit) :
    ∃ child,
      (run (TypedTranscriptChild.forkCore babyBearModulus 6 31 parent label context) world).run.1.2.bytes =
        some child ∧ ReceiptSequence.Framed child ∧ (frames child.input).length = 1 := by
  obtain ⟨framed, empty⟩ := LookupInitialReceipt.fork world parent label context labelFits contextFits
  obtain ⟨typed, length⟩ := LookupInitialReceipt.identity babyBearModulus 6 31 world _ framed (by decide +kernel)
  rw [empty] at length
  rw [TypedTranscriptChild.run_forkCore]
  exact ⟨_, rfl, typed, length⟩

/-- For two executions with the same parsed challenge key, the recovered
prelude frames align the ordered groups of all completed prelude receipts. -/
theorem compare_on_scalar_key {world other : World} {view : NativeBabyBearScalarKey.View}
    {left right : OriginalReceiptSegmentation.View} {leftFrames rightFrames : List TranscriptFrame.Frame}
    {leftStatement rightStatement : TranscriptFrame.Frame}
    {leftPayloads rightPayloads leftMessages rightMessages : List InputIndexedOracle.Input}
    {leftPoints rightPoints : List BabyBear6}
    (leftTrace : NativeBabyBearScalarKey.ReceiptTrace world (leftFrames ++ [leftStatement])
      leftPayloads leftMessages leftPoints view.before)
    (rightTrace : NativeBabyBearScalarKey.ReceiptTrace other (rightFrames ++ [rightStatement])
      rightPayloads rightMessages rightPoints view.before)
    (leftNumbered : leftMessages.length = view.packet.1.val)
    (rightNumbered : rightMessages.length = view.packet.1.val)
    (leftEncoded : left.transcript.input = TranscriptFrame.encodeMany leftFrames)
    (rightEncoded : right.transcript.input = TranscriptFrame.encodeMany rightFrames) :
    left.groups = right.groups ∧ left.equality = right.equality := by
  have same := (leftTrace.prelude_from_view leftNumbered).symm.trans
    (rightTrace.prelude_from_view rightNumbered)
  exact OriginalReceiptSegmentation.compare left right
    (leftEncoded.trans ((congrArg TranscriptFrame.encodeMany same).trans rightEncoded.symm))

/-- Matching an actual prelude receipt at its aligned position fixes the
coefficients on the completed first-read fiber, up to a receipt collision. -/
theorem ReceiptOrigin.coefficients_on_fiber {A : Type} {past : World → NativeTranscript.Execution A}
    (replay : ObservationReplay.Replayable past) {world other : World}
    {leftChild rightChild : Transcript} {leftReady rightReady : Ready}
    {left right : NativeFieldVector.State} {leftLog rightLog : List NativeTranscript.Observation}
    (leftOrigin : ReceiptOrigin world leftChild leftReady left leftLog)
    (rightOrigin : ReceiptOrigin other rightChild rightReady right rightLog)
    (aligned : frame world left.phase = frame other right.phase)
    (leftNamed : left.phase.consumed ∈ ReceiptPayloadView.payloads (past world).run.2)
    (rightNamed : right.phase.consumed ∈ ReceiptPayloadView.payloads (past other).run.2)
    (fiber : (ReceiptCandidateCompletion.extend past other).run =
      (ReceiptCandidateCompletion.extend past world).run) :
    right.values = left.values ∨ ReceiptDigestFixation.Collision (past world).run.2 world :=
  ReceiptDigestFixation.coefficients_on_fiber replay world other babyBearModulus (by decide)
    left right leftOrigin.traced rightOrigin.traced leftNamed rightNamed fiber
    (ReceiptDigestFixation.receipt_digest_equal _ _ _ _ (congrArg TranscriptFrame.Frame.message aligned))

/-- Receipt alignment across whole ordered draw lists fixes their coefficient
vectors together unless the retained history has a receipt digest collision. -/
theorem prelude_coefficients_on_fiber {A : Type} {past : World → NativeTranscript.Execution A}
    (replay : ObservationReplay.Replayable past) {world other : World}
    {leftChild rightChild : Transcript} {leftReady rightReady : Ready}
    {leftLog rightLog : List NativeTranscript.Observation}
    (left right : List NativeFieldVector.State)
    (leftOrigins : ∀ field ∈ left, ReceiptOrigin world leftChild leftReady field leftLog)
    (rightOrigins : ∀ field ∈ right, ReceiptOrigin other rightChild rightReady field rightLog)
    (aligned : left.map (fun field => frame world field.phase) = right.map (fun field => frame other field.phase))
    (leftNamed : ∀ field ∈ left, field.phase.consumed ∈ ReceiptPayloadView.payloads (past world).run.2)
    (rightNamed : ∀ field ∈ right, field.phase.consumed ∈ ReceiptPayloadView.payloads (past other).run.2)
    (fiber : (ReceiptCandidateCompletion.extend past other).run =
      (ReceiptCandidateCompletion.extend past world).run) :
    right.map NativeFieldVector.State.values = left.map NativeFieldVector.State.values ∨
      ReceiptDigestFixation.Collision (past world).run.2 world := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => exact Or.inl rfl
    | cons => contradiction
  | cons field rest ih =>
    cases right with
    | nil => contradiction
    | cons otherField otherRest =>
      obtain ⟨head, tail⟩ := List.cons.inj aligned
      rcases (leftOrigins field List.mem_cons_self).coefficients_on_fiber replay
          (rightOrigins otherField List.mem_cons_self) head
          (leftNamed field List.mem_cons_self) (rightNamed otherField List.mem_cons_self) fiber with
        equal | collision
      · rcases ih otherRest
          (fun state member => leftOrigins state (List.mem_cons_of_mem _ member))
          (fun state member => rightOrigins state (List.mem_cons_of_mem _ member)) tail
          (fun state member => leftNamed state (List.mem_cons_of_mem _ member))
          (fun state member => rightNamed state (List.mem_cons_of_mem _ member)) with same | collision
        · exact Or.inl (congrArg₂ List.cons equal same)
        · exact Or.inr collision
      · exact Or.inr collision

/-- Ordered prelude draws with their transcript segmentation and actual
receipt observations. The grouping retains the lookup repetition boundaries. -/
structure ScalarPrelude (world : World) (child : Transcript) (ready : Ready)
    (log : List NativeTranscript.Observation) where
  view : OriginalReceiptSegmentation.View
  groups : List (List NativeFieldVector.State)
  equality : List NativeFieldVector.State
  transcript : view.transcript = ready.transcript
  groupFrames : view.groups = groups.map (List.map fun state => frame world state.phase)
  equalityFrames : view.equality = equality.map (fun state => frame world state.phase)
  origins : ∀ state ∈ groups.flatten ++ equality, ReceiptOrigin world child ready state log

/-- Build the grouped receipt evidence from the actual accepted prelude. -/
theorem prepare_scalar_prelude (n : Usize) (requests : NativePrefixCodec.Vector Request)
    (roots : NativePrefixCodec.Vector Digest) (lookupFuel equalityFuel : ℕ) (child : Transcript)
    (world : World) (ready : Ready)
    (accepted : (run (prepare n requests roots lookupFuel equalityFuel child) world).run.1 = some ready)
    (framed : ReceiptSequence.Framed child) (initial : (frames child.input).length = 1)
    (rootsFit : (NativeRootMessage.encode roots.val roots.property).length < TranscriptFrame.lengthLimit) :
    let machine := (NativeLookupBatch.execute babyBearBasis 31 lookupFuel
      (NativeLookupBatch.initial (schedule requests) child) world).1
    ∃ next, machine.control = .finished next ∧
      ∃ evidence : ScalarPrelude world child ready (run (prepare n requests roots lookupFuel equalityFuel child) world).run.2,
        evidence.groups = machine.completed.map (fun entry => entry.selection.draws.map (fun draw => draw.coefficients)) ∧
        evidence.equality = (run (NativeLookupEquality.request babyBearBasis 31 n.val equalityFuel next
          roots.val roots.property) world).run.1.draws.map (fun draw => draw.coefficients) := by
  obtain ⟨view, next, transcript, finished, groupFrames, equalityFrames⟩ :=
    prepare_receipt_view n requests roots lookupFuel equalityFuel child world ready accepted framed initial rootsFit
  obtain ⟨next', finished', lookupOrigins, equalityOrigins⟩ :=
    prepare_receipts n requests roots lookupFuel equalityFuel child world ready accepted rootsFit
  rw [NativeLookupBatch.run_steps] at finished' lookupOrigins
  have same := NativeLookupBatch.Control.finished.inj (finished'.symm.trans finished)
  subst next'
  let completed := (NativeLookupBatch.execute babyBearBasis 31 lookupFuel
    (NativeLookupBatch.initial (schedule requests) child) world).1.completed
  let equality := (run (NativeLookupEquality.request babyBearBasis 31 n.val equalityFuel
    next roots.val roots.property) world).run.1.draws
  refine ⟨next, finished, ⟨view, completed.map (fun entry => entry.selection.draws.map (fun draw => draw.coefficients)),
    equality.map (fun draw => draw.coefficients), transcript, ?_, ?_, ?_⟩, rfl, rfl⟩
  · simpa only [List.map_map, Function.comp_def] using groupFrames
  · simpa only [List.map_map, Function.comp_def] using equalityFrames
  · intro state present
    rcases List.mem_append.mp present with group | eq
    · obtain ⟨states, statesPresent, inGroup⟩ := List.mem_flatten.mp group
      obtain ⟨entry, entryPresent, rfl⟩ := List.mem_map.mp statesPresent
      obtain ⟨draw, drawPresent, rfl⟩ := List.mem_map.mp inGroup
      exact lookupOrigins entry entryPresent draw drawPresent
    · obtain ⟨draw, drawPresent, rfl⟩ := List.mem_map.mp eq
      exact equalityOrigins draw drawPresent

open InputIndexedOracle (Input) in
open TranscriptFrame (Frame encodeMany) in
/-- At the common first-read position, a parsed scalar key aligns the
actual prelude groups. Receipt coverage and the completed history then
fix all their coefficients, up to a receipt digest collision. -/
theorem ScalarPrelude.coefficients_at_first {A : Type} (program : Program A)
    {world other : World} {leftChild rightChild target otherTarget : Transcript}
    {leftReady rightReady : Ready} {leftLog rightLog : List NativeTranscript.Observation}
    (left : ScalarPrelude world leftChild leftReady leftLog)
    (right : ScalarPrelude other rightChild rightReady rightLog)
    {view : NativeBabyBearScalarKey.View} {leftFrames rightFrames : List Frame}
    {leftStatement rightStatement : Frame}
    {leftPayloads rightPayloads leftMessages rightMessages : List Input}
    {leftPoints rightPoints : List BabyBear6}
    (leftTrace : NativeBabyBearScalarKey.ReceiptTrace world (leftFrames ++ [leftStatement])
      leftPayloads leftMessages leftPoints view.before)
    (rightTrace : NativeBabyBearScalarKey.ReceiptTrace other (rightFrames ++ [rightStatement])
      rightPayloads rightMessages rightPoints view.before)
    (leftNumbered : leftMessages.length = view.packet.1.val)
    (rightNumbered : rightMessages.length = view.packet.1.val)
    (leftEncoded : leftReady.transcript.input = encodeMany leftFrames)
    (rightEncoded : rightReady.transcript.input = encodeMany rightFrames)
    (leftFramed : NativeTranscriptFraming.Framed leftChild)
    (rightFramed : NativeTranscriptFraming.Framed rightChild)
    (leftDescendant : Extends leftReady.transcript target)
    (rightDescendant : Extends rightReady.transcript otherTarget)
    (leftFirst : ProgramFirstStreamRead.First program world target.input)
    (rightFirst : ProgramFirstStreamRead.First program other otherTarget.input)
    (position : rightFirst.position = leftFirst.position)
    (leftIncluded : leftLog.Sublist (run program world).run.2)
    (rightIncluded : rightLog.Sublist (run program other).run.2)
    (leftSafe : ¬ ProgramReceiptCoverage.Bad program world)
    (rightSafe : ¬ ProgramReceiptCoverage.Bad program other)
    (fiber : (ReceiptCandidateCompletion.extend (OracleProgram.runPrefix leftFirst.position program) other).run =
      (ReceiptCandidateCompletion.extend (OracleProgram.runPrefix leftFirst.position program) world).run) :
    (right.groups.map (List.map NativeFieldVector.State.values) =
      left.groups.map (List.map NativeFieldVector.State.values) ∧
      right.equality.map NativeFieldVector.State.values = left.equality.map NativeFieldVector.State.values) ∨
      ReceiptDigestFixation.Collision (OracleProgram.runPrefix leftFirst.position program world).run.2 world := by
  obtain ⟨groups, equality⟩ := compare_on_scalar_key leftTrace rightTrace leftNumbered rightNumbered
    (by rw [left.transcript, leftEncoded]) (by rw [right.transcript, rightEncoded])
  rw [left.groupFrames, right.groupFrames] at groups
  rw [left.equalityFrames, right.equalityFrames] at equality
  have leftNamed (state) (present : state ∈ left.groups.flatten ++ left.equality) :=
    (left.origins state present).named_at_first program leftFramed target leftDescendant leftFirst leftIncluded leftSafe
  have rightNamed (state) (present : state ∈ right.groups.flatten ++ right.equality) :
      state.phase.consumed ∈ ReceiptPayloadView.payloads
        (OracleProgram.runPrefix leftFirst.position program other).run.2 := by
    rw [← position]
    exact (right.origins state present).named_at_first program rightFramed otherTarget rightDescendant
      rightFirst rightIncluded rightSafe
  have compare (ls rs : List NativeFieldVector.State)
      (inLeft : ∀ state ∈ ls, state ∈ left.groups.flatten ++ left.equality)
      (inRight : ∀ state ∈ rs, state ∈ right.groups.flatten ++ right.equality)
      (aligned : ls.map (fun state => frame world state.phase) = rs.map (fun state => frame other state.phase)) :=
    prelude_coefficients_on_fiber (OracleProgram.prefix_replay leftFirst.position program) ls rs
      (fun state present => left.origins state (inLeft state present))
      (fun state present => right.origins state (inRight state present)) aligned
      (fun state present => leftNamed state (inLeft state present))
      (fun state present => rightNamed state (inRight state present)) fiber
  have compareGroups (ls rs : List (List NativeFieldVector.State)) (leftSub : ls.Sublist left.groups)
      (rightSub : rs.Sublist right.groups)
      (aligned : ls.map (List.map fun state => frame world state.phase) =
        rs.map (List.map fun state => frame other state.phase)) :
      rs.map (List.map NativeFieldVector.State.values) = ls.map (List.map NativeFieldVector.State.values) ∨
        ReceiptDigestFixation.Collision (OracleProgram.runPrefix leftFirst.position program world).run.2 world := by
    induction ls generalizing rs with
    | nil =>
      cases rs with
      | nil => exact Or.inl rfl
      | cons => contradiction
    | cons l ls ih =>
      cases rs with
      | nil => contradiction
      | cons r rs =>
        obtain ⟨head, tail⟩ := List.cons.inj aligned
        rcases compare l r
          (fun state present => List.mem_append_left _ (List.mem_flatten.mpr
            ⟨l, leftSub.subset List.mem_cons_self, present⟩))
          (fun state present => List.mem_append_left _ (List.mem_flatten.mpr
            ⟨r, rightSub.subset List.mem_cons_self, present⟩)) head with same | collision
        · rcases ih rs ((List.sublist_cons_self _ _).trans leftSub)
            ((List.sublist_cons_self _ _).trans rightSub) tail with rest | collision
          · exact Or.inl (congrArg₂ List.cons same rest)
          · exact Or.inr collision
        · exact Or.inr collision
  rcases compareGroups left.groups right.groups (List.Sublist.refl _) (List.Sublist.refl _) groups with groups | collision
  · rcases compare left.equality right.equality (fun _ member => List.mem_append_right _ member)
      (fun _ member => List.mem_append_right _ member) equality with equal | collision
    · exact Or.inl ⟨groups, equal⟩
    · exact Or.inr collision
  · exact Or.inr collision

end

end FormalProof4FHE.HasteBoots.NativeBabyBearLookupPrelude
