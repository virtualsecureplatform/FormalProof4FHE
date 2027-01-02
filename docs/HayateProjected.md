# Projected openings in HayateBoots

The `projected-pbs` feature replaces LiftWHIR and WHIR after BatchFold.
The Rust example `pcs/examples/hayate_codes` exercises a separate
single-opening protocol. Both experiments sample a fresh public setup
independently of an ideal byte oracle. See [the main guide](HayateBoots.md)
for the original opening schemes.

## Joint projected openings in Protocols 16 and 17

For arbitrary typed submissions, start with
[`ProjectedTyped.Execution.Experiment.pq128_service_all_products`](../interop/aeneas/hayate-source/Jointbydirect.lean.in).
Its bound on the Rust evaluator is conditional on the device inventory
and the [remaining reader checks](#recovering-the-reader-inputs).
[`pq128_of_cells`](../interop/aeneas/hayate-source/Jointbycells.lean.in)
allows more general services with the Rust heap reader installed.
[`pq128_of_checks`](../interop/aeneas/hayate-source/Jointbychecks.lean.in)
uses the corresponding register checks for a more general service table.
The earlier typed graph theorem is
[`ProjectedTyped.Trial.Registered.pq128`](../interop/aeneas/hayate-source/Jointbound.lean.in).
The abstract caller theorem is
[`Caller.Game.Registered.sound`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceCompiled.lean).
The underlying adaptive verification theorem is in
[`HayateJointPackedReadPQ`](../FormalProof4FHE/HasteBoots/HayateJointPackedReadPQ.lean).
In `FormalProof4FHE.HasteBoots.HayateSwitch.Joint`, the namespace
`ByteOracle.Xof.Deferred.Packed.Adaptive.Submission` contains
`one16`, `one17`, `protocol16` and `protocol17`. The first two handle
a single gate. The others handle batches. The current width limit is
1,024 physical rows per role. By `ByteOracle.capacity` the rotation
limit is 14 gates for the fused layout and 15 for the prefix layout.
Switching fits through 38 gates. All measured sizes fit both openings.

The **2⁻¹²⁸** bound covers the union of incorrect output, failed trace
or handoff conditions and failure of `HayateExtractor.recover` for the
original packed claim. An adversary sees the setup and can make up to
2⁶⁴ reversible byte queries. The public evaluation key may depend on
setup. After measurement the two circuit readers run in order, with
the switching reader starting from the rotation result. The verifier
computes both key banks, reconstructs the addresses of the actual
draws and records the digest replies. The two roles use the same
oracle and the proof charges setup failure once.

The prefix used in the reduction is 65,536 bytes per input. All
continuations are shared. The prover may use any finite response
length. `complete` covers all byte inputs of length below 2⁶⁴.
`envelope` gives a pointwise integrable upper bound on the bad mass
even for an arbitrary predicate on executions. The verifier budget
is 2⁴⁰ queries. For C circuit calls and H logged digest inputs the
charge is C + 2H + 130, at most 3C + 19,304,748. The second pass over
the inputs recovers the receipt. The receipt only includes a circuit
input if it starts with a zero byte and is outside the challenge
domain. All circuit queries still count toward C. See `HayateJointPackedReadCost`.

### Success of the projected Rust evaluator

[`Experiment.failure`](../interop/aeneas/hayate-source/Jointexperiment.lean.in)
uses the original evaluator without a log. The setup fixes the device
and evaluation key. The two code tags, profile identifier and four
context digests use the same byte world as verification. The measured
output and computed labels determine a public input, an entry point
and an arbitrary typed proof. A decoding failure cannot win. The
predicate tests whether some finite fuel and stack depth return
success on the heap built from these values, while
[`Correct`](../interop/aeneas/hayate-source/Jointevaluation.lean.in)
fails. It covers the direct and batch entry points of v16 and the
NAND and wired entry points of v17.

### Recovering the reader inputs

[`Experiment.pq128_service_all_products`](../interop/aeneas/hayate-source/Jointbydirect.lean.in)
installs the [translated adapters](../interop/aeneas/hayate-source/Jointgateprepared.lean.in),
[statement readers](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshGateSourceInstall.lean),
[switch operations](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshGateCheckedInstall.lean),
[point and vector methods](../interop/aeneas/hayate-source/Jointqueryhandlers.lean.in),
[switch claim builders](../interop/aeneas/hayate-source/Jointregisterservices.lean.in),
[terminal methods](../interop/aeneas/hayate-source/Jointterminalhandlers.lean.in),
[ZeroCheck and packed rounds](../interop/aeneas/hayate-source/Jointzerohandlers.lean.in),
[folded products and claim assembly](../interop/aeneas/hayate-source/Jointproducthandlers.lean.in),
[direct products and rotation builders](../interop/aeneas/hayate-source/Jointdirecthandlers.lean.in),
[header methods](../interop/aeneas/hayate-source/Jointheadertable.lean.in)
and [heap serializer](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshHeaderWireWriter.lean).
For each decoded, successful return that violates correctness,
[`AfterProductUses`](../interop/aeneas/hayate-source/Jointbydirect.lean.in)
requires a protocol form satisfying [`AfterProductReads`](../interop/aeneas/hayate-source/Jointdirectreads.lean.in).
These obligations relate the remaining reader computations to the
two openings, gate windows and lookup transcripts from that execution.
The following steps recover the other inputs from the verifier.

* [`GateShapes.roster`](../interop/aeneas/hayate-source/Jointgateroster.lean.in)
  recovers the public statements in gate order, including the output
  slice used for wired resolution and the successful NAND conversion.
  The [rotation proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshGateSourcePrepared.lean)
  follows these values from the submitted heap to the rotation tuple.
  It uses the projected backend's identity normalization of field words.
* [`submitted_packet`](../interop/aeneas/hayate-source/Jointheaderpacket.lean.in)
  identifies the coefficient rows, initial data, final accumulators and
  borrow commitments in the proof heap. The [context proof](../interop/aeneas/hayate-source/Jointnormalized.lean.in)
  follows the parameters and the digest calls for both roles.
* The [switch proof](../interop/aeneas/hayate-source/Jointcipherfields.lean.in)
  follows the final accumulators and the public output masks and bodies
  through the handoff. For batches the [two arrays of slices](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshGateOutputTables.lean)
  refer to the original rows in order. The [relay](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshGateOutputRelay.lean)
  preserves their contents. Both [error branches](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshGateCheckedResult.lean)
  exclude tuple extraction. The [direct binder](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshGateCheckedBinder.lean)
  reborrows the two vectors. The [batch header](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshGateCheckedBatchHeader.lean)
  reads the first three fields of the checked tuple. The [translated
  constructor](../interop/aeneas/hayate-source/Jointtablekernel.lean.in)
  supplies the fourth component or an error. Its parameters fix 8 variables,
  8 lanes, ring size 1,024, LWE dimension 728, radix 32 and one repetition.
* [`TableRows.widths`](../interop/aeneas/hayate-source/Jointinputtables.lean.in)
  derives each accumulator's length from the corresponding constructed
  table. The [direct comparison](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshDigitCountSingle.lean)
  requires 13 digit rows. The [batch comparisons](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshDigitCountGrid.lean)
  check both outer vector lengths, including the extraction records.
  The [range invariant](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshDigitCountCoverage.lean)
  proves the loop cannot exit before checking all gates. Each [index and
  length call](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshDigitCountRow.lean)
  reads that gate's submitted digit vector.
* [`ReadAt.checked_switch`](../interop/aeneas/hayate-source/Jointcheckedswitch.lean.in)
  starts at the second opening. The [call proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshDigitsPassed.lean)
  recovers the input tables, the radix argument, the query cell and the
  digit matrix from the same switch frame. The [translated reconstruction
  checks](../interop/aeneas/hayate-source/Jointdigitkernel.lean.in)
  then give a successful `known` call for each indexed gate. The query
  cell is still a heap observation at this point.
* [`submitted_geometry`](../interop/aeneas/hayate-source/Jointqueryhandlers.lean.in)
  derives the variable count and width from the checked switching profile.
  The [point loop](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshPointFrame.lean)
  relates the label, prime draws and returned pairs to the issued tokens.
  [`sampled_cell`](../interop/aeneas/hayate-source/Jointquerypoint.lean.in)
  replays the translated point sampler on those bytes.
* The [direct path](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshQueryDirect.lean)
  connects the sampler result to the query cell used by the digit check.
  The [batch proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshQueryBatchWindows.lean)
  pairs each callback with its gate index, table and transcript window.
  The [collector invariant](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshQueryBatchCollect.lean)
  proves that each returned vector reaches the digit check in gate order.
  [`ReaderLog.At.sampled`](../interop/aeneas/hayate-source/Jointquerylog.lean.in)
  selects the corresponding switch windows while preserving the rotation
  and final accumulator reads. The [operand proof](../interop/aeneas/hayate-source/Jointqueryreads.lean.in)
  uses the gate shapes to choose this log and then instantiates the
  remaining reader obligations on it.
* [`role_path_unique`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshUniqueFrame.lean)
  matches the query read and schedule check to one execution path.
  [`ExecutedQuery.registered`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshBuildRegister.lean)
  follows the input arguments through the direct or batch assembly
  calls and rules out a returned error at the successful schedule read.
  The [write guard](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshShieldScope.lean)
  protects the sampled queries and stage vectors from imported writes
  in slots 118 and 295 of method 19 and slots 236 and 469 of method 20.
  The [import table](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshBuildInstall.lean)
  installs eleven read-only helper calls. The [ABI checker](../scripts/hayate_rust/joint_abi.py)
  checks their signatures, vector elements and result tags.
* [`ReadAt.registered`](../interop/aeneas/hayate-source/Jointregisterservices.lean.in)
  identifies the vector supplied to the schedule checker with the
  stages in the opening. The [translated claim proof](../interop/aeneas/hayate-source/Jointregisterbatch.lean.in)
  locates the input claim at the gate index, including the three batch
  APIs. [`Packed.OutputUse.queries`](../interop/aeneas/hayate-source/Jointregisteroutput.lean.in)
  then derives equality of the sampled and opened queries and equality
  of each of the 13 digit columns with its submitted vector.
* [`ReadAt.end_claims`](../interop/aeneas/hayate-source/Jointextractservices.lean.in)
  uses the successful schedule check to count the extraction groups
  and locate gate `i` at stage `k + 3 + i`. The [assembly proof](../interop/aeneas/hayate-source/Jointextractoutput.lean.in)
  identifies the opened column with the submitted extraction value.
  It also identifies the opening query given the corresponding point
  in the direct result or batch vector at assembly. The [gate arguments](../interop/aeneas/hayate-source/Jointextractoperands.lean.in)
  supply the public mask and body for each switch, with the checked
  dimensions, decomposition parameters and bias.
* The [extraction path](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshExtractPath.lean)
  belongs to the same visited Rust frame as the assembly. The [shape proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshShapeSource.lean)
  recovers the profile dimensions, normalized ciphertexts, packet and
  setup at that call. A successful [batch callback](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshExtractExport.lean)
  returns the query of its zero subclaim. The [row collector](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshExtractRows.lean)
  preserves the gate order.
* [`PreCheck.outcome`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshFactorOutcome.lean)
  follows the factor result into the subclaim check, including both
  result branches and Rust's error conversion. Given the factor arguments,
  the successful path requires acceptance of that row with the same
  shape and subclaim. The [translated checks](../interop/aeneas/hayate-source/Jointterminalfactors.lean.in)
  interpret the cells as packed factors and a zero check. The [extraction
  ABI checks](../scripts/hayate_rust/joint_abi.py) cover the visit, shape,
  subclaim, factor and check signatures.
* [`ExtractionSource.switch_frames`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshEndRole.lean)
  matches the actual direct and batch factor arguments and returned
  points to the product windows. [`ReaderLog.At.extracted`](../interop/aeneas/hayate-source/Jointterminallog.lean.in)
  keeps the previously sampled query windows. Given replay of the
  nested zero checks, it recovers the typed terminal checks and
  associates each point with the corresponding assembly row.
  [`RotationReads.operands`](../interop/aeneas/hayate-source/Jointterminalreads.lean.in)
  replaces every switch with this result. [`OrderedReads.of_openings`](../interop/aeneas/hayate-source/Jointterminalchoice.lean.in)
  uses uniqueness of the two recorded openings so that one form
  suffices for the entire return.
* [`zero_readers`](../interop/aeneas/hayate-source/Jointzeroreaders.lean.in)
  supplies this replay for every accepted extraction. The [Rust wrapper](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshZeroVisit.lean)
  passes the same shape and proof into the nested verifier. Its [first
  round](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshZeroOuterChild.lean)
  binds the shape, records the samples and reduces the claim. The
  [packed loop](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshZeroRoundLoop.lean)
  records each checked lane and update. The [typed replay](../interop/aeneas/hayate-source/Jointzerorawaccepted.lean.in)
  recovers the returned query, expected values and equalities. It also
  proves that appending any later operations leaves them unconsumed.
  The [ABI checks](../scripts/hayate_rust/joint_abi.py) cover the imported
  signatures, callback captures and boxed query layout.
* [`LookupAt.shared_visit`](../interop/aeneas/hayate-source/Jointproductvisit.lean.in)
  locates the weight sampler and shared verifier in the same role.
  [`verified_product`](../interop/aeneas/hayate-source/Jointsharedrawverified.lean.in)
  joins their operation lists and replays the typed verification.
  The sampler consumes no challenges for a single gate and uses
  six challenges otherwise. The [dimension proof](../interop/aeneas/hayate-source/Jointproductprofile.lean.in)
  selects 18 variables for rotation and 8 for switching, with 8 lanes.
* [`ProductSource.from_registry`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshAssemblyRegistered.lean)
  follows the returned queries, coefficient rows and key rows to
  `assemble`. It identifies the successful registry in the same Rust
  invocation as the [stage read](../interop/aeneas/hayate-source/Jointassemblystages.lean.in).
  [`submitted_product`](../interop/aeneas/hayate-source/Jointassemblyfolded.lean.in)
  uses the dimensions of the accepted opening to recover every
  corresponding query and copied factor. The write guards preserve
  the shared proof, sampled weights, product result and registry across
  imported calls, including the two prefix box allocations.
* For direct v16, [`LookupAt.direct_visit`](../interop/aeneas/hayate-source/Jointdirectvisit.lean.in)
  follows each role through its relation wrapper to the nested zero
  check. [`submitted_direct`](../interop/aeneas/hayate-source/Jointdirectrawreplay.lean.in)
  connects the result to the submitted columns and to the claims read
  from the [same registry](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshDirectRegistry.lean).
  The [rotation branch](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshDirectLift.lean)
  derives the lift flag from the projected row profile. This excludes
  the unused half-stage helper for this profile.
* [`ReadAt.recorded_roles`](../interop/aeneas/hayate-source/Jointrecordedroles.lean.in)
  splits the two logs without changing their concatenated bytes or
  draws. The [zero-reader proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshTraceReaderRole.lean)
  keeps the relation and monomial bindings outside each nested zero
  check. In v17 the [final accumulator](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshTracePrefix.lean)
  uses a seven-coordinate point followed by a separate half challenge.
* A [role header](../FormalProof4FHE/HasteBoots/HayateJointSurfaceMessagesPreamble.lean)
  occupies the first slot with its label. The [rotation preamble](../interop/aeneas/hayate-source/Jointprofilebinding.lean.in)
  may include the typed field, the four phase messages, the trusted
  profile and the Merkle hash suite. The [digest accounting proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceMessagesDigests.lean)
  keeps independent hash queries on the recorded log. It proves that
  omitting them when checking parent labels preserves both the parent
  buffer and the draw count.
* [`LookupAt.header`](../interop/aeneas/hayate-source/Jointheaderpublished.lean.in)
  locates each header after its constructor messages. The serializer
  follows the tuple reference and its borrowed fields, including slices.
  It writes vector lengths from the heap. The [five encodings](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshHeaderWireSession.lean)
  cover direct v16, batched v16 and prefixed v17 rotation and both
  switch formats. The [opening reads](../interop/aeneas/hayate-source/Jointdirectsized.lean.in)
  give the commitment dimensions. With these sizes and the 2,048-word
  accumulator widths, the
  [submitted arrays](../interop/aeneas/hayate-source/Jointsubmittedwire.lean.in)
  encode to the session bytes without truncation or padding.
* The [gate visits](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshGateRecorded.lean)
  recover each callback in gate order. [`GateLog.At.order`](../interop/aeneas/hayate-source/Jointgatehistory.lean.in)
  accounts for the rotation loop, the input-digit loop and the
  extraction loop. It also handles the single-gate paths.
* The [lookup proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshLookupRole.lean)
  follows the direct or stacked decomposition call down to
  `verify_inner_algebra`. The child interval runs from `child_mult`
  through `finish_child`. The wrapper's borrow commitments and the
  batch evaluation message stay on the parent tape. The
  [reached methods](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshLookupMethods.lean)
  fix the inputs to `top_products` and `begin_tree`. The layer interval
  extends from there to the terminal source message.
* The [classical branch proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshLinkOrder.lean)
  uses the actual mode tests at child creation and finalization.
  The [installed actions](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshLinkMethods.lean)
  read the multiplicities, expanded vector and final source vectors
  from the heap. The [row invariant](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshRowReach.lean)
  follows the proof allocation across nested calls. It separates the
  two roles by the number of already closed openings. For each of
  the four entry points, [`Gkr.submitted_matrix`](../interop/aeneas/hayate-source/Jointrowtyped.lean.in)
  identifies the serialized multiplicities with the corresponding
  field of the submitted proof. [`RoleAt.published`](../interop/aeneas/hayate-source/Jointrowpublished.lean.in)
  derives both transcript links and the direct path's zero query cost
  in the parent gaps.
* On the stacked paths, [`LookupAt.budget`](../interop/aeneas/hayate-source/Jointbudgetmethods.lean.in)
  bounds independent digest queries on the parent tape for both roles.
  The [decomposition records](../interop/aeneas/hayate-source/Jointbasisplan.lean.in),
  [registry ordinals](../interop/aeneas/hayate-source/Jointvirtualordinals.lean.in)
  and [source maps](../interop/aeneas/hayate-source/Jointsourcemaps.lean.in)
  determine the loop inputs. The [execution proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshLimitStackedCharge.lean)
  bounds slots, used sources, requests and contexts per request by 32
  each. The [cost calculation](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshCostRoles.lean)
  allows up to 33 + 1,088 queries in the middle gap and 32 in the final
  gap. Each fits the 2¹⁶ allowance.
* [`ReaderLog.obtain_clean`](../interop/aeneas/hayate-source/Jointactionpadding.lean.in)
  derives padding from the recorded calls and both v17 option tests.
  The [interval proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshAlgebraBoundary.lean)
  excludes additional parent draws and reserved labels between readers.
* [`Packed.packet_marks`](../interop/aeneas/hayate-source/Jointmarkpacket.lean.in)
  recovers the draw and matrix order and preserves the unconsumed
  suffix. [`Packed.fold_marks`](../interop/aeneas/hayate-source/Jointmarkfold.lean.in)
  derives the one- or six-trial pattern from the successful
  [translated weight loop](../interop/aeneas/hayate-source/Jointfoldsizes.lean.in)
  and shared product verification.

The [installed table](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshLimitInstallContract.lean)
executes the iterator and vector transitions and validates the shapes of
the returned registry data. At the five projection sites it accepts silent
replies without writes. The [write guards](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshLimitInstallWatches.lean)
also preserve live locals and allocations across other calls. For example,
the rotation configurations in slots 60 and 40, the statement
values in slots 82, 142 and 148, and the switch input tables in direct
slot 12 and batch slot 91 must survive foreign calls. The extraction
proofs also protect direct slots 234 and 239, batch slots 63 and 65 and
callback slots 3 and 5 through 9. See the [rotation guards](../FormalProof4FHE/HasteBoots/HayateJointSurfaceParentsEffects.lean)
and [local write guards](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshShieldScope.lean). The [script filter](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshLimitInstallFilter.lean)
preserves the transcript and result of every permitted script. For a
more general table, [`pq128_service_links`](../interop/aeneas/hayate-source/Jointbylinks.lean.in)
takes the two stacked cost checks as hypotheses.

[`pq128_service_budget`](../interop/aeneas/hayate-source/Jointbybudget.lean.in)
takes both header messages as premises. [`pq128_service_tuples`](../interop/aeneas/hayate-source/Jointbytuples.lean.in) derives them
from [`TupleLoads`](../interop/aeneas/hayate-source/Jointtupleloads.lean.in),
which requires that the reached tuples contain the submitted fields.
[`pq128_service_gate_fields`](../interop/aeneas/hayate-source/Jointbygatefields.lean.in)
keeps only the switch normalization fields as a header premise.
[`pq128_service_operands`](../interop/aeneas/hayate-source/Jointbycipher.lean.in)
derives both headers but still takes the full
[`Form.Operands`](../interop/aeneas/hayate-source/Jointformreaders.lean.in).

[`pq128_service_digits`](../interop/aeneas/hayate-source/Jointbydigits.lean.in)
recovers the digit checks and takes the point draw as part of
[`Packed.SwitchUse`](../interop/aeneas/hayate-source/Jointswitchuse.lean.in).
[`pq128_service_queries`](../interop/aeneas/hayate-source/Jointbyqueries.lean.in)
derives that draw from the caller and takes the opening query and digit
copies as premises. [`pq128_service_builders`](../interop/aeneas/hayate-source/Jointbybuilders.lean.in)
derives both and takes [`Packed.OutputUse`](../interop/aeneas/hayate-source/Jointregisteroutput.lean.in)
as a per-gate premise. [`pq128_service_extraction_values`](../interop/aeneas/hayate-source/Jointbyextraction.lean.in)
reduces this to
[`Packed.TerminalUse`](../interop/aeneas/hayate-source/Jointextractoperands.lean.in),
which requires the terminal extraction check and its query in the opening.

[`pq128_service_terminals`](../interop/aeneas/hayate-source/Jointbyterminals.lean.in)
derives these checks and the opening query. Its switch premise is
[`TerminalReplay`](../interop/aeneas/hayate-source/Jointterminalturns.lean.in).
For every submitted extraction at the checked geometry, the nested
Rust zero visit must return the subclaim computed by the typed reader
and consume exactly its recorded operations for any following suffix.
[`pq128_service_zero`](../interop/aeneas/hayate-source/Jointbyzero.lean.in)
derives this premise from the installed methods. The general proof needs
positive dimension and twice the width below 2⁶⁴. The checked switch
profile supplies eight variables and eight lanes.
[`pq128_service_products`](../interop/aeneas/hayate-source/Jointbyproducts.lean.in)
derives both folded relations for batched v16 and both v17 APIs,
including single-gate v17.
[`pq128_service_all_products`](../interop/aeneas/hayate-source/Jointbydirect.lean.in)
adds both direct v16 relations. The [remaining reader obligations](../interop/aeneas/hayate-source/Jointdirectpair.lean.in)
cover GKR and the accumulator and monomial computations for rotation.
These obligations keep the bound conditional. The source inventory
must be checked and the imported methods must implement the installed
interface.

### Reading the two calls from Rust memory

[`Experiment.pq128_service_traces`](../interop/aeneas/hayate-source/Jointreadtraces.lean.in)
gives the bound for [`checkedLoans`](../interop/aeneas/hayate-source/Jointloanhandlers.lean.in)
under a checked source inventory and
[`OrderedReads`](../interop/aeneas/hayate-source/Jointreadtraces.lean.in)
for each decoded, successful, incorrect submission. The remaining
condition supplies the protocol form and relates its operations to
the two openings and the recorded transcript.

[`ReadAt.sized`](../interop/aeneas/hayate-source/Jointdirectsized.lean.in)
derives [the commitment dimensions](../interop/aeneas/hayate-source/Jointheaderdigests.lean.in)
from that form and the two reads. Each gate has 17 rotation and 14
switching coefficients, two rotation carry commitments and twelve
switching carry commitments. Lean also derives the initial accumulator
count for the selected version.
[`submitted_columns`](../interop/aeneas/hayate-source/Jointoraclecells.lean.in)
recovers the key columns from the checked methods. Together these
facts let [`ReadAt.roots`](../interop/aeneas/hayate-source/Jointreadroots.lean.in)
supply both commitment lists to
[`Experiment.pq128_service_header_order`](../interop/aeneas/hayate-source/Jointbyheaderorder.lean.in).
The proof also derives the Lift flag and single-gate table index.

[`Experiment.pq128_service_cells`](../interop/aeneas/hayate-source/Jointbycells.lean.in)
installs [`physicalInputs`](../interop/aeneas/hayate-source/Jointportpayload.lean.in).
For each recorded opening, [`physical_read`](../interop/aeneas/hayate-source/Jointportstorage.lean.in)
finds an actual call of `verify_deferred` in a visited Rust frame at that
log index. [`portCells`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshPortCells.lean)
follows the root slice and each commitment reference, the stage slice,
the optional Lift layout slice and the proof pointer. A failed read
rejects. Setup selection and transcript handling remain separate.

[`port_read_exact`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshPortPayload.lean)
recovers the original cells from every successful read.
[`physical_opening_iff`](../interop/aeneas/hayate-source/Jointportproof.lean.in)
also proves the converse for matching openings with a typed proof.
The proof decoder uses a noncomputable inverse of the injective Rust
writer on its image. Charon treats the query matrix as opaque.
[`joint_abi.py`](../scripts/hayate_rust/joint_abi.py) checks its Goldilocks
instance, both wrapper signatures and the deferred signature.
[`encoding.py`](../scripts/hayate_rust/encoding.py) checks its Rust fields
and serialization order. The heap model uses a width and a value vector.

[`submitted_collections`](../interop/aeneas/hayate-source/Jointrootcapture.lean.in)
locates the calls that collect commitment references for both roles.
The [translated helpers](../interop/aeneas/hayate-source/Jointrootframes.lean.in)
establish the returned vectors in their own frames.
[`physical_checks_iff`](../interop/aeneas/hayate-source/Jointportobligations.lean.in)
shows that the remaining cell and helper checks are equivalent to the
register conditions below on successful runs with the reader installed.
The bound remains conditional on these checks and the device profile.

### From each collector to its opening

[`checkedLayouts`](../interop/aeneas/hayate-source/Jointrotationlisted.lean.in)
specializes `physicalInputs` with the vector, schedule and layout handlers.
[`ReadAt.rotation_list`](../interop/aeneas/hayate-source/Jointrotationlisted.lean.in)
and [`ReadAt.switch_list`](../interop/aeneas/hayate-source/Jointswitchlisted.lean.in)
identify the first and second calls by their log indices. Each proof traces
the actual wrapper argument to the collector in that frame. The commitment
addresses remain in [the order returned by the translated collector](../interop/aeneas/hayate-source/Jointrootorder.lean.in),
including duplicates. [`loads_iff`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshRootLoads.lean)
relates the recorded words to individual digest loads.

The [geometry reader](../interop/aeneas/hayate-source/Jointliftquery.lean.in)
reads the inner parameters of the receiver. Its result determines the
[actual Lift branch](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshGeometryRead.lean).
The service table requires silent layout operations and limits writes
to [the range and layout vector receivers](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshLayoutScope.lean).
The [loop proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshInterval.lean)
works for any number of iterations.

At each of the five scheduled sites,
[`ReadAt.scheduled`](../interop/aeneas/hayate-source/Jointschedulelog.lean.in)
recovers the twelve typed arguments and a successful checker result.
The caller proves the mode flags, the literal gate or row counts and
extension degree 6. The Rust checker returns the original slices even
when its dimension guard skips validation. Applying the stronger
[`accepted_schedule`](../interop/aeneas/hayate-source/Support.lean.in)
therefore also requires dimension and gate-count facts.

### Deriving the commitment dimensions

For all four entry points, the proofs of the
[rotation](../interop/aeneas/hayate-source/Jointrotationmeasured.lean.in) and
[switching](../interop/aeneas/hayate-source/Jointswitchcount.lean.in)
counts recover the total lengths at the schedule checker. The
[width proof](../interop/aeneas/hayate-source/Jointmeasuredwidth.lean.in)
combines each total with the coefficient, accumulator and public
column counts to determine the remaining carry width.

* In v16 direct verification the
  [rotation guard](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshDirectLength.lean)
  checks the submitted vector length against 17. The
  [switching proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshBinderLength.lean)
  follows the vector through the call to `bind_virtual_input_ntt`.
  Its successful comparison requires 13 digits plus one. The checked
  switching total bounds the length before the machine word comparison.
* For v16 batch and both v17 entries,
  [`ReadAt.batch_sized`](../interop/aeneas/hayate-source/Jointbatchsized.lean.in)
  combines the two roles. The
  [row proof](../interop/aeneas/hayate-source/Jointgridmeasure.lean.in)
  recovers the rectangular arrays from the collectors. The
  [rotation dimension proof](../interop/aeneas/hayate-source/Jointrotationnumbers.lean.in)
  traces the configuration and gate count to the calls, including the
  Lift layout query.

### From proof fields to the public commitment lists

[`packet_loans`](../interop/aeneas/hayate-source/Jointloanhandlers.lean.in)
follows the submitted proof into the five callers. It identifies the
coefficient and carry fields, the initial accumulator when present,
and the local vector of public key columns. The vector handlers return
the full slice at the address of the borrowed vector.
[`RootSource.receipt`](../interop/aeneas/hayate-source/Jointrootreceipt.lean.in)
locates the collector call whose returned addresses reach the opening.

The [direct](../interop/aeneas/hayate-source/Jointdirectdigests.lean.in)
and [batch](../interop/aeneas/hayate-source/Jointbatchdigests.lean.in)
proofs trace the addresses through the typed writers to the digest
words. Under the dimension condition,
[`submitted_digests`](../interop/aeneas/hayate-source/Jointheaderdigests.lean.in)
agrees with the public header in both roles. It handles the single-gate
carry tail separately and uses the protocol domain to exclude a
single-gate batch at the v16 batch entry point.

### Recovering the public key columns

The [setup proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshBankFront.lean)
tracks both vectors through the rotation wrappers. The
[switching proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshBankSwitch.lean)
follows the reference across both handoffs, including relocation of
the allocation that contains the key. The
[installed methods](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshOracleServices.lean)
read the entire vector inside each `public_oracles` helper. The
[translated column code](../interop/aeneas/hayate-source/Jointoraclecells.lean.in)
maps each position to its original commitment address.

[`OracleMethods.extracted`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshOracleVector.lean)
uses the caller's successful extraction to identify the returned vector.
The error mapper can change a diagnostic but cannot supply a successful
vector from a failed call. The
[lifetime proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshOracleLifetime.lean)
checks all paths to collection, including mutable transcript receivers,
a closure and the two indirect box writes in the prefixed code.
[`KeyOrigin.collector_columns`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshOracleReceipt.lean)
locates the original setup digests at the time of the collector borrow.
This argument uses the checked write restrictions on imported methods
and the installed vector readers.

### Recovering the single-gate table index

[`ReadAt.offset`](../interop/aeneas/hayate-source/Jointportoffset.lean.in)
proves the index check below for the second recorded opening under
[`checkedStorage`](../interop/aeneas/hayate-source/Jointstoragehandlers.lean.in).
It uses a successful instrumented return, agreement with the installed
imports, the protocol domain and `k = 1`. The domain rules out a
single-gate batch16 submission. The other three entries give index 14
for v16 and 26 for v17.

[`key_origin`](../interop/aeneas/hayate-source/Jointstorageorigin.lean.in)
starts from the submitted packet and the checked batch lengths.
[`KeyOrigin.frame`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshKeyReach.lean)
follows the actual callers through the switching handoff. The
[offset proof](../interop/aeneas/hayate-source/Jointstorageoffset.lean.in)
uses the resulting dimensions and the translated schedule checker at
the call that supplied the recorded stages.

This specialization constrains the helper model. The
[parent contract](../FormalProof4FHE/HasteBoots/HayateJointSurfaceParentsEffects.lean)
protects the parameter, setup and proof references in slots 1, 2 and 4.
[`withStorage`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshStorageChoice.lean)
installs the single-gate digit reader and checks writes on the direct
and two switching paths. A disallowed helper output is replaced by a
[`vacant` value with no writes](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshStorageScript.lean).
This does not prove that every external Rust helper obeys those limits.

### Recovering the Lift flag

[`checkedParameters`](../interop/aeneas/hayate-source/Jointrotationorigin.lean.in)
adds the borrowed parameter record to `checkedStorage`. The
[constructor](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshParameterRecord.lean)
models the four profile roles as shared references. The
[ABI checks](../scripts/hayate_rust/joint_abi.py) pin its input, return
type, field order and four-element accumulator array. The
[call proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshParameterCall.lean)
tracks the returned record into the inner verifier, including the two
extra [wired wrappers](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshBundleWrappers.lean).
[`RotationOrigin.logical_rows`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshGeometryOrigin.lean)
follows the coefficients reference from this record to the receiver of
`lift_logical_rows`. The [checked profile](../interop/aeneas/hayate-source/Jointprofilequery.lean.in)
has eight logical rows. [`ReadAt.lifted`](../interop/aeneas/hayate-source/Jointrotationorigin.lean.in)
therefore gives the first opening's layout tag for every gate count,
including the possible 19-gate overlap.

### Public checks on the two recorded calls

[`Experiment.pq128_service_checks`](../interop/aeneas/hayate-source/Jointbychecks.lean.in)
bounds the original evaluator's failure probability with
[`standardChecks`](../interop/aeneas/hayate-source/Jointportlengths.lean.in)
installed. Use [`translatedAdapters`](../interop/aeneas/hayate-source/Jointadapterlaws.lean.in)
for the two v17 statement converters. The device must use the registered
profile bytes. A [checked inventory](../interop/aeneas/hayate-source/Jointbyports.lean.in)
implies this condition. For a general device, `pq128_of_checks` also
requires agreement of its imports with the selected table.

For each decoded successful return that violates correctness,
`Experiment.PortsChecked` requires two facts about the observed calls.
[`PortChecks`](../interop/aeneas/hayate-source/Jointregisterlog.lean.in)
uses the submitted proof and the two recorded token lists.

1. The [root checks](../FormalProof4FHE/HasteBoots/HayateJointSurfacePortRootChecks.lean)
   compare both commitment vectors with the [computed header](../interop/aeneas/hayate-source/Jointportheader.lean.in).
   For a single gate, the first table at switching stage 2 must have
   index 14 for v16 or 26 for v17. Only for 19 gates in v17 must the
   first call also carry the rotation layout tag.
2. [`Form.Ordered`](../interop/aeneas/hayate-source/Jointorderform.lean.in)
   must hold for the matching openings. It checks the order of the
   operations, the helper calls, their operands and the copied cells on
   the two recorded token lists.

### Checks recovered from execution

[`verified_markers`](../interop/aeneas/hayate-source/Jointportlengths.lean.in)
proves the remaining submission metadata checks on **every** successful
return. This result only needs the suite bound of 1,024 gates and import
agreement. It does not assume that the claimed output is incorrect.

* [`protocol_word`](../interop/aeneas/hayate-source/Jointportversion.lean.in)
  traces the comparison of the packet word with Rust's protocol constant.
  The value is 16 for direct and batch entry, and 17 for NAND and wired entry.
* [`submitted_identifier`](../interop/aeneas/hayate-source/Jointportidentifier.lean.in)
  follows the two `PartialEq::ne` calls to the same local value. The
  [comparison method](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshProfileBytes.lean)
  rejects malformed identifiers and compares all 64 bytes. A successful
  return implies that the proof and setup have equal identifiers.
  Binding the setup to the registered profile bytes is a separate condition.
* [`submitted_sizes`](../interop/aeneas/hayate-source/Jointportlengths.lean.in)
  proves that the batch and prefix accumulator vectors have exactly the
  submitted gate count. It also checks the v17 `num_gates` field, including
  its conversion from `u32` to `usize`. The control proof checks all
  [incoming paths](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshRowPaths.lean)
  to the required calls. It tracks the lengths through the
  [nested verifiers](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshForwardedGates.lean).

The v17 adapters [read typed values](../interop/aeneas/hayate-source/Jointadapterinputs.lean.in)
from the heap by inverting injective writers on their images. This
noncomputable Lean model runs the translated wired resolver and NAND
conversion. The [wired rows](../interop/aeneas/hayate-source/Jointadapterrows.lean.in)
borrow the corresponding program inputs and gate outputs. The translated
NAND kernel erases the diagnostic string on error. The [branch proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshResultSteps.lean)
excludes the error variant on every path to vector extraction.

The earlier [`pq128_of_registers`](../interop/aeneas/hayate-source/Jointbyregisters.lean.in)
remains available for custom services. Its `RegisterLog` pairs `PortChecks`
with explicit identifier, row bound and declared count checks. The
protocol word is derived in both theorems.

For all four entry points, [`counted_ports`](../interop/aeneas/hayate-source/Jointportcount.lean.in)
proves that every successful evaluation with the specified imports has
exactly two opening records, two closed token lists and no pending
queries or tokens. The proof reads the [tree of Rust calls](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshRawTree.lean)
from the evaluator and [checks the call counts](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshPortSchedule.lean)
against the plans for all 92 methods. The control certificates rule
out additional helper calls between the first opening and the handoff
and between the second opening and return.

The [count proof](../FormalProof4FHE/HasteBoots/HayateJointSurfacePortCounts.lean)
uses the 1,024 physical rows available to each opening. A rotation fits
at most 15 gates and a switch at most 38. A v17 rotation and a switch
can have the same commitment count only when the rotation has 19 gates
modulo 26. The second call therefore fixes the switching role and bounds
the submitted count by 38. This leaves one ambiguity at the first call,
where 19 v17 gates and 14 switching gates both give 377 commitments.
The extra tag check rules out the latter. The row bound then excludes
such a rotation. On every other positive count the vectors alone fix the
two roles and the rotation version.

The proof [tracks the two logs together](../FormalProof4FHE/HasteBoots/HayateJointSurfaceBalancedStack.lean)
through nested evaluator calls. A successful service reply supplies
the opening and its actual receiver. [`Balanced.selected`](../FormalProof4FHE/HasteBoots/HayateJointSurfacePortLinked.lean)
establishes existence of the matching openings, so the order condition
cannot pass vacuously. [`ArgumentsAt.Opens.agree`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceOperandWidth.lean)
fixes the result independently of the parsing indices.

The [switch helper proofs](../interop/aeneas/hayate-source/Jointportwidth.lean.in)
derive the existence and 2,048-word width of every final accumulator
row. The proof form supplies a positive gate count. The helpers also show that
the prepared input cannot be empty. This excludes failed
[NAND conversion or wired resolution](../interop/aeneas/hayate-source/Jointportadapt.lean.in).
The [packed review](../interop/aeneas/hayate-source/Jointportreview.lean.in)
uses those facts, charges exceptional draws and handles repeated oracle
addresses. No private frame assignments are required.

The service table still takes ordinary method implementations as
parameters. The two obligations in `PortChecks` remain to be proved for
these methods on decoded false returns. The metadata proofs alone do
not establish the complete source-level theorem.

### Successful helper calls on the recorded operations

The earlier frame proof,
[`Experiment.pq128_of_run`](../interop/aeneas/hayate-source/Jointbyrun.lean.in),
requires a checked parameter inventory and agreement between device
imports and the selected method table. For the evaluator with that table
installed, `Experiment.pq128_service_run` proves import agreement by
construction. Both use `Experiment.RunChecked` on decoded, successful
returns that would violate correctness. The failure event still uses
the original evaluator without instrumentation.
[`RunChecked.publicChecked`](../interop/aeneas/hayate-source/Jointportorigin.lean.in)
and [`registerChecked_iff`](../interop/aeneas/hayate-source/Jointbyregisters.lean.in)
show that this route implies the public register checks.

The two conditions in this route refer to the same return.

* [`CheckAt`](../interop/aeneas/hayate-source/Jointrunat.lean.in) checks
  the visited Rust frames at the fuel and depth used for that return.
  The supplied data consists of ordinary saved results, erased arguments
  and unsaved outputs. For each recorded step, [`checkTick`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshChecklist.lean)
  checks the branch, operand equalities, return constraints, PCS wrapper
  operands or successful primitive evaluation as applicable.
* [`FromLog`](../interop/aeneas/hayate-source/Jointfromlog.lean.in)
  checks [`Form.Ordered`](../interop/aeneas/hayate-source/Jointorderform.lean.in)
  against the two recorded operation lists. The form selects the suite
  and gate layout. Batch v16 needs at least two gates. The remaining
  checks concern the positions of the local segments, the headers,
  the shared product and lookup, successful helper calls, copied cells
  and opening queries.

A [single traversal](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshCoverage.lean)
at any successful resource bounds covers every reachable private frame.
[Path uniqueness](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshFuel.lean)
fixes the passages, final heap and state across successful bounds.
[`checkAt_same`](../interop/aeneas/hayate-source/Jointrunat.lean.in)
proves that changing these bounds preserves the checklist result.
The traversal is a finite mathematical specification. It uses unique
choice to recover passages of a frame and does not require equality
testing on Rust heaps.

The [instrumentation](../FormalProof4FHE/HasteBoots/HayateJointSurfaceRecordedTokens.lean)
records exactly the two operation lists and an empty trailing segment.
[`submittedCall_eq`](../interop/aeneas/hayate-source/Jointreadinput.lean.in)
recovers the prepared vector from each typed submission, including the
translated NAND conversion and wired statement resolution.
[`readback_iff`](../interop/aeneas/hayate-source/Jointreadback.lean.in)
identifies the unique matching pair of opening calls and header.
[`FramesAt.readable`](../interop/aeneas/hayate-source/Jointreadsuccess.lean.in)
proves existence on successful returns with checked frames.
[`runChecked_iff`](../interop/aeneas/hayate-source/Jointbyrun.lean.in)
and [`logChecked_iff`](../interop/aeneas/hayate-source/Jointbylog.lean.in)
connect these checks to the earlier `FrameChecked` hypothesis under the
same inventory and import assumptions. The caller supplies neither an
internal execution trace nor separate operation histories.

[`Form.Ordered.placed`](../interop/aeneas/hayate-source/Jointorderplaced.lean.in)
derives the global positions of the headers, packets, lookup children,
gate draws and final draws in all four layouts. It also derives the two
draw counts and a bound on ordinary queries when the affordable prefixes
have valid feedback. This replaces the separate `Form.Positions` and
whole-history budget hypotheses in the older
[`pq128_of_methods`](../interop/aeneas/hayate-source/Jointbymethods.lean.in) route.

The distinction matters for the Rust tuple sampler, which may retry.
The [bounded reader](../FormalProof4FHE/HasteBoots/HayateJointSurfacePrefixLimit.lean)
inspects up to 2³⁸ + 2³¹ requests, allowing for the openings as well as
2³⁸ ordinary requests. If the ordinary prefix contains a flagged pair,
the [recovery procedure](../FormalProof4FHE/HasteBoots/HayateJointSurfacePrefixScan.lean)
can report it without completing the retry tail. Otherwise
[`affordable_reads`](../FormalProof4FHE/HasteBoots/HayateJointSurfacePrefixAcross.lean)
recovers feedback on the prefixes within the allowance. The
[first-attempt proof](../interop/aeneas/hayate-source/Jointlimitedpair.lean.in)
and [lookup count](../interop/aeneas/hayate-source/Jointlimitedcount.lean.in)
then rule out extra attempts on this path. The
[two-role accounting proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceMessagesBudget.lean)
bounds the ordinary charge by 2²⁰ + 2¹⁹ + 18. The 2¹⁹ term allows
2¹⁶ queries in each of four intervals per role. These intervals cover
the prefix of the header, the span before the shared product, the span
between that product and the lookup, and the span after the lookup
before the next reader. The bound on each interval is part of the
reader hypotheses. These accounting bounds impose no retry limit
on Rust.

For the frame check, [`FrameChecks.local`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshFrameChecks.lean)
derives initialization of each return slot used by a guard or a call.
The release extraction generates [availability certificates](../FormalProof4FHE/HasteBoots/HayateJointSurfaceSlots.lean)
for all 92 methods. Lean checks the forward sets of definite and possible
writes and the backward constraints on paths to success. The
[walk proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshFromWalk.lean)
uses the visited blocks to apply the certificates to each frame.
[Ordinary arguments](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshMaterialize.lean)
are reconstructed from the retained expressions and earlier results.

All 48 selected primitive sites in this extraction use the same
[interpreter](../interop/aeneas/hayate-source/Jointapplystep.lean.in).
The [rank check](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshOrderedForm.lean)
verifies that each of these inputs can read only earlier slots.
Thirty sites use the fixed profile and radix computations. At the other
18 sites, the [name and encoded operands](../interop/aeneas/hayate-source/Jointoperandkey.lean.in)
identify a unique typed input whenever decoding succeeds. The proof
uses a mathematical partial inverse for this step. It then evaluates the
[translated helpers](../interop/aeneas/hayate-source/Jointoffered.lean.in)
and the extracted witness-group scan. Neither the typed input nor the
output of a primitive is a free field of `FrameData`.

The [layout certificate](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshLayoutGap.lean)
shows that the sole erased primitive argument is slot 11 of the schedule checker.
Switching uses the empty slice. For rotation, [`translated_layout`](../interop/aeneas/hayate-source/Jointnativelayout.lean.in)
proves that a successful active check has exactly the reconstructed
layout list. [The symbol table](../interop/aeneas/hayate-source/Jointsourceliterals.lean.in)
fixes the protocol constants and connects the suite and relation bytes
to the Rust initializers. [`FramesAt.values`](../interop/aeneas/hayate-source/Jointframes.lean.in)
recovers the value condition of the earlier [`pq128_of_order`](../interop/aeneas/hayate-source/Jointbyorder.lean.in)
theorem.

Lean [recovers the responses](../interop/aeneas/hayate-source/Jointpackedplayback.lean.in)
from the histories and shared oracle. It [cuts each recorded list](../FormalProof4FHE/HasteBoots/HayateJointSurfaceMessagesPieces.lean)
at the derived draws and [replays all four layouts](../interop/aeneas/hayate-source/Jointassembled.lean.in).
This fixes the cursor and key range for each call, including the selector
after the seven polynomial challenges in v17. The translated calls determine
the circuit documents. The [publication proof](../interop/aeneas/hayate-source/Jointscheduled.lean.in)
checks the messages available at the relevant draws and the
[arithmetic proof](../interop/aeneas/hayate-source/Jointpackedcomputed.lean.in)
connects the results to both openings. No separate replay certificate,
per-helper oracle tape or publication assumption is needed.

The result is conditional on those implementation facts. Installing the
service table leaves its ordinary methods as parameters. The proof does
not yet establish these facts for every success of the concrete compiled
verifier.

### Alternative receipt condition

[`Experiment.pq128_of_receipts`](../interop/aeneas/hayate-source/Jointbyreceipt.lean.in)
bounds that event by 2⁻¹²⁸ under the following hypotheses.

* The device starts from a checked parameter inventory. The decoded
  version matches the suite. The batch v16 path has at least two
  gates. The one-gate v16 theorem uses the direct entry point.
* The successful imports match a method table fixed by setup and public
  labels. This includes the reply, memory changes and updated cursor.
  A method can return a pure result, run an adaptive transcript script
  or invoke the projected port. A successful port needs the registered
  shape, a verified deferred call, matching operands and bounded slices.
* [`ValuesAt`](../interop/aeneas/hayate-source/Jointservices.lean.in)
  checks branch expressions, recorded operands, mandatory equalities
  and [translated helper returns](../interop/aeneas/hayate-source/Jointhelpers.lean.in)
  in visited frames. The interpretation supplies symbols and ordinary
  call records. The PCS operands come from the method selected before
  its oracle calls.
* The final log has a [receipt](../interop/aeneas/hayate-source/Jointreceipt.lean.in)
  for each header prepared from the API inputs, public conversion
  relation, computed labels and submitted proof. A [matching replay](../FormalProof4FHE/HasteBoots/HayateJointSurfaceReportLeg.lean)
  gives the two opening records, ordinary query lists and a common
  payload. Each role needs a transcript between the recorded cursors,
  its scheduled draw count, publication at each challenge and its
  public arithmetic and registration checks. With C ordinary queries,
  the replay must satisfy 7 + 2³¹ + 3C + 19,304,748 ≤ 2⁴⁰.

[`Experiment.pq128_service_receipts`](../interop/aeneas/hayate-source/Jointbyreceipt.lean.in)
specializes the event to the evaluator that uses the
[typed services](../FormalProof4FHE/HasteBoots/HayateJointSurfaceCellsServices.lean)
directly. Its imports match by construction. It models cleanup without
observable writes and takes the remaining setup helpers and methods
as parameters. Both results require the operand and circuit obligations.
[`Experiment.pq128_of_parents`](../interop/aeneas/hayate-source/Jointbyparents.lean.in)
also accepts external cleanup and allocation implementations with explicit
local contracts and a complete frame interpretation.

The [page check](../FormalProof4FHE/HasteBoots/HayateJointSurfaceReportDisplay.lean)
can discharge the replay condition using the completed log alone.
It reads parent challenges directly and finds the [candidate child pages](../FormalProof4FHE/HasteBoots/HayateJointSurfaceReportParents.lean)
by scanning the new child closures between the two recorded cursors.
For a child it drops the seed response from the parent frames preceding
the close. The check requires publication on every candidate page
for that draw. Lean [locates the actual page](../FormalProof4FHE/HasteBoots/HayateJointSurfaceReportPages.lean)
without assuming unique hashes or asking for the internal operation
list. The circuit arithmetic and shared payload still require evidence.

The [reduction](../interop/aeneas/hayate-source/Jointexposed.lean.in)
uses a [unique accepted opening](../FormalProof4FHE/HasteBoots/HayateJointSurfaceReportOpening.lean)
for each recorded set of operands in the same oracle world. The
rotation close fixes the next cursor. [One replay](../FormalProof4FHE/HasteBoots/HayateJointSurfaceReportResult.lean)
suffices even if internal histories differ. The symbols and the replay
can vary per successful return. The monitor stays fixed across worlds.
The earlier [history formulation](../interop/aeneas/hayate-source/Jointbyvalues.lean.in)
uses publication for every pair of histories and bounds the auxiliary
tally by 2³⁸.

### Handling exceptional challenges

[`Experiment.pq128_of_screened`](../interop/aeneas/hayate-source/Jointbyscreen.lean.in)
and `Experiment.pq128_service_screened` use the decoded circuit proofs
below. A [successful return](../interop/aeneas/hayate-source/Jointscreencalls.lean.in)
must always satisfy the log charge bound. Its frame observations, helper
calls and ordinary circuit equations are required only if the following
scan is clear. This matters when a sampler reads past its finite tape or
the lookup verifier retries a reciprocal challenge.

The proof reader scans the effective challenge addresses in the two logs.
It reads each response from the same oracle, looking for a tape that
cannot supply 548 words or a cancellation test that fires at adjacent
positions in the encoded parent transcript. Either
[flag](../FormalProof4FHE/HasteBoots/HayateJointSurfaceExceptionFlag.lean)
produces a report for an exception already included in the bound.
When the scan is clear, [coverage](../FormalProof4FHE/HasteBoots/HayateJointSurfaceExceptionCovered.lean)
gives `HayateRustPairs.Safe` at every prefix length of the combined draws.
The [cost proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceExceptionCost.lean)
uses disjointness of the challenge and retained receipt addresses to
fit the scan into the same 2⁴⁰ queries. The Rust verifier is unchanged.
[`Experiment.Screened.envelope`](../interop/aeneas/hayate-source/Jointbyscreen.lean.in)
bounds the failure mass pointwise by a function with average at most 2⁻¹²⁸.

### Shared rows on an accepted return

The [screened proof](../interop/aeneas/hayate-source/Jointexposed.lean.in)
also handles conflicts in a directory. It [replays both openings](../FormalProof4FHE/HasteBoots/HayateJointSurfaceAliasReplay.lean)
from their operands and successful returns before using the circuit
equations. The proof collects the usual digest receipt and stays within
the [same query allowance](../FormalProof4FHE/HasteBoots/HayateJointSurfaceAliasCost.lean).
There are two cases.

* If no collision-free record contains those answers, the receipt
  [exposes a conflict](../FormalProof4FHE/HasteBoots/HayateJointSurfaceAliasReceipt.lean).
  The clean measurement event already supplies such a record, so the
  same bound covers this case.
* Otherwise both openings resolve in that record. Equal commitments
  give identical descriptors. In a shared group the slot determines the
  table. Rust assigns a distinct group to each singleton, so Lean
  [proves separately](../FormalProof4FHE/HasteBoots/HayateJointSurfaceAliasSingle.lean)
  that its width and row index agree with the original table. This gives
  [the same physical row](../FormalProof4FHE/HasteBoots/HayateJointSurfaceAliasAddress.lean)
  whenever the caller aliases two logical rows.

The [remaining checks](../FormalProof4FHE/HasteBoots/HayateJointSurfaceAliasDelivered.lean)
receive both successful openings, their profiles, validated stages, root
orders, row compatibility and transcript replays. The verifier obtains
this evidence separately for each successful return.

### Decoding the submitted circuit proofs

[`Experiment.pq128_of_documents`](../interop/aeneas/hayate-source/Jointbydocuments.lean.in)
and `Experiment.pq128_service_documents` give the same bound using a
[per-return check](../interop/aeneas/hayate-source/Jointdocumented.lean.in).
They retain the inventory and frame conditions above. The first theorem
also uses the external import condition. The second uses the installed
service table. In place of a separate domain witness and a freely
chosen circuit pair, the check uses one
[layout](../interop/aeneas/hayate-source/Jointdocument.lean.in) and the
typed submission. A layout fixes the API, suite, protocol version,
gate count and registry sizes. It supplies the late transcript segments,
plans and other arguments to the terminal helpers.

| API | Main and key products | Monomials | Extractions |
| --- | --- | --- | --- |
| Direct v16 | Two plain products | One | One |
| Batch v16 with k ≥ 2 | Six trials each | One per gate | One per gate |
| NAND or wired v17 with k = 1 | One shared trial each | One prefix product | One |
| NAND or wired v17 with k ≥ 2 | Six trials each | One prefix product | One per gate |

[`Form.Calls.read`](../interop/aeneas/hayate-source/Jointdocumentcalls.lean.in)
proves that successful helper checks determine a unique pair of
documents as a function of the public claim. The following steps
produce that pair.

* [Both lookup proofs](../interop/aeneas/hayate-source/Jointgkrread.lean.in)
  come from the same payload. The [count and tree proofs](../interop/aeneas/hayate-source/Jointgkrtables.lean.in)
  use the translated total checks, initial evaluations and layer loop.
  They recover the submitted counts, all 18 and 13 top pairs and the
  two paths of depths 20 + e and 10 + e, where e is the gate index width.
  The [lookup compiler](../FormalProof4FHE/HasteBoots/HayateJointSurfaceDocumentTables.lean)
  determines the common multiplicity page, routes and physical slots.
* The [zero check](../interop/aeneas/hayate-source/Jointpackedzero.lean.in)
  recovers exactly 8 × 31 first words and 46 words per later round.
  The [shared loop](../interop/aeneas/hayate-source/Jointpackedseries.lean.in)
  reads every trial at its actual index. Direct and shared evaluations
  come from the [corresponding typed fields](../interop/aeneas/hayate-source/Jointpackeddata.lean.in).
* Each [late check](../interop/aeneas/hayate-source/Jointpackedlate.lean.in)
  uses the query returned by the zero check, executes the
  [appropriate terminal helper](../interop/aeneas/hayate-source/Jointpackedterm.lean.in)
  and checks its returned factors. Each extraction reads the
  [accumulator and proof at the same gate index](../interop/aeneas/hayate-source/Jointpackedgates.lean.in).
  [Registration](../FormalProof4FHE/HasteBoots/HayateJointSurfaceDocumentPair.lean)
  follows for both roles of the resulting pair for every outcome.

### Replaying the lookup verifier

For an ordinary segment, [replay](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFeedbackReplay.lean)
can be split at a helper call. A [successful field draw](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFeedbackReplies.lean)
then yields the value from the corresponding oracle tape. The
[translated lookup checks](../interop/aeneas/hayate-source/Jointlookupexec.lean.in)
recover the count tests, products, tree, terminal comparison and
batched projection from those draws and the submitted data. For rotation and key switching,
[the stage proofs](../interop/aeneas/hayate-source/Jointstageterminal.lean.in)
use the gate index, six copied coefficients, issued query and recorded
opening operands to establish the terminal equations. The
[segment check](../interop/aeneas/hayate-source/Jointsegmentchecks.lean.in)
uses the registry selected by the early result on the recorded tapes.

[Form.Regular.of_segments](../interop/aeneas/hayate-source/Jointbysegments.lean.in)
combines both roles on one public claim and log. It requires the form's
call checks and, for each role, the segment boundaries and translated
stage, message publication, and either a retry or early and late product
checks linked to the registered opening.

The segment formulation takes the feedback and publication checks
as inputs. The [method formulation](#successful-helper-calls-on-the-recorded-operations)
derives them from successful calls at the specified positions in the histories.

### How the evaluator establishes the frame checks

The [control-flow certificate](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshCertificate.lean)
checks all 5,009 normal blocks of 92 Rust methods. Each saved result
has a fixed rank. Each edge preserves or increases the rank, and
leaving a block that saves a result strictly increases it. Therefore
[`Fresh.available`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshVisits.lean)
derives both the operand form and the freshness of the result slot,
including on paths with loops.

The [stack proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceCellsStack.lean)
follows updates through moves, aliases, captures and nested calls.
A writeback may clear a whole cell or restore its original branch value.
Subobject updates preserve the enclosing discriminant. Silent calls
preserve the cursor and log. The [foreign call proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshEffects.lean)
recovers transcript actions and deferred openings. Only block 0 of
methods 35 and 36 can invoke the projected verifier. The
[private method inventory](../FormalProof4FHE/HasteBoots/HayateJointSurfaceFreshPrivate.lean)
is disjoint from all 15 public and helper contracts. Together these
facts derive [`Inspected`](../interop/aeneas/hayate-source/Jointinspected.lean.in)
from the remaining live data checks.

### What acceptance establishes about the submitted proof

The [caller proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceParentsProvenance.lean)
tracks the original proof allocation and public setup from the initial
heap to each reached batched role. It follows private mutable borrows,
the rotation return, the two fresh boxes on the NAND path and the slice
views passed to key switching. The
[assembled methods](../FormalProof4FHE/HasteBoots/HayateJointSurfaceParentsHost.lean)
satisfy all four local contracts for writes, cleanup, boxes and views.
[`Inspected.atCall`](../interop/aeneas/hayate-source/Jointbyparents.lean.in)
therefore derives the packet reference, configuration and gate count at
each such entry from the submission and the checked execution.

[`AtCall.dimensions`](../interop/aeneas/hayate-source/Jointatcall.lean.in)
derives the sizes from a successful evaluator return. The
[entry path check](../FormalProof4FHE/HasteBoots/HayateJointSurfaceLoopFirstBlocks.lean)
accounts for the 116 blocks that lead to the scans at block 79 of
fused rotation, 89 of prefix rotation and 84 of batched switching.
[Following the Rust arguments](../FormalProof4FHE/HasteBoots/HayateJointSurfaceLoopArrivals.lean)
gives the gate counts, configuration borrows and decomposition digits.
The [translated radix calls](../interop/aeneas/hayate-source/Jointradixreturns.lean.in)
succeed on the public profile. The rotation length is 2,097,152
and the two digit counts are 8 and 13. The caller proof follows
these values through `map_err`, branching and field moves.

The [proof writer](../interop/aeneas/hayate-source/Jointstable.lean.in)
preserves the complete submission under address relocation. The
[packet projections](../interop/aeneas/hayate-source/Jointpacketcells.lean.in)
follow the wired v17 wrapper and the two version-specific key-switch
fields. The [memory proof](../interop/aeneas/hayate-source/Jointmatrices.lean.in)
then relates the typed vectors to the lengths inspected by Rust.

The [preflight proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceLoopStarts.lean)
calculates the inputs to 29 imports from the extracted local operations.
The [v17 scan](../FormalProof4FHE/HasteBoots/HayateJointSurfaceLoopPrefixProof.lean)
constructs all three captures and reads the first borrow width through
the actual vector index. The [rotation](../FormalProof4FHE/HasteBoots/HayateJointSurfaceLoopRotating.lean)
and [switching](../FormalProof4FHE/HasteBoots/HayateJointSurfaceLoopSwitching.lean)
invariants carry the current gate and the first width around every
iteration. The [combined table](../FormalProof4FHE/HasteBoots/HayateJointSurfaceLoopComplete.lean)
implements these 29 sites and 21 intervening host calls. The
[closure proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceLoopAny.lean)
checks the Boolean response and iterator position at the first
mismatch or the end. The number of iterations, row indices and comparison
results are derived. The earlier
[`pq128_of_roles`](../interop/aeneas/hayate-source/Jointbyroles.lean.in)
also works with direct evidence of the live comparator operands.

For a batch, [the frame proof](../FormalProof4FHE/HasteBoots/HayateJointSurfaceRoleFrames.lean)
recovers the actual two verifier bodies and their event lists. The
[control-flow certificates](../FormalProof4FHE/HasteBoots/HayateJointSurfaceLoopMasks.lean)
check every possible edge on a route to the required transcript
append. [The loop invariant](../FormalProof4FHE/HasteBoots/HayateJointSurfaceLoopWalk.lean)
counts completed rows and the tests already passed in the current row.
[The machine-word calculation](../FormalProof4FHE/HasteBoots/HayateJointSurfaceLoopWords.lean)
uses the release arithmetic, including 64-bit wrapping. The proofs
also check the indirect read of the ring dimension and the two range
exit tags.

The source compares each borrow width with the first width of its
role. [Counting the actual roots](../FormalProof4FHE/HasteBoots/HayateJointSurfaceUniform.lean)
then fixes those widths. With a positive gate count, rotation has
17 coefficient roots and two borrow roots per gate, plus one initial
root per fused gate. Switching has 14 coefficient roots and 12 borrow
roots per gate. The public banks contribute 16 and 13 roots respectively.
The direct call puts its public roots before the borrow list.

[`derived`](../interop/aeneas/hayate-source/Jointderived.lean.in)
constructs a unique header for the prepared inputs. It fixes both
public banks, all four contexts, submitted digests and gate words.
Both roles use the same 2,048 final accumulator words per gate. This
rules out supplying an independent session or a different accumulator
for the key switch.

### Accounting for the recorded calls

The proof replays the recursive evaluator as an adaptive reader.
Lean proves that recording the two pre-call operand records and
ordinary query keys preserves every returned frame and the original
[failure event](../interop/aeneas/hayate-source/Jointerasure.lean.in).
The reader obtains each response before choosing the next operation.
This removes the separate cross-world history agreement hypothesis
of the graph-level proof. A successful deferred call costs at most
4,524,316 queries by
[`Logged.opening_cost`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceSinglePort.lean).
The conservative total adds seven setup queries and 2³¹ for both
observed calls to the adaptive verification charge above, including
the second pass that reconstructs the report. The log charge determines
the bound by [CallLog.bill](../FormalProof4FHE/HasteBoots/HayateJointSurfaceReportOpening.lean).
[`Experiment.Receipts.envelope`](../interop/aeneas/hayate-source/Jointbyreceipt.lean.in)
gives the pointwise majorant.

### Typed Rust caller

`ProjectedTyped.Trial` fixes a verifier and public evaluation key for
each setup. Decoding a measurement yields a choice of the four entry
points, a public input and a typed proof. Only the public gate count
is fixed by the experiment. The proof's vector lengths are arbitrary.
A failed decode cannot win. The adversary supplies neither a claim
nor a transcript certificate.

[`Submission.accepts`](../interop/aeneas/hayate-source/Jointbound.lean.in)
means that the API received these arguments and the selected Rust
caller graph returned successfully. A failure is an acceptance for
which [`Correct`](../interop/aeneas/hayate-source/Jointevaluation.lean.in)
is false. This tests the header and the 2,048-word accumulator at
every gate. Both halves of the handoff are read from the submitted
words. The evaluation includes correct ciphertexts, agreement with
the canonical trace and unique extraction. Wired v17 covers internal
wires as well as the requested outputs.

The theorem requires
[`ProjectedPublic.Verifier.Registered`](../interop/aeneas/hayate-source/Jointrelease.lean.in)
for each decoded submission that succeeds in some byte world. The
same interface must work in all such worlds. The proof reconstructs
the original claim from the public inputs, posted gate fields and
submitted accumulators. It checks the input adapters, identifies both
opening objects in the typed proof, and obtains the protocol and
profile comparisons from the caller. The remaining hypotheses cover
profile configuration, agreement on the public context, causal query
order, local operations, transcript initialization and circuit
publication. See [`Foreign`](../interop/aeneas/hayate-source/Jointverifier.lean.in)
and [`Publication`](../interop/aeneas/hayate-source/Jointpublication.lean.in)
for their precise statements. The typed argument and heap writers
do not establish a simulation for every Rust instruction.

### Caller graph

[`Caller.Application.success`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceSource.lean)
takes the public parameter bundle, verifier setup, input and submitted
proof. It asks for a normal successful run at the selected direct v16,
batch v16, NAND v17 or wired v17 root. A partial decoder assigns the
application and the claim to a measured output. A decoding failure
cannot win. The event in [`Caller.Game.failure`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceSecurity.lean)
is a decoded success for which the claim fails or extraction returns
nothing. The predicate contains no assumed transcript certificate.

The theorem is conditional on [`Caller.Interface.Laws`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceSemantics.lean)
for each decoded application. Its hypotheses describe the link between
the Rust graph and the ideal byte experiment.

* The registered profile, input length and trusted public setup must
  match the selected suite. The first cursor must start on the main
  transcript. The two public context digests and the evaluation key
  determine the bank roots in each byte world.
* Local operations must implement the stated column, input conversion,
  root array, opening and transcript semantics. This includes normal
  execution of the projected verifier bodies and representable byte
  slices. Lean derives commitment order from the nested payload,
  including the wired wrapper, and proves uniqueness of both returned
  transcripts for fixed opening operands.
* For a fixed public setup and measured output, two histories with
  identical prior queries and replies must agree on the next query
  or on the final opening arguments. The histories are indexed by
  public roots and, for switching, the restored rotation cursor.
  [`SurfaceLanguages`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceLanguages.lean)
  builds a reader pair from this determinism property. A sample and
  its receipt are separate operations. One pair works for all worlds.
* The original claim must agree with the public header, the key and
  commitment arrays must be read from the corresponding fields, and
  the circuit must publish the required messages and satisfy the
  registered arithmetic and lookup checks. These checks use only
  replies from the ordinary circuit prefix. The change in the draw
  counter must agree with that prefix's schedule.
* Across both ordinary segments the auxiliary tally is at most 2³⁸.
  Hashes and checkpoints each cost one, and typed identity draws cost
  two. [`SurfaceAccounting`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceAccounting.lean)
  charges other operations to the schedule and child count, then
  derives the full verifier budget.

These obligations still require implementation proofs. In particular,
the bound does not certify every execution of the compiled binary.
`Game.Registered.envelope` provides the integrable majorant under the
same hypotheses.

### Intermediate acceptance certificate

[`Submission.accepts`](../FormalProof4FHE/HasteBoots/HayateJointPackedReadEvent.lean)
requires all three of the following.

* `Pair.Checked` and `Notice.Execution.Checked` connect the original
  statement, key roots, table slots, orders and row counts to the two
  calls. The prefix must have a valid token trace, transmit the
  registered circuit messages at each draw and pass the packed
  circuit checks. Each deferred proof must parse completely and
  return normally with the claimed parent and child transcripts.
  The run enters through the plain or lifted forwarding method,
  including the parent reborrow, nested transcript initialization and
  directory resolver. Direct v16 also runs the witness-group check
  on both proof directories. That scan skips the public-key interval
  and compares the early and late commitments, slots and group sizes.
  The resolver checks lengths, slot offsets, row order, tree digests
  and commitments. The supplied grouping result must
  follow the LiftWHIR insertion algorithm. The Aeneas proof
  `packing.projected.executed` in
  [Packing.lean.in](../interop/aeneas/hayate-source/Packing.lean.in)
  discharges that last requirement from the translated Rust call.
* `Submission.Ran` requires executions of the two supplied readers
  with those exact requests, bytes, cursors and call lists. For each
  role the fork and finish inputs and the BatchFold field receipts
  must fit the byte limit. [`Range.domains`](../FormalProof4FHE/HasteBoots/HayateJointPackedReadLimits.lean)
  proves these length checks are equivalent to full address coverage
  on checked runs. Lean derives domain separation, the seed address
  and all bounds for the key banks, directory and projected opening.
* `Submission.allowed` checks the verifier charge above.

The theorem quantifies over arbitrary submitted proof bytes satisfying
these checks. It requires no honest prover or separate submitted hash
log. [`Caller.from_source`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceSource.lean)
derives these three conditions from the extracted graph and the
stated method and circuit obligations. The predicates `Reader.Starts`
and `Reader.Arrives` also allow an explicit implementation of a reader
to be verified one method at a time.

| Lean files with prefix `HayateJoint` | Role in the proof |
| --- | --- |
| `Opening`, `Groups`, `Binding`, `Slots` | Independent coefficients bind rows across authenticated trees. |
| `Budget`, `Shared`, `PQ` | Both openings and the outer protocol share one digest database. |
| `SurfaceObservedPQ`, `SurfaceReview` | Bound the observed evaluator and recompute both calls from the recorded operands. |
| `SurfaceScript`, `SurfaceRouter` | Compile transcript operations and projected imports to deterministic byte programs. |
| `SurfaceInstrument`, `SurfaceObserver` | Prove that logging preserves evaluator outcomes and implements the recorded query budget. |
| `SurfaceRefinement`, `SurfacePortMemory` | Derive graph runs from local frame invariants and check both heap relocations. |
| `SurfaceReachable`, `SurfaceProvenance`, `SurfaceRoleFrames` | Recover the visited Rust frames for both calls, including their local execution histories. |
| `SurfaceLoopTargets`, `SurfaceLoopWalk`, `SurfaceLoopResult` | Derive all per-gate checks from the preflight branches and local input slots. |
| `SurfaceLoopWiring`, `SurfaceLoopFootprint`, `SurfaceLoopStarts` | Reduce per-iteration reads to the inputs on entry to each role's preflight. |
| `SurfaceLoopComplete`, `SurfaceLoopEarlyRouter` | Compose preflight imports and prove the write restrictions used along the paths. |
| `SurfaceLoopFirstBlocks`, `SurfaceLoopArrivals` | Derive all three scan states from the inputs of the selected role calls. |
| `SurfaceUniform`, `SurfaceScalar`, `SurfacePerGate` | Recover the submitted array dimensions and exact borrow counts. |
| `SurfaceDescriptor`, `SurfaceProvision` | Encode the public parameter descriptor and derive setup labels in the same byte world. |
| `SurfaceCompiled`, `SurfaceSemantics` | Derive the graph-level public success bound. |
| `SurfaceSource`, `SurfacePair` | Recover the two registered role checks and the adaptive verification certificate. |
| `SurfaceStrategy`, `SurfaceLanguages` | Construct byte readers from histories, including field receipts and pre-call operands. |
| `SurfaceOrigin`, `SurfaceUnique` | Identify the submitted commitment arrays and the unique accepted opening. |
| `SurfaceAccepted` | For all four projected roots, recover both PCS calls, the exact key-switch handoff, and the two submitted proof fields from one accepted run. |
| `SurfaceTable`, `SurfaceForwards` | Kernel-checked control paths for the four projected PBS entry points and their callees. |
| `LibraryEquivalence`, `EngineComplete` | Normal success of extracted `Code::verify` and `verify_deferred` agrees with the typed verifier under the given call semantics. |
| `SurfaceGet`, `SurfaceLift`, `SurfaceExecuted` | Execute the parameter accessors, lift test, row projection and both forwarding methods. |
| `EngineInitCalls`, `EngineResolveExecuted`, `NoticeResolved` | Transcript initialization and directory resolution run inside the extracted verifier. |
| `SurfaceGroupResult`, `SurfaceGroupCall`, `NoticeGrouped` | The direct witness-group test agrees with the delayed header condition. |
| `NoticeChecked`, `PackedPair`, `PackedVerified` | Accepted circuit traces and deferred calls give a registered packed verification. |
| `PackedAfterLimit`, `PackedReadDriver`, `PackedReadOutput` | Adaptive verification after measurement recomputes the complete report. |

[`Caller.accepted`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceAccepted.lean)
starts from an arbitrary `HayateRustRun.Run` of the projected caller
graph with the configured rotation key. It keeps the input-adaptation
steps, the profile comparisons, the exact schedule arguments and
the consecutive states at both calls. `Trace.Accepted.submitted_proofs`
identifies the two proof objects, including the inner payload of a
wired proof. The theorem still takes a model of external operations.
[`Caller.openings`](../FormalProof4FHE/HasteBoots/HayateJointSurfaceOpenings.lean)
interprets the two nested calls via the typed port. The release
translation checks for the input adapters, registry, columns and root
builders are in the `Jointinputs`, `Jointregistry`, `Jointcolumns` and
`Jointroster` templates under `interop/aeneas/hayate-source`.

The caller check extracts `vfhe/examples/hayate_projected_verifiers.rs`
and the projected PCS library with Charon, using release settings.
It validates the four concrete Goldilocks, sextic and SHAKE instances.
For each of the 20 nested verifier bodies, the ULLBC encoding in the
caller extraction must reproduce the checked library encoding after
one consistent renaming of crate-local symbols. Locals, field accesses,
variant numbers, branches and literals stay fixed. This comparison
runs in Python. Lean checks the control-path certificates and reasons
about the resulting program representations.

## Single weighted opening

In the namespace
`FormalProof4FHE.HasteBoots.HayateSwitch.Wire.Replay`,
start with **`Rust.Release.binding`** and **`Rust.Release.extraction`**.
The setup is sampled independently of the oracle and disclosed to
the prover. For each setup choose any finite circuit in
`Single.Xof.Prover` and any map from its measured output to a submission.
The circuit has at most 2⁶⁴ reversible oracle calls. Its finite input
and response limits are parameters. The same input always gives the
same byte stream, including for requests made by the verifier.

* **Binding.** The prover can supply the original row-major table,
  public statement and proof together. With probability at most
  2⁻¹²⁹ the table has the right length, the full commitment to this
  table matches the submitted root, and the verifier accepts incorrect
  weighted targets or incorrect first sample replies. Equality of
  field values uses the field interpretation of the raw limbs.
* **Extraction.** The theorem uses the concrete vector extractor.
  Choose any predicate on setup and measured output.
  Let P be the probability of selected acceptance in the original
  experiment. Let E be the mass of selected acceptances with successful
  recovery in the measured experiment. Lean proves
  **0 ≤ P − E ≤ 2⁻¹²⁹**. The instrument is independent of the
  predicate. Recovery includes a verified receipt whose digest entries
  occur in the collision-free database. There is a unique base message
  agreeing with the first reconstructed word on at least the required
  number of columns and matching the first sample replies. The
  extractor returns this message and its weighted targets match.
  The theorem compares two experiments. It does not bound the
  extractor's running time or give a conditional error probability.

Both statements allow a choice of role and of direct or chunked
weight binding. A submission may carry arbitrary vectors or encoded
proof bytes. The experiment does not assume a proof was made by
the honest prover. The binding statement charges the additional
reads for reconstructing the full original commitment.

### What the extractor returns

`Rust.emit` takes the ticket, challenge coins, continuation and measured
database. It returns either nothing or the original prover output and
a row-major list of canonical 64-bit words. It never chooses a message
using the claimed targets to resolve ambiguity. `Rust.decodeAt_spec`
proves the exact singleton test and `Rust.emit_spec` includes the target
check and logged acceptance. This is a mathematical finite search.

By `Rust.Release.replay_iff`, every successful return has a collision-free
database and a consistent log. In **every** byte oracle extending that
database with the same challenge feed, the submitted request accepts
at the same cursor with the same unique message and correct claims.
`Single.Xof.realize_consistent` constructs one such oracle. This
completion preserves later bytes and unrecorded non-challenge inputs.
The completed oracle need not be the original random oracle.

`Rust.decides` proves that almost surely, every setup file and every
submitted request reaches acceptance or rejection. In
`Single.Xof.measured_total` this holds simultaneously for all finite
address bounds, challenge prefixes and measured databases in the
completion. Neither result puts a deterministic retry limit on the
field sampler.

### What an accepted standalone Rust frame means

`HayateSwitch.Source.Model.runs_iff` relates a normal true return of
the extracted `reduction::protocol::verify` body to
`Rust.verify = .done t` in both directions. It fixes the **same**
cursor `t`, including the query and draw logs. It quantifies over the
public setup, hash backend, response feed, statement and arbitrary
proof vectors. It requires no shape premise, trace or supplied receipt.
`Rust.Release.parsed` adds setup loading and full byte consumption.
The measured extractor has a separate receipt for its own execution.

The machine runs the Charon release blocks from entry, with shared
references interpreted as values, mutable receivers named by slots,
64-bit wrapping arithmetic, storage markers and normal drop edges.
The proofs reconstruct each iterator offset and use the actual move
flags during successful cleanup. The terminal checks cover exactly
the point prefix and the suffix of sorted, deduplicated column values.
The converse constructs normal acceptance for every successful vector
evaluation, even with arbitrary inactive locals at each join.

The call semantics is explicit. `FrameCalls` interprets the standard
container operations and the extracted prepared-weight accessor.
`FrameEngine` fixes the remaining local operations before any proof
arrives. They use typed values for field elements, equality weights,
indices and residuals. `FrameHeader` accounts for setup and prepared
weight hashing. `FrameColumns` checks all six base-field projections.
The equivalence concerns acceptance. A stopped frame does not by
itself distinguish rejection, exhaustion or failure to return.

### Where to look in Lean for the standalone opening

All files in this table are in `FormalProof4FHE/HasteBoots` with the
prefix `HayateSwitch`.

| Files | What they establish |
| --- | --- |
| `Certified`, `Roots` | The randomized design gives the interactive guarantee for both schedules at the actual roots. Setup failure has mass at most 6 · 2⁻²⁶⁸. |
| `Parameters`, `Independent`, `Material` | The ordered setup inputs, uniform joint law, and exact file acceptance condition. The loader checks every limb in both roles. |
| `RejectLaw`, `RejectTotal`, `RejectMean` | Rejection sampling of 64-bit little-endian words terminates almost surely and yields uniform field elements. |
| `Bincode`, `Slices`, `Preflight`, `Projection` | Proof parsing, full consumption, shape checks and conversion of lists to indexed tables. |
| `VecSteps`, `VecLoop`, `VecRefine`, `VecEntry`, `VecVerifier` | The vector traversal and the dependent packet verifier have the same outcome, including the cursor. |
| `Source`, `FrameEval` through `FrameReturn` | The extracted normal blocks, operational semantics, guard checks and live inputs at each call. |
| `FrameVectors` through `FrameRefinement`, `BackFrame` through `FrameEquivalence` | Forward and reverse proofs for both schedules, including the initial transcript, all loops and exact cursor. |
| `FrameFile`, `FrameSecurity`, `FrameReplay` | The two probability statements and consistent replay with normal frame acceptance. |
| `ReadPacket`, `ReadHonest` | Accepted verification and digest recording use at most 23,611 reads. With the complete original tree the bound is 4,217,913. |
| `ByteOpened`, `Found` | The measured recovery predicate and the unique message selected from the database. |
| `XofQuery`, `XofAll`, `XofSecurity`, `Fresh` | The reduction to a finite prefix keeps the later bytes shared. The final experiments use independent fresh setup and an unrestricted verifier stream. |
| `VecExtraction`, `VecClaims`, `VecOriginal`, `VecBinding` | `Rust.execute_iff` relates acceptance to a parsed setup and packet. `Rust.accurate_iff` relates the indexed equations to submitted lists. These yield the two bounds above. |

## Reproduce the checks

From the root of FormalProof4FHE, with HasteBoots and the paper as
sibling repositories, run

```sh
python3 scripts/check-hayate-joint.py
python3 scripts/check-hayate-joint-source.py
python3 scripts/check-hayate-joint-surface.py
python3 scripts/check-hayate-kernels.py
(cd ../HasteBoots && cargo test --locked --offline --release -p pcs --features projected-pbs --lib projected)
lake build FormalProof4FHE.HasteBoots.HayateSwitchXofTotal FormalProof4FHE.HasteBoots.HayateSwitchFrameReplay
python3 scripts/check-hayate-projected-source.py
python3 scripts/check-hayate-alternatives.py --paper ../HayateBoots-paper
```

The joint checks build the Lean endpoints, audit theorem dependencies
and compare 602 normal blocks and 212 declaration identities from the
projected PBS library. The caller check covers 5,009 normal blocks
across 92 methods and regenerates the four typed proof encodings and
heap writers. The kernel check assembles the Aeneas translations and
the typed public theorems, then audits their axiom dependencies.
The source checks use the pinned Charon
toolchain and an offline locked release build. The standalone check compares the
170 normal blocks, accessor, call signatures and local source
fingerprints, checks the associated degree and audits the theorem
axioms. Inspect a source change before regenerating with `--write`.

Omit `--paper` to skip comparing the two deterministic appendix CSVs.
The script runs Rust, independently replays six verifier receipts
in Python, checks all 8,495,104 fresh weights and exercises malformed
inputs. It checks the Lean schedules and the axiom dependencies of the
listed theorems, allowing only `propext`, `Classical.choice` and
`Quot.sound`.

The example's `setup` command produces a 67,960,832-byte file. The
proof assumes independent uniform bytes for generation and an
authentic setup. Parsing cannot certify randomness. The fixed seed
used to reproduce benchmark timings lies outside this experiment.

The trusted boundary includes Charon extraction and translation,
the frame interpretation of references and drops, and the contracts
of calls interpreted mathematically, including arithmetic, hashing,
the sparse backend and iterator adapters. Source fingerprints detect
edits but do not prove the contracts. Compiler correctness, allocator
and runtime behavior, concrete SHAKE and the operating system random
source remain outside the theorems.
