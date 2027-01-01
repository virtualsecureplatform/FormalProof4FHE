# HayateBoots proof guide

The paper calls the fused layout Protocol 16 and the prefix layout
Protocol 17. The implementation lives in the HasteBoots repository.
This guide covers the non-hiding, no-grinding, unit-column BatchFold
profiles using Goldilocks. The native dimension is 728 and the polynomial
degree is 1024. All Lean module names below are relative to
`FormalProof4FHE.HasteBoots`.

The [projected code proof guide](HayateProjected.md) covers replacing
both opening schemes in the packed protocols. It explains the joint
2⁻¹²⁸ bound for public Rust success under the projected method and
circuit contracts, and the separate binding and extraction experiments
for a single recursive opening.

## What follows from the proofs

For one to 1,024 gates at blowups 2, 4 and 8, the **ideal byte
experiment** bounds the probability of accepting a wrong ciphertext
or handoff and the probability of accepting without a recoverable
canonical trace. Each bound is **2⁻¹³¹** under the history and
verification conditions below. Both roles use the same digest database.

| Layout | Single gate | Two or more gates |
| --- | --- | --- |
| Fused | `HayatePq128.one16` | `HayatePq128.protocol16` |
| Prefix | `HayatePq128.one17` | `HayatePq128.protocol17` |

`HayateQueryPq128` provides the same four results with a bound on
actual calls in accepting runs. For a verifier that computes its own
public setup and checks the budget, use **`HayateBudgetSecurity`**
or **`HayateBudgetProgram`** as described below.

For the raw Rust evaluator, start with
[`RustMachine.Native.SourceRun.any_return`](#from-the-ordinary-rust-evaluator-to-the-security-bound).
It covers arbitrary typed submissions subject to the local simulation
contract, the ideal oracle and the resource limits below.
[`Native.Checked.any_return`](#what-an-ordinary-verifier-return-establishes)
is the corresponding result for the control-flow projection of the
WHIR entry points. For the projected code replacement, use
[`ProjectedTyped.Execution.Experiment.pq128_of_methods`](HayateProjected.md#successful-helper-calls-on-the-recorded-operations).

For a general verifier the four layout theorems require
`HayateConformance.Conforms`. It says that acceptance and the claim
are determined by finite reads. Outside the charged exceptions, each
accepted execution has the two ordered segments, a decoded proof,
and public phase data and equations as specified below. The theorem
recovers the request names and the hash log from the actual queries.

For a reference verifier, use the same four names in
`HayateReference`. Its native command driver automatically has finite
successful reads and linked histories. It checks the rest locally with
`HayateInspection.accept`. Each role has a fixed `HayatePublication.Policy`
that binds the announced data. The bound holds for any such pair of
policies and any packet decoder. It is a soundness result. It does
not guarantee that an honest packet will pass the inspection.

For setup from the **public evaluation key and blowup**, use the same
four theorem names in **`HayatePublicSecurity`**. The verifier queries
the oracle for the initial profile digest and all other setup data.
Use `HayatePublicStart.start` with the key and the initial proof
state. The driver can consult the result of setup. Count both phases
in the verifier budget. See [Public statements and the trusted setup](#public-statements-and-the-trusted-setup).

`HayatePublicResult.Guarantee` has five conclusions.

| Projection | What it proves |
| --- | --- |
| `inspected` | Each integrity and extraction failure event with the local inspection has mass at most 2⁻¹³¹. |
| `equivalent` | On every finished, accepted driver run, the sampled opening test and full public-column inspection give the same verdict. |
| `evidence` | Every accepted, inspected execution outside sampler exceptions and collisions has the statement, authentication and receipt evidence below. |
| `ordinary` | The same 2⁻¹³¹ bounds hold for the original decision when all its accepted executions pass inspection. |
| `pq128` | Both original bounds are at most 2⁻¹²⁸ if accepted executions outside inspection have mass at most 7 · 2⁻¹³¹. |

For the same result with the online checks required even on charged
exceptions, use `HayatePublicInspection.strict`. To keep a caller's
initial profile identifier, use `HayateOnlineSecurity`. In that case
the identifier must agree with the verifier's first hash reply on
every accepted regular inspected run.

### Enforcing the budget with the proof record

In **`HayateBudgetSecurity`** the four results take the proof
driver, prover circuit, public proof clock, prover query limit,
initial state and ordinary decision. Supply a bound of at least
1,830 bytes for oracle inputs, a proof of the prover query bound,
the blowup profile, the public key and an extra setup reserve.
The input bound must also cover the proof's requests for them to
succeed. Use a reserve of zero for the formal setup. Use
`HayateBudgetSetup.reserve r` when comparing to a replay with
$r$ parameter requests. The remaining arguments fix the batch
for multiple gates, a fallback claim and the packet decoder.

The inspection keeps the computed setup and the proof record.
It needs no record of setup calls. The comparison checks that
setup cost plus reserve plus proof calls is at most 2⁴⁰. It also
requires `HayatePublicInspection.ready` outside the sampler
exceptions and proof-record collisions already included in the
bound. `HayateProofOnly.missing` identifies this event. The
exception charge is part of the analysis. It gives no reason to
accept a malformed proof. A verifier can demand all online
checks even on exceptional runs, by `HayateProofRecord.stricter`
or `HayateProofWires.stricter`.

`HayateProofRecord.Bound` gives the following conclusions.

| Projection | What it proves |
| --- | --- |
| `reads` | The driver uses finite reads on successful executions. |
| `inspected` | Acceptance with both checks has integrity and extraction error at most 2⁻¹³¹ each. |
| `ordinary` | These bounds hold for the original decision if every accepted execution passes both checks. |
| `total` | Without this premise each bound increases by at most the mass of accepted executions missing either check. |
| `pq128` | Both errors are at most 2⁻¹²⁸ when this missing mass is at most 7 · 2⁻¹³¹. |

Use the same four names in **`HayateBudgetProgram`** for wired
circuits. Its `HayateProofWires.Bound` covers the union of output,
gate and extraction failures and gives a separate plaintext bound.
If a call bound is already known for all accepting runs, use
`HayateCallSecurity` for the full record, `HayateProofSecurity` for
the proof record or `HayateProofProgram` for a fixed wired circuit.
`HayateCallBudget.iff` reduces the bound to the computed setup cost
and calls in the proof driver. `HayateCallBudget.ofSteps` accepts a
bound on the entire clock as a sufficient condition.

For the intermediate verifier with user-supplied message contexts,
use the same four names in `HayateClaimSecurity`. Each reader sees the recovered page
and earlier tapes of its role. It generates the packed equations,
table layout, lookup jobs and sparse requests. The verifier checks the
request order, compares the claims and messages with the packet and
checks the public key rows. Lean derives the two circuit certificates
from those comparisons. See [Transcript message checks](#transcript-message-checks)
for the data still required.

`HayateRemoveInspection.total` proves that omitting the inspection
costs at most the probability of accepting outside it, measured on
the same prover, verifier and oracle. The `transfer` theorem gives
the original bound if all accepted executions pass the inspection.
For the projected source verifier, the [source theorem](#what-an-ordinary-verifier-return-establishes)
derives the required evidence from an accepting call tree. A separate
argument is needed to apply the result to a compiled executable.

The quantum prover starts from a fixed finite pure state of norm at
most one and makes up to 2⁶⁴ reversible calls. Each query can access
any fixed finite response width. We count unnormalized probability
mass for contractions. A deterministic verifier starts from the
computational basis outcome. Each step can read one stream or
do local work. The original step-count results use at most 2⁴⁰
steps. The call-count results allow any fixed finite clock and
charge up to 2⁴⁰ requests on accepted paths. The budget-enforcing
results test that condition locally. A successful run may use a
different number of bytes at each address.

For a fixed public NAND program, the four results in
`HayatePublicProgram` give a single bound on the union of incorrect
gate ciphertexts, incorrect selected outputs and failure to recover
the canonical trace. The driver checks the public output selectors and
the decoder constructs the gate inputs. See [Wired programs](#wired-programs).
The more general theorem
`HayateApplication.wires` covers intermediate wires and output
selection when the verifier checks their correspondence.
`HayateApplication.pq128` gives **2⁻¹²⁸** if the accepted mass
outside the correspondence checks, plus the required honest error,
is at most 7 · 2⁻¹³¹. This joint budget covers disagreement on the
public claim, invalid output selection and decryption errors on the
canonical outputs. The analogous fixed-width results are in
`HayateByteSecurity` and `HayateExternal`.

## Concrete soundness and resource comparisons

`HayateConcrete.protocol16`, `protocol17`, `one16` and `one17`
bound false acceptance in the ideal byte experiment by
$E(q,v)=\operatorname{combined}(2(q+v))$. Here $q$ counts
reversible prover calls and $v$ bounds all verifier calls in
accepting runs, including repetitions. The theorem requires
$q\le 2^{64}$ and $v\le 2^{40}$.
`HayateConcrete.sameFailure` identifies false acceptance with
acceptance without canonical trace recovery. The existing
$2^{-131}$ bound holds throughout this range.

The same four names in `HayateConcretePublicSecurity` include
public-key setup. Their `inspected` conclusion uses $E(q,v)$.
Their `ordinary` conclusion adds the probability of acceptance
outside the inspection. In both conclusions the call bound
includes setup and proof verification. The four results in
`HayateConcreteProgram` give the same query-dependent bound for
fixed wired NAND programs, with a single event covering gate
ciphertexts, selected outputs and extraction. The plaintext
bound adds the honest decryption error on the canonical outputs.

Here are upper bounds checked in Lean with $v=2^{40}$.

| Prover call budget | Inspected error bound |
| ---: | ---: |
| $2^{48}$ | $2^{-157}$ |
| $2^{56}$ | $2^{-147}$ |
| $2^{60}$ | $2^{-139}$ |
| $2^{64}$ | $2^{-131}$ |

`HayateResourceComparison.excludesWithLimits` states a common
success-threshold comparison. Given a work budget $W$, depth $D$,
a bound $b$ on simultaneous oracle calls and a positive work
charge $c$ per oracle call, the theorem uses at most
$\min(\lfloor W/c\rfloor,Db)$ adversary calls. The premises
require that this accounting hold for the chosen resource model.
If the resulting error bound plus the inspection gap is strictly
below the reference success threshold, every adversary covered
by those budgets stays below that threshold.

`HayateResourceComparison.attempts` bounds the union of finitely
many bad events on the same run by the sum of their unconditional
bounds. The events can be correlated. For multiple adaptive
submissions, the experiment must represent their shared state and
charge all calls leading to each event.

**PQ128** denotes the $2^{-128}$ QROM soundness target subject to
the stated limits and inspection budget. A comparison to a NIST
security category would also require a concrete resource model,
reference budgets at the same success threshold and a justified
link to the executable and SHAKE256. See the
[NIST security evaluation criteria](https://csrc.nist.gov/projects/post-quantum-cryptography/post-quantum-cryptography-standardization/evaluation-criteria/security-%28evaluation-criteria%29).

## Counting verifier requests

`HayateQueryRun` skips local steps while retaining their original
indices. A simulated step takes one pending query and skips ahead
to the next. A simulation with $n$ steps finishes exactly when at
most $n$ requests occur. It preserves the final state and the entire
ordered book, including duplicates. `HayateQueryLog.agree` gives
the same digest database. `HayateQueryEvents.event` gives equal
probability for every accepted claim event when all accepting runs
are within the limit. Rejected runs need no such bound.

`HayateMeter.counted` implements a counter in the command driver.
It charges zero for local changes and appended bytes, one for a
hash, byte draw, fork or finish, and two for a field draw with
its receipt. `HayateMeterRun.state` accounts for the outstanding
receipt when a field request is pending. `HayateMetered.accepts`
identifies the added decision with the actual call bound.
`HayateMeterBook.same` recovers the instrumented state from the
ordinary proof record. `HayateBudgetEvents.event` proves equality
of the two accepted event probabilities.

`HayateSuffixCapture` records only calls made after setup.
`HayatePublicTrace.split` identifies the discarded prefix and
`HayateProofOnly.restore` shows why this is sound. Restoring the
prefix preserves both role histories and extends the cache. All
inspected equations and authentication checks still hold, or the
full cache contains a collision that the proof already charges.
`HayateProofOnly.exceptions` proves that the sampler flags are
unchanged and every collision in the proof cache persists in the
full cache.

## From bytes to the verifier decision

1. `HayateDomains`, `HayateHashInputs` and `HayateByteDomain` partition
   all byte strings up to a fixed length bound of at least 34 bytes.
   A challenge input starts with byte zero, parses entirely as frames
   and ends with an effective field or byte request. Type declarations,
   seeds, finishes, checkpoints, receipts and tagged commitment inputs
   lie on the digest side. Malformed inputs are included in the model.
   `HayateLaw.exact` proves equality of the byte-world integral and the
   finite uniform table experiment for 4,608-byte replies.
2. `HayateByteCalls.available` and `no_other` identify every recorded
   digest with an actual call. `HayateByteCalls.faithful` proves that
   recording leaves the verifier state unchanged. The log has at most
   2⁴⁰ entries. `HayateAfter.realizes` appends adaptive verification
   to the quantum circuit using one reversible call per step. It
   preserves the mass of every event on the table and the final state.
3. `HayateOperations` tracks a parent and one active child across
   native transcript operations. A fork suspends the parent and the
   finish resumes it with the same label. `HayateHistory.read` uses
   at most five inverse digest lookups on the collision-free log.
   The seed recovers the parent prefix when needed and the finishes
   recover up to four completed child streams. The recovered page
   includes the parent bytes, all earlier events in order and the
   active child prefix, if any.
4. `HayateChronology.Seen.distinct` shows that the decoded prefix
   length separates all effective requests, even when two children
   have the same label. `Segment.tapes` reads exactly the preceding
   role tapes with the current table entry erased. The role index
   determines how much of the preceding history belongs to this role.
5. `HayateTranscriptCheck.uniform` requires one ordered record for
   both roles and a pairwise condition on each role. Two executions
   with the same request number, recovered page and earlier role tapes
   must agree on the current phase projection for **every** partial
   hash table. `HayateDerivation.Family.represents` fixes a representative
   for each realizable prefix. `Family.match_at` and `HayateRoleHistory.checks`
   prove that this one reader suffices for all those executions. The
   representative construction uses classical choice.
6. `HayateTranscriptCheck.accepted` includes the charged interruption
   and collision cases. Otherwise the accepted run must be represented
   with the same state, challenge table, log and proof, and satisfy
   both roles' equations and opening checks. `HayateRefinement.covers`
   transfers this condition to the modeled check. The final bounds
   `verification` and `recovery` use the ordinary decision on the
   verifier state.

## Unbounded stream reads and native commands

`HayateSplice` and `HayateExtra` split the byte world into the first
4,608 bytes at modeled addresses and everything else. `HayateAdvice`
fixes the remaining bytes as shared advice. The argument applies
the finite-table theorem for each fixed choice, then integrates over
those choices. `HayateLong` handles the quantum query. `HayateXofReader`
and `HayateFiniteRead` justify the verifier transformation and
measurability on finite successful paths. `HayateFullSecurity` transfers
both integrity events. The 4,608-byte bound constrains the part of
the oracle used in the probability calculation.

`HayateWordLoop` proves agreement of the native word loop with the
collector, including the 128-bit receipt length. `HayateStreamField`
identifies a successful read with completion at some finite budget.
`HayateAnswers` starts at a typed request address, recovers the previous
transcript, and identifies the returned prime vector, sextic coefficients
or WHIR positions. It covers every choice of fuel at least 576 outside
the shortage event. `HayateTuplePair.retry` charges the first rejected
reciprocal from the actual scalar requests and their receipt, even if
the later execution takes more steps or uses different requests.

`HayateCommands` permits local steps, hash calls, appends, byte and
field challenges, child forks and finishes. `HayateCommandRun` proves
that a successful driver stays within one parent and at most four
child streams. `HayateArchive` records the input and first 4,608 bytes
of every query in a private list. The list reconstructs the challenge
tapes and digest log without changing the driver's state.

`HayateInspection.included` covers a charged interruption or digest
collision immediately. On other paths it requires the exact counts,
a decoded packet, the opening and circuit checks, and an announcement
for each slot. `HayatePublication.agreement` turns two announcements
on the same page and earlier tapes into equality of the projections
for every partial table. This last quantifier is important because
the argument can extend the table after the check.

## Transcript message checks

`HayateDecodedCheck.accept` includes the driver's verdict. On ordinary
paths the verifier checks the typed request schedule, the packet and
the two roles' equations. It also compares each visible part of the
packet with the result of a decoder. `HayatePublicMessages.policy`
proves that successful comparisons at identical inputs give the same
required projection for every partial table. `HayateChecked` works
for arbitrary decoders. `HayateParsed` uses the following ones.

| Phase | Data read by the native reader |
| --- | --- |
| Packed products | `HayateReadProducts` selects the active repetition or gate on the parent. It reads eight length-31 vectors at the first coin draw and a length-46 vector at each subsequent step. |
| Lookup | `HayateMultiplicity` reads the role's multiplicities from the parent and checks their lengths and exact integer sums. `HayateGkrMessages` reads the top and child evaluations and the indexed cubic coefficients on the child. |
| BatchFold | `HayateReadBatch` reads one indexed pair per variable. The opened row values become visible after the initial two draws and all variable draws. |
| Opening | `HayateReadRows` checks the context and commitment vector in the instance. It uses the physical table lengths for the lifted claims and both DEEP answers. `HayateReadWhir` checks each extension root, OOD answer, indexed quadratic and final vector. |

`HayatePayload.found` requires the entire payload of the selected
append frame to match an encoding. A sextic transcript element is
49 bytes, including a one-byte length. A WHE1 leaf uses an eight-byte
length. The field conversion accepts lazy Goldilocks representatives
in both places. `HayateReadPhases.parsed` and `HayateNativeReader.parsed`
characterize successful decoding at each challenge. They do not impose
a canonical serialization on the proof file itself.

### What an ordinary verifier return establishes

`RustMachine.Native.Ullbc.any_return` in `Ullbcsecurity.lean.in`
executes the raw normal block lists using the live local inputs
from `RustMachine.Native.LiveCode`. The input is a successful prepared key
constructor and a successful return of the selected typed method.
Execution starts at Rust block zero. It follows the statements of
each block in order and takes the normal edge of its terminator.
For a compiler assertion the moved Boolean must match the expected
result. There is no fixed bound on block count or call depth.
The execution carries the transcript receiver, hash memory, registers,
local call results and return writes. The caller supplies the remaining
local computations erased by the projection. The proof derives the
return values, request history and local safety facts.

The source check uses the four `Prepared::verify_pq128_*` methods and
the corresponding release examples in HasteBoots at `4336c60`. The
verifier rebuilds the public setup from the supplied NTT key. An
application still has to authenticate that key and select the profile.
The submitted proof can depend on the public setup. The claim concerns
the typed Rust proof objects, so any proof file decoder used by an
application is a separate boundary.

The source checker re-extracts the release control flow for 183
monomorphized methods from Charon and compares it with the Lean tables
under `HayateRustSource`. The kernel checker combines Aeneas output with
the fragments in `interop/aeneas/hayate-source`. The following results
are in the generated Lean file, under `RustMachine`.

| Result | What is checked |
| --- | --- |
| `Native.Call.simulate` | A finite call tree satisfying the local checks follows the projected interpreter. There is no global loop or recursion bound. |
| `Native.Accepted.profile` | Each request respects the reserved labels, the maximum of 548 base-field coefficients per request and separation of hash and challenge addresses. |
| `Native.Accepted.assigned`, `.writes` and `.buffers_at` | Hash receiver assignments, serialized updates and buffer contents agree at the call sites. |
| `Native.Accepted.effects`, `.ordered` and `.context_at` | Each call makes the recorded moves, children finish before their parent, and context lookups use the computed hash. |
| `Native.Accepted.verify`, `.live` and `.reconstructed` | With the local equations, the unit return gives an interpreter execution, a causal driver and a unique replay length. |
| `Native.Source.Accepts.native` and `.values` | A source execution gives an ordinary return. Procedures with locally collected results compute them from their arguments and earlier child replies. |
| `Native.source_coverage` | The installed procedure table covers all 19 cases of `Native.Routine`. Its list of outstanding cases is empty. |
| `Native.Source.Accepts.valid` and `.verify` | Acceptance by `verifierSource` implies the local checks and returns the same ready state and final point in `Runtime.verify`. |
| `Native.Source.Accepts.live` and `.reconstructed` | The accepted computation follows the causal driver and has a unique replay length. |
| `Native.Ordinary.arithmetic_iff` | For a silent call the original primitive contract reduces to equations about its inputs and outputs. |
| `Native.Ordinary.Blocks.consistent` and `.result_eq` | All observations of the return place agree. Reading its value directly gives the same result as the checked replay. |
| `Native.Ordinary.call_unit` | A successful call to a method returning `()` or `Result<(), E>` returns the encoded unit value. This includes all prepared verifier entry points. |
| `Native.Ordinary.accepted_iff` | Adding and removing the private request and return histories preserves acceptance and the final receiver. |
| `Native.Ordinary.Accepted.replay` and `.unique` | An ordinary return determines the replay point. All accepting derivations on the same input give the same setup and usage. |
| `Native.Source.Accepts.beep_disabled` | Every completed BEEP helper call receives zero samples, including calls nested inside a WHIR visitor. |
| `Native.Ordinary.results_iff` and `.result_point` | Replacing the machine's return function leaves acceptance, the final receiver, replay point and measured usage unchanged. |
| `Native.Control.projection` | Dropping the machine's return function preserves and reflects prepared verifier acceptance. |
| `Native.Control.Accepted.driver` and `.records` | The ordinary return determines a live replay with unique length. It also yields the completed calls and the exact verifier input count. |
| `Native.Control.failure_eq` and `Native.Ordinary.failure_eq` | The measured false acceptance event is identical across the three interfaces. |
| `Native.Weights.accepted_inputs` | Every completed sparse-weight computation gets packed parameters, supported transform sizes and the required number of coordinates. |
| `Native.Weights.standard_execution` | Every successful execution also runs with a fixed reachable NTT table and a failing fallback, with the same final store. |
| `Native.Control.returns_projection` | For the same control inputs, a fixed-service return is equivalent to a successful ordinary execution for some service. |
| `Native.Control.Accepted.determined` | The setup, replay point and usage agree across successful service choices. |
| `Native.Control.union_eq` | The measured failure event over all return functions and services equals the event for the fixed implementation. |
| `Native.TagState.path` and `.tree` | Changing entry tags and adapting erased inputs preserves the path and call tree, including the final store. |
| `Native.Control.trees_iff` | For the same normalized operand calculations the two partial implementations agree at every stack depth and fuel bound. |
| `Native.Erased.projection` and `.project` | A normalized return is equivalent to an ordinary acceptance for some service. Projection preserves the replay point and usage. |
| `Native.Erased.union_eq` | For fixed normalized operand calculations, allowing arbitrary entry registers, services and return functions gives the same measured failure event. |
| `Native.Indexed.legal` and `.record_iff` | The chosen round counts exclude the other parallel call sites. Replacing unused callback inputs preserves and reflects recorded acceptance. |
| `Native.Indexed.returns_iff` and `.determined` | An indexed return is equivalent to an ordinary return for some implementing machine and service. Any two successes agree on the setup, replay point and usage. |
| `Native.Indexed.Code.Returns.records` | The group indices read from actual table worker calls form a permutation of the input range without duplicates. |
| `Native.Indexed.union_eq` | The failure event over all implementing machines and services equals the event for one fixed implementation. |
| `Native.Direct.actual_replies` | A completed parallel dispatch produces exactly one unit payload per group. |
| `Native.Direct.table_site_iff` | The only position needing table workers is block 4, instruction 10 of `tablePaths`. |
| `Native.Direct.record_iff` | Agreement on the inputs at each instruction preserves the complete recorded acceptance in both directions. |
| `Native.Direct.recover_all` and `.returns_iff` | Every machine has an implementation with position-specific inputs, and every return in this interface has an ordinary execution. |
| `Native.Direct.project` and `.determined` | Projection preserves the replay point and usage, and the setup, replay point and usage agree on all successes. |
| `Native.Direct.union_eq` | All machines with the same required local operands share the fixed implementation's measured failure event. |
| `Native.Direct.ordinary_linkage` and `.Code.Returns.linkage` | Each external call in the completed frames has a unique declaration, except for the synthetic MIR markers. |
| `Native.Direct.imports` | Only four comparisons and the indexed table iterator remain among calls without an extracted body. |
| `Native.Direct.base_test` and `.extension_test` | The extracted scalar and extension comparisons terminate and compare decoded field elements for every raw representation. |
| `Native.Direct.library_iff` | For those five library operations the local value rule and primitive semantics agree for arbitrary receiver and memory. |
| `Native.Direct.helper_silent` and `.helper_unchanged` | No reachable local helper dispatches to a modeled transcript or hash primitive. Successful machine primitives on these paths preserve both states. |
| `Native.Direct.dispatch_iff` | Each completed external call with its declaration and library obligations is equivalent to a transcript, digest, local body or library step at its site. |
| `Native.Direct.ordinary_calls` and `.Code.Returns.calls` | Every completed frame has a checked worker order, coverage for erased calls, and a unique declaration and a classification for each monitored external operation. |
| `Native.Release.atomic` and `.normal_blocks` | Successful instruction and block executions can be recovered from the passing paths of the projected machine. |
| `Native.Release.same_tree` and `.call_iff` | The block semantics and ordinary semantics agree for finite call trees, including their returned values and final receivers. |
| `Native.Release.accepted_iff` and `.machine_iff` | Acceptance at the release blocks is equivalent both to a direct return and to an ordinary execution for some implementing machine and service. |
| `Native.Release.Accepted.calls` and `.unique` | All completed calls are classified. Acceptances agree on setup, replay point and usage. |
| `Native.Release.failure_eq` | The measured failure event for release blocks equals the union of the ordinary events for the same effective local calculations. |
| `Native.Checked.no_guard` and `.expression_passes` | The extracted scalar calculations are disjoint from all installed control overrides. |
| `Native.Checked.storage` and `.internal` | Storage allocation and a recognized expression both use the unit input. |
| `Native.Checked.value_of_test` and `.passed_iff` | The moved Boolean is the actual result of the recorded comparison. It passes exactly when the unsigned index is in range or the divisor is nonzero. |
| `Native.Checked.calculation` and `.at_access` | The proof splits the execution at the actual assignment or access. The expressions are defined and the indices are in range at those positions. |
| `Native.Checked.same_tree` and `.annotated_iff` | Retaining these facts in all frames, including worker calls, preserves and reflects acceptance at the same depth and fuel. |
| `Native.Checked.Returns.project` and `.calls` | A checked return gives a release return and a replay with the same final receiver and classified calls. |
| `Native.Checked.contained` | The checked failure event is included in the earlier release event. |
| `Native.LocalReplay.Route.reconstruct` and `.Reaches.restore_eq` | An instruction position and the visible replies in a frame determine its reachable locals from its arguments. Empty blocks can only clear the previous result at entry. |
| `Native.LocalReplay.accepted_iff`, `.recorded_iff` and `.metered` | Removing access to the whole frame preserves acceptance, the recorded execution, the final replay point and usage. |
| `Native.CheckedTrace.accepted_iff` | A checked return is equivalent to a recorded path including the compiler assertions. The request history is derived from execution. |
| `Native.LiveCode.Equivalent.recorded` and `.metered` | Altering dead words preserves the entire checked record and the measured usage. |
| `Native.LiveCode.inventory`, `.unique_positions` and `.counts` | A scalar input is required exactly at a position marked live by the word inventory. |
| `Native.LiveCode.failure_eq` and `.recover_failure` | The failure event is unchanged when all implementations represented by the same live code are allowed. |
| `Native.Ullbc.word`, `.same_need` and `Program.source_eq` | The raw statement evaluator selects the same local data and calculates the same independent words as checked execution. |
| `Native.Ullbc.execute_eq` and `.leave_iff` | Traversing the raw statements and taking a normal edge reproduces the projected effects and the moved Boolean check. |
| `Native.Ullbc.blocks_iff`, `.tree_eq` and `.accepted_iff` | Raw normal execution and checked execution agree in both directions, with the same receiver, finite block budget and depth. |
| `Native.Ullbc.complete`, `.metered` and `.realized_failure` | A single program realizes every return of a fixed checked implementation and preserves its query usage and failure event. |
| `Native.Ullbc.concrete`, `.pq128` and `.any_return` | The finite-read bound covers arbitrary typed submissions accepted by that normal execution. |

The source checker compares the declared return type with Rust local
zero and checks the fields and discriminants of `Result`. Of the 183
methods, 62 return `Result<(), E>` and one returns `()` directly.
`Machine.fixedResults` fixes their successful payloads. The two methods
in this group with installed procedures, the packed claim binder and
the table worker, still run their respective checks. The Lean proof
derives the unit payload from success in each case.

Four other methods return transcripts. `Native.Ordinary.call_receiver`
identifies the parent or child port at Rust local zero. The session
carries the updated receiver. The six WHIR round visitors pass the
running state to their callbacks. `Native.Ordinary.call_round` reads
the final state from those replies or from the input for an empty loop.
The checker compares the projected loop bodies and return types of
all six instantiations.

An ordinary frame reads the first direct write to its return place.
Only a frame with no such write calls the local result computation.
`HayateRustReturnCheck` checks every normal edge of the 183 methods.
In five digest methods both the child call and the marker at return
report the result. `Blocks.consistent` proves that these observations
coincide, including across intermediate assignments and drops. The
proof requires neither successful replay nor a comparison between
the observations in the ordinary execution.

A second check follows the paths that must produce a write.
`HayateRustReturnCoverage.remaining` lists the 35 methods left after
accounting for implicit results, visitors and mandatory writes.
`Native.Ordinary.installed` checks the procedure table for each of them.
For example, the plain singleton commitment can skip hashing and
return the supplied root. The BEEP return marker depends on the
public sample count. `Native.local_samples` follows that count from
the selected roles through the opening dispatch, BatchFold and the
WHIR callback tuple. The proof allows any submitted opening tag.

`Native.Control.source` installs a partial result computation at every
method. If no direct write occurred, it uses the method arguments and
earlier local replies. Missing a required write prevents the frame
from returning. `Native.Control.accepted_iff` proves both directions
of the correspondence for arbitrary typed submissions.

The sparse-weight procedure has a general fallback. On prepared
returns the selected roles have width eight, three lane variables and
disabled blinding. `HayateRustWeightSites` checks all incoming calls
and excludes the incompatible plain branch in each rotation verifier.
`Native.Weights.schedule` transfers the checked 1024-point transform
sizes to both the input and returned registries. The V16 batch count
guard supplies the two-gate minimum. The extracted point loop appends
one coordinate per pair. The dimension checks and the consuming
registers tie this length to the selected parameters.

`Native.Weights.transfer` shows that on this path a replacement service
only needs to reproduce successful transforms. The proof constructs
a reachable cache from the empty state, uses the retained table's
origin to identify its root and verifies exact scalar and SIMD output
equality. Missing a required cache entry can prevent an execution
from returning. The replacement preserves every success, including
the receiver, request history and measured usage. This argument uses
the cache's logical publication model and gives no memory reclamation
or physical scheduling guarantee.

The raw control registers can start at zero. `HayateRustTagReads.verified`
checks the generated live registers backwards through each instruction
and every normal edge in all 183 methods. A checked return, switch or
unwrap can read a bank cell or a tag produced in the frame. Copies of
untouched entry tags can exist in the frame, but their values cannot
reach these tests. Direct call comparisons read the newly produced tag.

Erased calculations can inspect raw registers. Simply zeroing them
could change the result of an existing calculation.
`Native.TagState.snapshot` keeps computed tags and the source index
of each untouched entry tag or copy, with zero for its value.
`Native.Machine.erased` adapts an existing calculation by restoring
these values locally. The proof covers every original machine.
To share one exceptional event, the machines must agree on this
adapted calculation. `Native.Erased.record_operands` proves that a
calculation written for snapshots is independent of the initial tags.

The release extraction also checks 546 monitored external calls.
Their 127 projected symbols select 203 monomorphized declarations,
including 62 implementations of `append_message`. The source checker
compares the ULLBC operand and destination types to the selected
declaration, retaining mutability, type identities and constants while
ignoring lifetime names. `HayateRustSource.External` records the
signatures, block numbers and source digests for the 193 declarations
with available bodies. The digests help detect changes during review.
They do not establish correctness of those bodies.

`HayateRustExternalSites` checks the block, operand form, argument
count and return test for each monitored external call. Return markers
and three kinds of synthetic MIR comparisons have no external target.
For the ten declarations without bodies, `Native.Direct.boundaries`
excludes the alternative digest, the disabled BEEP slice-length call
and three inactive Rayon instances. `HayateRustLibraryCalls` identifies
the remaining signatures by their concrete operand types.

The four comparisons concern 512-bit digests, suite strings, Goldilocks
words and degree-six extension elements. The fifth operation is the
indexed Rayon iterator. In this model, the only extra arithmetic
condition inside the five primitive rules is the extension comparison.
Its Boolean result is inequality of the decoded elements. The separate
instruction, operand and scheduling checks still apply. This
classification concerns monitored calls in the projection. It leaves
the other external operation contracts in place.

The checker resolves 4,793 call terminators in the projected blocks.
There are 407 calls to projected bodies, 546 monitored external calls
and 3,840 calls represented by local instructions. The last group
includes 402 `Result::branch` operations, 402 residual conversions,
169 maps and 14 unwrap checks. The extractor compares the Rust
signature to the operands and destination, including local types when
the place is a local. It checks the discriminants of `ControlFlow`,
its continuation payload and the type of the residual. The single
dynamic call follows the checked `FIXED_LE_BYTES` global and has a
shared Goldilocks slice as input and a shared byte slice as output.

For the 3,840 unmonitored calls, 264 monitored helper calls and
789 explicit MIR drops, the checker follows calls inside the release
bodies. It includes function arguments, captured fields, concrete
iterator parameters and every available call mode of each closure. The adapter for
calling a Rust function item checks the receiver, tuple and return
type. The transcript remains a separate receiver. Its stored sampling
pointers are not treated as closure arguments. An indirect call still
has to resolve when encountered.

The resulting graph includes 1,233 helper bodies. It combines
declarations with the same printed path by taking the union of their
successors. This can add paths. `HayateRustSupportGraph.imports`
lists 235 boundary names with 1,540 declarations in total, including
the fixed encoder. The graph stops at those boundaries.
It includes two fixed-domain transcript constructors that reach
Merlin initialization, and a read of the atomic ZeroCheck flag.
`HayateRustSupportCoverage.covered` and `.actual` match the graph
roots with the selected MIR terminators in both directions. Every
finite walk from those roots avoids the reserved transcript and
digest interfaces.

The graph includes 230 destructor bodies and 88 destructor imports.
`HayateRustCleanup.cleanup` and `Native.Release.drop_calls` show
that a direct drop has no callbacks and all paths from that site stay
in Rust drop glue. This relies on the extraction of calls, drops and
callbacks and the behavior of the listed imports. The projection
covers normal completion. It omits unwinding and models a completed
drop as having no effect on the abstract state.

The configured lifted and plain WHIR roles have four and three
rounds respectively. `HayateRustWorkerSites` checks the locations
of parallel calls in the extracted graph. The one-round branch
and two other parallel sites cannot run on an accepting path.
For `tablePaths`, `Native.Indexed.Code.table` supplies a proposed
order and worker operands indexed by group. `HayateRustJobIndex`
uses that order if it permutes the range and otherwise uses the
range in order. It installs the group argument in each job.
`Native.Indexed.recover_all` handles existing machines, including
their fallback for malformed schedules. `Native.Indexed.Implements`
compares the normalized calculations and the resulting ordered
table jobs. The proof allows the order to depend on the frame.

The last step inspects the block and instruction ordinal, including
the position after the final instruction for a branch hook.
`Native.Direct.demand` determines the result type of
`Native.Direct.Code.run` from those indices. It can require a word
for an untracked assignment, a single bundle of call operands, or
the table operands and indexed workers at the parallel site. All
other positions use the unit type. In particular, an assignment
that reads a register, computes a comparison or uses an installed
loop guard requires no word from the caller.

The Rust callback at the table site has a unit success payload.
The proof derives the list of replies from the input group count,
even for the empty range. The local operation has no argument for
a proposed list of callback results. It can still use earlier child
returns in its frame. `Native.Direct.Implements` compares only the
inputs selected by the instruction, after schedule normalization.

The quantity `Native.Direct.Code.Returns.usage` is determined by the
replay. `Native.Direct.Code.Returns.records` connects its verifier
component to the sum of `Native.methodInputs` over the reconstructed
calls, including callbacks. A hash reset or byte read contributes one
input. A scalar or prime vector draw contributes two, including the
receipt. A child fork contributes four for its seed, parent checkpoint
and identity draw. Finishing the child contributes two. An append,
hash update or silent operation contributes zero. Setup calls are
counted separately.

The model uses the extracted transcript methods and a shared ideal
byte oracle for SHAKE. It proves that polls on the selected accepting
paths succeed and that at most four child transcripts open. It checks
six visitor obligations and the indexed worker schedule. The procedure
table also supplies the calculations for the sparse weights, index
samples, matrix point, powers, product-tree seed, parameter manifest,
selected oracle contexts, used sources and both lookup request binders.
The computations have no access to the reconstructed event log.

For a Merkle multiproof or an extension opening, the next callback
depends on earlier hashes. `Native.Probe.Frontier.loop` proves that the
extracted loop either has a fixed result or needs one specific callback.
The Lean model identifies it by the effect of two distinct failure
results on a private evaluation. The actual Rust callback receives
ordinary operands. `Native.Probe.replay` accounts for every call used
by an accepted computation. `Native.tree_available` and
`Native.open_available` show that successful extracted evaluations
with a defined reader admit finite replays. These existence proofs
use classical choice and give no complexity guarantee.

For commitment roots and table groups, `Native.Inside.fixed_read`
recovers the bytes submitted to the hash from the nested writer and
reset. `Native.Source.bound_roots` covers lifted commitments, plain
commitments and the plain singleton that returns the original root.
`Native.Inside.table_block` distinguishes the three block encodings.
`Native.Source.table_worker` ties the selected members, indices and
flattened blocks to their digests and follows the resulting vector
into the Merkle check with the selected root and path.

The two WHIR sumchecks use an ordinary queue of writes and scalar
replies. `Native.quadratic_bytes` and `Native.sparse_bytes` match their
polynomial messages to the serializers. `Native.TrailSpan.draw` recovers
both XOF requests of a challenge. `Native.Source.whir_rounds` and
`Native.Source.evaluation_point` prove the final transcript, returned
point and terminal sum. The latter threads the mutable sum through
the extracted BatchFold loop.

For the lookup product tree, `Native.ExecutionFacts.tuple_draw`
accounts for the retry loop. `Native.Source.products_top` threads the
returned tickets through all repetitions of each request.
`Native.ExecutionFacts.cubics` and `Native.ExecutionFacts.transition`
show that a layer consumes its own transcript and leaves any following
tokens untouched. `Native.Source.levels` follows the points and claims
from the initial pair through all unmasked layers. It also covers an
empty layer list.

For packed ZeroCheck the checker identifies the atomic schedule
flag in the Rust transcript. `Native.ExecutionFacts.reduction` follows
the first matrix and sampled challenges to the reduced claim.
`Native.ExecutionFacts.verify_rounds` matches every packed row and
challenge vector to the extracted loop. `Native.Visits.reduced_claim`
links the return register of the reduction to the next call.
`Native.Source.zero` derives the assembled query, expected values and
public equality. `Native.Source.checks` follows the resulting queries
through the shared loop, including the indexed weights and factor
checks. Both statements include the exact order of the transcript.

### From Charon statements to monitored instructions

`scripts/hayate_rust/ullbc.py` reads the pinned monomorphized release
bodies independently of the renderer for the monitored block table.
The Lean syntax retains the type IDs, projection paths, constants,
local numbers, operand modes, call and drop targets, assertion
conditions and unwind destinations. The 183 methods have 9,930 normal
blocks and 75,368 statements, including 36,607 storage deaths and 11
place mentions. Spans and region arguments are omitted. The panic
payloads are diagnostic data. In this extraction 128 references there
carry type IDs different from the corresponding local declarations.
A normal assertion only reads the moved Boolean.

`HayateRustSource.sourceOK` checks the type ID of each normal reference
to a local, the destinations of calls and assignments, and the shape
and position of each monitoring hook. `HayateRustUllbcAlignment.local_type`
reduces the compact type lookup to list lookup. `HayateRustSource.projected`
proves equality with the monitored statements and terminators at every
method index. This comparison leaves serial numbers and probe keys to
the separate control analysis. `HayateRustUllbcConditions.find_source`
and `.find_control` preserve the first matching block in both directions.

`HayateRustUllbcWords.verified` checks the exact expressions selected
for independent arithmetic and the condition, polarity, cause and
normal successor of every assertion. `HayateRustUllbcOperations.same`
reads the operators and operands from the source. The analysis supplies
the set of selected positions. `HayateRustUllbcConditions.guard_iff`
identifies success with the test on the original moved local.
These checks still rely on Charon, its reader, the primitive type
layout and the association of calls with protocol operations.

### Execution of the raw normal blocks

`Native.Ullbc.Accepted` takes a preparation result and a finite
execution starting at block zero. Every frame looks up its own ULLBC
body. For an assignment the evaluator reads the original place,
right-hand side and monitoring label. Storage deaths and place
mentions leave the observed state unchanged. An unwrapped call first
checks the receiver tag. A monitored call can update the transcript,
issue indexed worker calls and deliver a value to a subsequent write.
A failed assertion, abort or unwind has no accepting continuation.

The functions in `Native.Ullbc.Program` supply scalar values, call
arguments and workers at the remaining positions. A function sees
the method and arguments, block number, instruction offset, position
and earlier visible replies. `Context.atSite` identifies the statement
or terminator phase at that position. A program is fixed before the
world and submission are chosen. `Native.Ullbc.realize` constructs one
such program for each checked local implementation. The recovered
program is a mathematical witness and can use classical choice.

The proof concerns the monitored semantics of the raw ULLBC lists.
It does not implement Rust's heap, lifetimes or the complete source
of external library functions. Relating an actual process to the
model still requires the local code and external contracts below.

### Frame-local Rust state

`Native.Stateful.Computer` specifies a type of private data, its initial
value for each method and call, access to local code and its update
at an instruction or block boundary. The update can see both frame
states. It has no access to the oracle, receiver or private request
log. A child starts from the arguments supplied to that call.
The passing of shared data between frames still has to follow the
modeled calling convention.

The checker assigns ranks to the 2,209 blocks with no monitored
instruction. `HayateRustBlockDepth.decrease` proves that a normal
exit strictly lowers a counter bounded by 19. At block entry the
counter is at most 18. Each instruction advances the position.
This excludes cycles at a fixed position, including paths made of
drops or jumps. With a common prefix of visible replies,
`Native.Stateful.Route.reconstruct` recovers the entire frame,
including the private data.

`Native.Stateful.accepted_iff` proves equivalence to the ULLBC return
for one fixed replay program at all block budgets and nesting depths.
It requires no witness of a successful replay from the caller.
`Native.Stateful.Accepted.calls` preserves the final receiver, return
classification and usage. `Native.Stateful.pq128` and `.any_return`
use the same budgets as the ULLBC theorems. The result applies to
every fixed deterministic computer. Identifying its layouts,
arguments and external effects with a Rust process is a separate
obligation.

### Frame memory and scalar sources

`HayateRustUllbcInventory.covers` locates the typed computation at
each of the 966 live scalar inputs. Kernel evaluation finds 309
assignments, 263 calls to built-in operations and 394 further calls.
The built-ins are vector and slice length, vector emptiness, option
discriminant tests, saturating subtraction and powers of two. The
other calls require a result from their implementation.

`HayateRustUllbcHeap` represents slots, globals, allocations, variants,
references, metadata and indexed elements. `HayateRustUllbcStore.load_store`
proves the effect of a write at its resolved address, including an
alias of that address. `HayateRustUllbcMove.moved` proves that reading
a moved place at that address fails until it is initialized again.
An invalid projection or a missing value can stop execution.

Slice writes replace exactly the selected prefix and keep the backing
array or vector's remaining elements. `HayateRustUllbcSliceSync.synchronized`
handles overlapping addresses. Suppose a reference heap agrees with a
write at its target and has the same successful read at a second address
as the original heap. After the write the second read still agrees.
This also covers nested field and element paths through a slice.

`HayateRustUllbcTypes.verified` checks the operand widths and metadata
forms for the evaluator over all 17,577 assignments. The reader
also checks array lengths and mutability at slice coercions, box
pointer casts and a duplicate declaration used in a constant.
`HayateRustUllbcSchedule.complete` groups storage deaths at the next
instruction or the end of a block and proves equality to evaluating
the original list in order. These are properties of the frame model.
They do not establish Rust alias safety or the behavior of external
calls.

### Heap-backed execution

`Native.Fallible.Computer` permits initialization, a query, an instruction
or an exit to fail. A failure has no successful continuation in
`Fallible.Blocks`. The projection theorem works for every choice of
default response in the total machine used for the security proof.
It only transfers runs whose operations succeeded.

`Native.HeapRun.computer` uses the frame memory for this private state.
The initial image supplies allocations, globals and non-word arguments.
`HayateRustUllbcFrame.live_word` pins each live entry word to the
corresponding 64-bit argument. Return and temporary slots start vacant.
String literals carry immutable UTF-8 data and a byte length.
Calls resolve the target and take the operands in order. The returned
changes can allocate vacant cells or write through references reached
from the original arguments. `HayateRustUllbcEffects.global` and
`.local_unchanged` protect globals and unreachable frame slots.
Checking the authority to mutate a reachable reference still relies
on Rust's ownership and library contracts.

All 4,793 call destinations are direct slots. Across all calls,
386 use the local built-ins and 4,407 use the service interface.
Those counts include dead destinations and monitored calls. The
live subset is counted above. `HayateRustUllbcPhases.unique` shows
that a visit or unwrap followed by a write executes the Rust call
exactly once. `HayateRustUllbcLiveSlots.covers` identifies the same
direct destination in the source and the verifier at every live word
request. `Native.HeapRun.agreement` proves equality of the written
bits or variant tag and the new raw register at such a request.

`Native.HeapRun.replay` derives an evaluation of the original list of
statements followed by its terminator. Its inputs are the initial
heap and the new visible replies grouped by block. This evaluator
computes its own branch destinations. It needs no instruction offsets,
registers or intermediate heaps in the replay data. `HeapRun.entry`
gives this execution and a successful Result variant at slot zero for
each accepting prepared method or wrapper. `HeapRun.records` also
gives the final receiver and usage. `HeapRun.any_return` and
`.pq128` use the same exceptional event bounds as the monitored
verifier.

### Which raw returns are covered

`Native.RawRun.trace` evaluates a method from block zero, using a
list of visible replies grouped by block. Each step records the
heaps computed by the evaluator, the actual successor and the new
replies. `RawRun.erase` proves equality with `HeapRun.execute` after
discarding the records. This equality includes failed evaluations.

`RawRun.validate` checks the observations on those records. It reads
live scalar values from the destination after the write. It uses
the input memory for call arguments and worker requests. It checks
control observations against the raw successor, the visible operations
against the protocol and each prefix of replies against the one used
by the library. Nested calls must pass the same checks.
`RawRun.to_blocks` derives a monitored execution from these conditions.
`RawRun.of_blocks` constructs suitable replies in the reverse direction.
`RawRun.call_eq` extends the equivalence to finite trees of calls.

For every fixed platform, `RawRun.accepted_iff` identifies the two
acceptance predicates at the same prepared input and final receiver.
`RawRun.failure_eq` identifies the incorrect in-budget acceptance
events, preserving the measured usage. `RawRun.any_return` and
`.pq128` give the corresponding ideal byte bounds.

`HeapRun.Returned` alone gives no guarantee about the replies. The
reverse theorem requires validation. Applying it to a Rust execution
requires the argument layout, library calls and drop glue, marshalling
of protocol values, callback ordering and visible replies to follow
the model. The compiler and extraction boundary also remains.

### The public Rust entry points

`Native.PublicRun.invokeEntry` starts from a typed submission and
executes the raw public caller. The four prepared methods can be
entered directly or through the four example wrappers.
`HayateRustUllbcEntry.returned` computes their return condition on
the release bodies. The wrapper passes the three objects read from
memory to its prepared method. A prepared method passes the profile,
verifier key, statement and proof to the declaration for its version.
The direct method uses two blocks, the other three use five on an
accepting path, and each optional wrapper uses two more.

`PublicRun.invoke_iff` characterizes the result at arbitrary block
budgets. It requires sufficient blocks, an in-range statement and
one successful `RawRun.call` on those four verifier arguments.
`PublicRun.gate_window_iff` relates the count test to the extracted
Aeneas function. The only successful result is Rust's `Ok(())`.
`PublicRun.simulated` constructs the actions, arguments, register
updates and control edges of the outer frames from that result.
It needs no validation record for a wrapper or prepared method.

`PublicRun.Accepted` adds initialization by the extracted constructor.
`PublicRun.Accepted.verifier` recovers the inner heap return and
`.calls` recovers the charged requests. `PublicRun.any_return`
and `.pq128` cover all public layouts together for each platform
and selector, with the resource limits below.

`HayateRustLibraryScope.closed` checks every monitored body target,
including worker and conditional calls, in the 175 internal methods.
`PublicRun.library_iff` proves that disabling entry into the eight
public methods leaves each internal call unchanged. In particular,
`PublicRun.accepted_iff` uses the original platform for the verifier.
It requires exactly successful preparation, the range check and a
validated return of the verifier on the four typed arguments.

The inner call is a relational interpretation of the verifier
declaration. It checks the forwarded memory values against the
public encoding and uses the original typed arguments for the
inner execution. The verifier library has its own frame layouts
and still requires validated replies. The public proof does not
establish that a Rust deserializer or a library layout implements
the encoding. The argument starts with typed proof objects.

### Passing the arguments into verifier memory

`Native.LinkedRun.invokeEntry` runs the public caller with a verifier
that starts from the four objects the caller actually dereferenced.
`HayateRustUllbcArguments.bind` creates the argument pointers and
preserves backing allocations from index four onwards. It gives
the verifier key its own base in place of the enclosing prepared
structure. `HayateRustUllbcLink.route_at` identifies this image
with the layout computed by the verifier from its own arguments.
`LinkedRun.initialized` reads the four objects back from slots one
through four, including the length metadata of a statement slice.

`LinkedRun.returned_iff` requires the verifier to put exactly
`Ok(())` in slot zero. It requires validated inner interactions,
as in `RawRun`. `LinkedRun.Accepted.replay` recovers a frame
execution on that same initial heap and with that same return.
`LinkedRun.Accepted.unique` and `.calls` preserve the point and
request accounting. `LinkedRun.any_return` and `.pq128` hold for
each fixed platform, choice of field encoders for the four versions
and submission selector. The field encoders now feed verifier
memory and must be fixed across the experiment.

These statements concern the declared argument fields and the
frame model. They do not prove an address-level alias invariant
for arbitrary encoders or convert an unvalidated reply trace
into an accepting run.

### Which proof is in the verifier frame

`HayateRustSource.ProofMemory` derives writers for all 41 proof
records and enums from the monomorphized declarations. The generated
functions use the declaration number, variant and ordered fields.
`HayateRustUllbcWriter` handles vectors, arrays, optional payloads
and marker fields. The reader also checks the public signatures,
shared references, result variants and two transparent algebra
records whose fields Charon hides.

`Native.ProofMemory.writer` instantiates these functions for each
of the four proof types. A Goldilocks element retains its original
64-bit word. A sextic retains all six such words and a digest retains
all 64 bytes. `ProofMemory.faithful` proves injectivity without
a canonicality requirement. `ProofMemory.initialized` shows that
the reference in slot four points to exactly one typed proof object.

`ProofMemory.failure_eq` shows that choosing an incorrect proof
from the initial verifier memory gives exactly the typed failure
event. `ProofMemory.pq128` and `.any_return` apply to every such
object under the linked execution assumptions above. This is an
in-memory result for arbitrary typed proof contents. It does not
establish a Rust byte parser or a native binary layout.

### Reading the statement and proof together

`Native.StatementMemory` also fixes the layout of the third
argument. A direct NAND statement has three borrowed coefficient
slices and three scalar coefficients. For a batch, row $j$ uses
allocations $4+3j$, $5+3j$ and $6+3j$. The wired version carries
four vectors. A wire reference retains its input or gate-output
tag and the corresponding index.

`StatementMemory.execution` follows the statement and proof
references in the same verifier heap and proves that they determine
a unique pair of typed objects. It recovers the execution on that
heap through the exact unit result. `StatementMemory.failure_eq`
identifies the event for any pair read from the frame with the
typed event. `.pq128` and `.any_return` use the same ideal-byte
bounds. The proof still uses layouts for the profile and key,
private library frames and validated interactions in the verifier.

### Matching the constructor and all verifier arguments

`Native.KeyMemory` fixes every field encoder at the public
boundary. The caller reads a prepared object containing a reference
to the profile, the verifier key and eight parameter digests. The
verifier reads the same profile and key from slots one and two.
`KeyMemory.Arguments` also reads the statement and proof through
slots three and four. Each unused backing allocation starts vacant.

`KeyMemory.execution` recovers the profile supplied to the
constructor and the complete key returned by it. It proves that
the five values read from the two heaps are unique. The proof
covers the four WHIR roles, both schedule variants, both lists
of commitments, the optional embedded commitment and the key
contexts. The extraction checks the types, field order and tags
against the release declarations. Owned strings are modeled by
their UTF-8 bytes.

`KeyMemory.failure_eq` allows the failure event to include a
mismatched profile, key or parameter array. It proves equality
with the typed failure event. `.pq128` and `.any_return` hold
for each fixed global image and library platform. The latter
identifies the profile identifier in the proof header with the one
in the key read from memory. The inner verifier still requires
validated interactions and a layout for each private frame.

### Preserving the release constants

The raw verifier reads ten globals. `HayateRustUllbcStatic.initialized`
executes the six available initializer bodies. It checks both protocol
versions, the suite identifier and the contents and metadata of the
three domain labels. The extractor checks the remaining declarations
and the relevant dependency source for the modulus, extension
dimension and little-endian byte callback. The fourth constant is
the target's maximum `usize`. The entry for the callback carries an
external function token. `HayateRustUllbcStaticUse.load` follows
the copy, conversion of duplicate declaration IDs and branch on
that option in helper 104.

`Native.StaticRun` installs this image in both entry frames and every
private layout. `StaticRun.frame` proves that every trace from the
installed layout keeps the same image at each recorded write, exit
and final heap, even for external calls and drop glue. Its statement
does not require protocol validation. `StaticRun.execution` gives
this invariant and the input identities for an accepted call.
The bounds in `KeyMemory` specialize to this installation.

### From the ordinary Rust evaluator to the security bound

Use `RustMachine.Native.SourceRun.Accepted` for a submission to
one of the four prepared methods, with or without its wrapper.
It requires the extracted constructor to succeed and the evaluator
to return Rust's `Ok(())`. The evaluator reads the raw blocks, moves
operands and runs the stateful handler for external functions.
A Rust `Err` can be passed back to a caller. Exhausting the block
budget or reaching a panic cannot produce acceptance. The block
budgets and nesting depth can be any finite values.

`Accepted.inputs` identifies the five values in the public heaps
without assumptions about the handler. The security proof also needs
`SourceRun.Implements`. It is a uniform simulation contract for a
fixed handler, platform and private calling convention across the
experiment. Its two parts cover prepared verifier entries and nested
calls. Both provide a frame invariant and an invariant between
instructions, subject to the following obligations.

| Local rule | Evidence needed from the implementation |
| --- | --- |
| Assignment | A live destination contains bits or a discriminant. The computed local update preserves the invariant. |
| Unwrap | A completed Rust `unwrap` or `expect` has the successful tag in the projected register. |
| Visit or call | Marshalling the evaluated operands produces the protocol call. The primitive or ordinary child execution, comparisons, callback order and updates agree. |
| Block boundary | The register being read agrees with the heap. The library reproduces the actual external reply from visible results. The invariant is preserved across the exit and any trailer operation. |
| Private entry and return | The private argument image agrees with the entered heap. Reading the result gives the callee's payload and final receiver. |

`HayateRustUllbcEvent.observed` derives the operands from the
executed operation. It covers the inspection just before a call,
including the moves made when that call executes. The suffix in
`CanReturn` is a run of the ordinary evaluator. This allows a
local proof to exclude error cases that force rejection later
in the current frame.

`Implements.recover` constructs the replies and validation record
for the **same final heap and block budget**. It uses induction over
instructions, blocks and nesting depth. No validation record is
an input to the contract. `Accepted.unique` and `Accepted.calls`
identify the usage with the requests of the recovered execution.
`SourceRun.any_return` and `.pq128` give the bounds below for this
acceptance predicate. These are conditional on the local rules.
There is no proof here yet that all library implementations and
private frames of the release satisfy them. The request counts
belong to the recovered protocol execution.

### Recursive calls in the release

Use `RustMachine.Native.StackRun.Accepted` to run the verifier with
a recursive handler. It specializes `SourceRun.Accepted` to a fixed
library, initial state and drop implementation. For an internal
request the handler resolves the Charon declaration, enters the
corresponding body with the evaluated Rust arguments and returns
its reply to the caller. It cannot fall back to the library on
exhaustion or failure. An ordinary Rust `Err` can reach the caller.

The kernel checks 387 direct and 20 monomorphized trait calls against
the projected sites. These include 127 visits, 266 `Result` calls and
14 Boolean checks of the Merkle path routine. Rayon has four additional
closure targets. The extraction resolves their `Fn::call` methods
from the receiver type. `HayateRustUllbcWorkerLink.callback` ties them
to the actual parallel requests.

The entry convention distinguishes public calls from nested calls
to the same body. For example, the wired verifier calls V17 with
pointers into the caller's frame. Relocation preserves loads, writes
and effects at those addresses. A return value or writeback that
contains a reference into the disappearing frame fails to export.
The signature scan selects 126 mutable paths across 102 bodies,
including 22 paths within aggregates. `HayateRustUllbcReturnHeap.exact_writeback`
identifies all their values immediately before assigning the return
destination. It also covers overlapping ancestor and descendant
locations. The model represents owned vectors as values. This theorem
covers the selected borrow writes, with no general allocator model.

`StackRun.inside` derives a child execution from the real block prefix,
terminator and continuation, including the actual receipt and state.
`Inside.start` reduces agreement of the frame images to matching
the raw `usize` arguments. `Inside.apply` derives the private protocol
step given the typed values, receiver relation and checked result.
`Laws.recover` lifts these steps to arbitrary finite nesting depths.
`StackRun.pq128` and `StackRun.any_return` use the same input identities
and request limits as the ordinary evaluator above.

### Vector operations on the stack

`HayateRustUllbcVectorSites.verified` checks 1,114 calls on owned vectors,
including 714 shared dereferences and 200 shared or mutable element
index operations. `StackRun.vector_reply` uses the actual argument values
after moves. A slice borrow carries the length of the current vector.
An element reference designates a present element at the given index.
`push` and `clear` update the owner through the first argument. The
model records contents and 64-bit lengths. It abstracts over capacity
and allocation failure on normal returns. Range indexing is separate.

### How a successful return constrains a call

`StackRun.System` handles 987 calls to the Rust `Result` operations.
The declaration table distinguishes 402 branches, 402 residuals,
162 calls to `map_err`, seven calls to `map` and 14 calls to
`expect`. The payload function supplies the result of a mapper or
a nonidentity conversion. In particular the wiring conversion
changes the error type. The evaluator selects the variant, moves
the arguments, writes the payload and records the reply.

The candidate conditions in `HayateRustSource.UllbcNeeds` are
untrusted. `HayateRustUllbcGuardCheck.verified` checks the decoded
conditions against all the source blocks and all the monitored call
continuations. `HayateRustUllbcGuardRun.continuation` proves them by
induction on the remaining block budget. This includes switches on
the discriminant of `ControlFlow`, transfers to a common error exit,
the return slot during cleanup, and errors built directly in Rust.
`SafeDrop` requires the effects of the destructor to preserve slot
zero. The check treats moving the dropped place separately and
proves it disjoint. `discard_safe` covers a model in which drop
glue makes no further writes.

`StackRun.raw_poll` proves the required value in the Rust heap for
401 Result calls, 50 Boolean calls and seven local comparisons.
`raw_unwrap` identifies the successful payload. `Inside.verified`
derives the private poll and the child return condition.
At the 14 private calls to `check_multi`, `Inside.merkle` derives
the true Boolean reply from the returning continuation and slot zero.
It also proves that the child leaves caller memory and receiver state
unchanged. The path rules below connect that reply to the body of
the Rust method.

### How the block reply is recovered

The recursive proof no longer asks the caller to supply a replay
of every block. `StackRun.LocalRules.ordinary` derives it. For a block
without a monitored call, the evaluator runs the same local helpers
on the same request and heap. These helpers cannot inspect the
protocol state or the world. For a monitored call, `StackRun.tracking`
records whether the instruction is pending or its actual reply can
already be recovered. `StackRun.completed` proves that only the latter
is possible on exit.

For a private call `StackRun.Exports` specifies the conversion from
a typed result to the Rust value and writes at the mutable arguments.
Lean derives the conversions for 25 methods. `StackRun.observeReply`
reconstructs their replies without a platform conversion.

| Rust result | Methods | Proof |
| --- | ---: | --- |
| Successful unit | 3 | `HayateRustUllbcUnitFrames.exported` |
| Boolean from `check_multi` | 1 | `HayateRustUllbcPathResult.replay` |
| SHAKE digest | 20 | `StackRun.replay_digest` |
| Digest vector from `table_hashes` | 1 | `StackRun.replay_leaves` |

For the twenty digest methods, `HayateRustUllbcDigestReturns.returned`
traces the value in slot zero through the cleanup blocks to the
SHAKE output. `Inside.digest` identifies the corresponding world
query. This identifies the bytes used by the hasher up to an
existential witness. Identifying those bytes with a particular
protocol encoding requires additional reasoning about each caller.

For other monitored calls `HayateRustUllbcReport.Reports` only requires
agreement on the invocation and heap reached by the instruction.

The remaining hypothesis is `StackRun.Laws`. It covers typed
arguments and results, the projection of the receiver, local updates
and agreement of projected tags with heap values. It also covers the remaining
private conversions and external calls. These contracts still require
implementation proofs before the bound can be applied to every
release run.

### What a successful parallel call establishes

The extractor checks the iterator adapters and the instantiated
item type of each `Fn::call`. Three lifted sites enumerate a shared
vector and the table-path site consumes a range of group indices.
`HayateRustUllbcClosure.restored` identifies the closure's actual
moved-out slot. During a callback the borrowed closure occupies
that slot and the caller's iterator has been consumed.

The scheduler can propose any encounter order. The evaluator checks
that it is a permutation of the indices and uses producer order
otherwise. It runs the resolved Rust body on each item in a fresh
frame. An error short-circuits the batch. An empty batch succeeds.
`HayateRustUllbcParallel.accepted_iff` characterizes success in both
directions, with the exact initial and final handler states.
`HayateRustUllbcWorkerEvent.executed` derives the successful frames
from the monitored instruction and the caller's continuation.

`HayateRustUllbcTableJobs.trace` and `every_index` need only the
input slice representation and a successful table-path execution.
They give a successful Rust callback frame for every group, including
the correct index and the borrowed closure. The proof follows the
slice length through the Rust library operations and the move into
the parallel call. `StackRun.exact_range` carries this fact into the
protocol proof. `StackRun.Tables.Batch.length` derives the group count
from the table fields and the slice metadata in the caller's heap.

`StackRun.realized` constructs the protocol batch. For the table
site `ReadJobs.run` recovers a call for each index. Each call has
no projected writes, returns unit and preserves the projected
receiver and memory. `Independent.enumerate` can therefore reuse
the calls in the order selected by the protocol. Both orders are
permutations, and there is no assumption that they coincide.

The three lifted sites have empty callback lists in the protocol
projection. The recursive Rust evaluator still executes those
bodies. The result of a successful batch is the fixed Rust
`Ok(())` and no callback can write through a mutable argument.
The environment cannot return a result in place of the batch.

The projected register bank supplies the range and four captured
arguments. `HayateRustUllbcTableReady.prepared` proves that slots
five and nine contain these data at operation ten in block four.
`StackRun.callback_values` and `parallel_values` derive the operands
and the empty write lists. `parallel_marshal` constructs the packet.
The platform may propose an order. The evaluator ignores worker
payloads and uses producer order if the order is missing or invalid.
`ticket_arguments` identifies the four captures, index, unit output
and the exact raw image used for each invocation.

The raw execution theorem `HayateRustUllbcTableFrames.callbacks`
identifies a single environment for every group. At each call the
closure in slot nine reborrows the table reference and the slice
with its original length. It also holds references to parameter
slots three and four. The four parameters and the caller's outer
heap are unchanged through the moves.

`StackRun.WorkerInput` is the calling convention for this closure.
`worker_data` proves `ReadJobs` from the original typed inputs,
the Rust closure and the ticket. The Rust result must be `Ok(())`
and the projected return is unit.

`HayateRustUllbcTableGroups.groups` follows each callback into the
actual Rust `verify_table_group` body. Every group receives the same
four arguments after two address relocations, followed by its own
index. `HayateRustUllbcGroupSlice.less` proves that the first Rust
bounds check compares that index with the original slice length,
both reduced modulo 2⁶⁴. If the original length were at least 2⁶⁴,
the range would include its own reduced length. The check at that
index would fail. `HayateRustUllbcGroupBound.accepted_length`
therefore derives the 64-bit bound from a successful batch.

`StackRun.dispatch_rules` proves the local rules for
`verify_table_paths` and its `Fn::call` callback. Neither routine
uses external argument packets. `StackRun.group_decoded` derives
the typed arguments in `GroupInput`, the unit result and the receiver
at the group call.

This models a linearization. It does not prove that Rayon or an
arbitrary native thread interleaving refines the model.

### Execution of a table group

`HayateRustUllbcTableVerified.batch` recovers both child frames for
each group in a successful batch. The worker checks the group and
path indices separately. Its successful path includes the call to
`table_hashes`, the unwrap of the returned vector and the call to
`check_multi` with that vector. The Merkle vote must be true.

`StackRun.GroupRun.recover` fixes one execution witness from the
worker's actual entry, execution and return. `Tables.Stored` tracks
the table header, both digest references, the four borrowed table
slices and the query slice across the two relocations. The two slice
lookups select the group and proof at the same index. Their length
bounds follow from the separate Rust checks.

`GroupRun.positions_iff` identifies the two live word reads. Both
64-bit comparisons use the fifth argument and the corresponding
length. `SelectedGroup.edges` checks these comparisons, the two
result tags, the Merkle vote and the return tag against the raw
execution. The receiver stays unchanged across every block.

`SelectedGroup.calls` derives the child inputs from the projected
registers, the selected table entries and the recorded operands in
memory. The digest vector in the second call is the exact output of
the first. The proof reads each child result from its own return
slot. The worker has no platform-supplied argument packet.

`StackRun.worker_rules` and `StackRun.Laws.for_call` discharge the
execution rules for `verify_table_group`. The proof requires a
well-represented table from the caller. The common execution
theorem handles the leaf and Merkle calls as separate child frames.

### Table checks and the returned digest vector

`StackRun.table_reply` runs the extracted `check_table_counts` and
`join_table_blocks` on data read after the argument moves.
`Tables.counted` and `Tables.assembled` give the typed count and
block relations on success. The translation distinguishes the
seven table errors by their static messages. `Tables.no_changes`
proves that these two helpers have no mutable writeback.

`HayateRustUllbcLeafQueries.from_run` starts with an arbitrary
successful `table_hashes` frame. It recovers the pointer to the
queries from the borrow in block zero. The vector starts empty.
Each push uses the reference to the accumulator in slot 19 and
appends the digest of a returning `hash_table_block` call.
`HayateRustUllbcLeafCount.checked` checks the invariant on all
control-flow edges. The counter in slot 23 trails the vector
length by one just after the push. The next increment cannot wrap.

`StackRun.Inside.leaves` gives a successful vector with length
equal to the query metadata modulo 2⁶⁴. `Inside.sized_leaves`
gives equality without reduction for representable input lengths.
Both prove that every element is a SHAKE output and that the
caller receives no mutable changes or receiver updates.

The worker's later Merkle vote also constrains its earlier leaf
calculation. `HayateRustUllbcMerkleQueries.accepted` reads the
validation loop of `check_multi`. A true vote implies a nonempty,
strictly increasing query slice, depth at most 32, in-range indices
and equal query and leaf counts. `Tables.Stored.checked_queries`
transfers the order and nonemptiness facts to the same borrowed
slice in `table_hashes`. Distinct keys ensure that the replay
lookup cannot select another position.

`HayateRustUllbcLeafExecution.trace` follows an arbitrary successful
execution on a represented slice. It derives the successful count
check, the join at every query position and the actual private
hash receipts. The vector in the return slot contains exactly
those digests in order. `Tables.LeafStored.joined` identifies the
borrowed columns, heights, membership list and block width at the
helper call. Clearing the scratch vector makes the contents of
the previous row irrelevant.

`LeafRun.Aligned` splits the execution into completed and pending
rows. The visit consumes a digest in block 40 and the counter
catches up in block 42. `LeafRun.Aligned.required` checks both
64-bit comparisons and the control tags. `LeafRun.Selected.decoded`
recovers the mode, context, query index, member count and row
slice passed to `hash_table_block` from the Rust operands and the
projected registers. `Tables.leaves_code` replays the extracted
loop using those results. The return marker follows all the
digests and contributes no leaf.

`StackRun.leaf_rules` discharges `table_hashes` in
`StackRun.Laws.for_call`. Together with the two dispatchers and
the group worker, it establishes the table execution up to the
calls that hash the rows and verify the Merkle proof.

### Digest calls from the table and root helpers

`HayateRustUllbcForwardSites.verified` locates the eight private calls in
`hash_table_block`, `hash_lift_column_leaf`, `hash_base_block`,
`hash_ext_block` and the two root binding `Fn::call` adapters.
`ForwardRun.agrees` checks the mode and width tests against the
projected registers. The width comparison uses the Rust 64-bit
operation. The other five routines have no conditional branch.

`HayateRustUllbcForwardArguments.at_call` recovers the Rust statements
and argument moves at each call. The two slice reborrows preserve
the context and row. The column and round tuples borrow four-byte
arrays with labels `WHG1`, `LWH1`, `WHB1` and `WHE1`. The block
index is a 64-bit word. The round is truncated to 32 bits. The
two adapters move the inner tuple from their singleton argument
and retain its borrowed byte slice and digest references.

`ForwardRun.every_call` proves that the typed child packet represents
these values for any fallback packet. `Tables.FixedInput` records
the corresponding relations for the five fixed serializer instances.
`ForwardRun.calls` identifies the digest received from the actual
child frame, and `ForwardRun.edges` keeps that digest in slot zero
through cleanup. The six routines use no external argument packets.

`StackRun.forward_rules` discharges these six methods in
`StackRun.Laws.for_call`.

### Bytes absorbed by the fixed serializers

Seven monomorphizations of `hash_value_fixed` share the same control
flow. They include the five callees above, a flat column and the lift
parameters. `Tables.fixed_transfer` reads each tuple and its borrowed
fields from the actual Rust heap. It gives a single encoding for every
relocation that preserves the occupied caller cells.

`Tables.buffers` uses the Aeneas bincode writers. A successful stack
write contributes the prefix ending at the returned length, bounded
by the 2,048-byte buffer. On an error the vector writer supplies the
whole message. `HayateRustUllbcFixedExecution.returned` proves which
message reached the SHAKE owner on a returning execution.
`StackRun.fixed_output` equates that message with the typed packet
and identifies the digest in Rust return slot zero.

`FixedRun.write_tag` and `FixedRun.unwrap` recover the stack branch,
the copy of its discriminant and the successful vector unwrap.
`FixedRun.visit` derives creation, absorption, reset and the return
marker from the observed calls. The update uses the actual Aeneas
slice. Reset supplies the first return write. In the lift parameter
instance the marker also reads the completed result from register
zero. The ordinary caller reads the first write.

`StackRun.fixed_rules` removes these seven methods from
`StackRun.Laws.methods`.

### Merkle node hashing

`HayateRustUllbcNodeExecution.returned` identifies the message in
every returning `hash_internal_node` frame. The frame receives a
level, a 32-bit index and two borrowed digests. Rust forms the six
header bytes from the domain byte 1, the level and the four
little-endian bytes of the index. It absorbs the header and the two
64-byte digests in order. The two references may alias.

`NodeRun.recorded` executes the same four index accesses in the
Aeneas reader. `StackRun.node_output` relates its digest to the Rust
return slot. Both computations read the same indexed hash world.
The comparison uses no assumption about distinct hashes.

`NodeRun.put_guard` verifies the literal and comparison at each of
the four array bounds checks. It also checks the origin of each
register so an initial value cannot replace the computed one.
`NodeRun.visit` matches the five SHAKE calls to the actual requests
and replies. The owner in slot 5 holds the accumulated bytes and
reset records the digest before the return marker.

`StackRun.node_rules` gives the local execution proof. The path
rules below establish the arguments for each call from `check_multi`.

### Accepted Merkle paths and table authentication

`StackRun.path_rules` covers the remaining node calls in
`check_multi`. The proof first obtains an ordered plan and a walk
through the executed blocks. The plan checks the sorted indices,
the consumption of siblings and the final root. The walk identifies
the heap values and the private call receipts that implement that plan.
`PathCheck.advance_put` preserves the live registers, including the
origin of the depth argument and the nonempty query test.
`PathCheck.decoded` supplies the level, node index and both digests
from the unique next query. It matches them to the Rust operands and
the two borrowed digests. The emitted return adds one final marker.

`PathCheck.verified` recovers the borrowed tree and proves that
Aeneas `branches.check_multi` returns true for it. The proof reads
each parent receipt and executes the node reader with the same
SHAKE world. `PathCheck.checked` carries the result to
`WhirMultiProof.check`. Its cache is the total oracle function,
so the theorem does not assume a separately prepared cache of answers.

`PathCheck.ReleaseWidth` states that Aeneas uses a 64-bit `usize`
as in the pinned release. The validation bound permits depth 32.
The proof uses the target width when shifting by that depth.

`StackRun.PrivateLaws` separates the recursive obligations from
public entry. `TableRun.rules` instantiates those obligations on the
19 methods with local rules, including all the table dependencies. `TableRun.typed` admits only the
explicitly decoded argument and return types. The fallback platform
in `TableRun.base` supplies no answers. An attempt to use a missing
method would therefore require a proof of an impossible entry.

`TableRun.table` starts with a typed caller heap, an actual returning
table run and its successful unit result. It constructs a call tree
for the extracted source with the same block budget and child depth.
`TableRun.path` does the same for a true path result.
The caller image is encoded by a reversible pair of functions.
`StackRun.encoding` provides one concrete instance.

These statements cover 19 of the 183 methods in the verifier.
The general theorem still requires the other method bodies, the
public entry rules and the remaining value conversions.

### Receiver state during digest computation

Across the entire verifier, `HayateRustUllbcHashSites.verified` checks
62 calls on SHAKE256 and three on BLAKE3. The three BLAKE3 calls occur
in the alternate profile branch. The extractor checks the instantiated
receiver types, input slice and 64-byte result.

`StackRun.hash_reply` fixes the stack implementation. The private
hasher state models the bytes absorbed since creation or reset.
`HayateRustUllbcHashCall.absorbed` identifies the loaded byte slice
and the append through the mutable reference. `.output` identifies
the digest written to the destination and the cleared owner.
`StackRun.shake_reset` uses the same indexed oracle as the Aeneas
SHAKE wrapper. BLAKE3 uses a separate function. The proof assumes
these byte functions. It does not verify the primitive implementations
or establish that every caller assembles the intended protocol input.

`HayateRustUllbcDigestSites.verified` checks the 47 digest routines,
including all four workers. It checks that private calls and worker
dispatch stay within the family. The other monitored imports in
this family are the three hash operations, with 54 call sites.
`HayateRustUllbcDigestReceiver.receiver` proves that each returning
frame preserves the receiver, including early exits. The proof
uses the call graph, fuel and nesting depth and does not require a
successful result tag.

The receiver interpretation is a partial function from a runtime
state to a transcript session. For the table batch, `StackRun.Carried`
tracks that session to the invocation in block four. `dispatch_state`
also covers the return hook and the callback blocks. Neither
`ReadJobs` nor the dispatchers require a separate preservation law.

### Local expressions and compiler assertions

`Native.Checked.Code.run` further reduces the inputs at each position.
The source checker finds 1,043 constant assignments and 719 binary
operations on local words. `HayateRustWordSites.verified` checks the
statement number, destination and register views. The evaluator in
`HayateRustWordEval` uses 64-bit bit vectors for unsigned arithmetic,
including wrapping add, subtract, multiply and shift. The comparison
instructions produce a Boolean encoded as zero or one.

`HayateRustWordFlow.verified` checks a second backwards analysis
including the operands of these expressions and the moved Booleans.
It covers the 21,173 `StorageLive` statements. No value allocated by
one of these statements can reach a modeled read before a write.
`HayateRustWordOrigins.AtStatement.inputs` follows every normal
predecessor, including loop edges. An expression operand that still
comes from method entry must come from a `usize` argument. Twenty
such slots are live at entry across 17 methods. The evaluator
restores those words from the call using the tracked copy origins.

The 105 compiler assertions comprise 96 bounds checks, five checks
before division and four before remainder. The extractor takes the
operands of the assignment to the Boolean moved into the assertion.
The panic payload can name a different copy. It checks the width,
comparison and expected result. `HayateRustAssertSites.covered` and
`.actual` link the tests and the projected blocks in both directions.

The extraction also follows the length of each indexed slice back
to its pointer metadata. For two table-worker loads it checks the
temporary raw pointer and the reload of the same shared field.
Array lengths come from the monomorphized types. There are 100
index projections including repeated uses, a place mention and two
constant indices into a pair. `HayateRustGuardedSites.verified`
checks every incoming edge, the absence of intervening writes to the
index and length, and the position of every division and remainder
at the start of its block. The two constant indices are checked
directly against the array size.

`Native.Checked.Accepted` requires the normal Boolean result at
each assertion. `Native.Checked.Annotated` carries the derived
facts at every use in every frame. The equivalence of the two
uses the actual local writes, receiver states and child replies.
`Native.Release.Accepted` retains only the normal assertion edge.
The projection from checked returns to these release returns is
one way. The argument concerns the operand values in the model.
For instance, the input supplying an erased metadata read must
represent the actual slice length for the conclusion to apply to
the Rust access.

### Which local inputs are still needed

The remaining calculations may use the method, the arguments, the
current block and instruction, the count of earlier instructions and
the ordinary replies already received in that frame.
`Native.LocalReplay.Code.run` has no access to the receiver, the
oracle, private logs, local memory or the register file. The proof
reconstructs a reachable frame by classical choice. It allows
unreachable queries to use a fallback and proves that this cannot
create an additional execution. The construction is an existence
proof and supplies no bound on the cost of replay.

The number of replies from a callback batch is fixed by its input
list and the presence of a worker. A hash reset clears the buffer
even though the digest can vary with the oracle. These two facts let
the proof reconstruct the next frame from a shared reply prefix.
It also accounts for jumps between empty blocks that add neither
instructions nor replies.

`HayateRustWordInventory.verified` counts 14,111 scalar input
positions before removing dead writes and 966 after removal.
Both counts refer to static positions in the 9,930 projected blocks of the 183 methods.
`HayateRustBlockNumbers.lookup` proves that execution can select
each listed block by its unique number.
They include writes after unmonitored calls and the second instruction
of a visit followed by a write. The counts exclude argument frames
and worker tables. They give no bound on dynamic execution counts.
The backwards analysis retains compiler assertions, reads in computed
expressions, control tests and live words of all normal successors.

`Native.LiveCode.represents` constructs a reduced implementation for
every checked implementation. It can ignore 13,145 dead scalar writes.
The proof preserves memory, operands at every observed call, callback
order, return writes, control transfers and the resulting request
history. It permits raw registers to differ while their values are dead.
The reduced code is fixed across all oracle worlds and submissions.

### Resource limits and remaining assumptions

`Native.LiveCode.any_return` gives one exceptional event covering all
finite accepting executions represented by the same live code for a
fixed submission selector. The same event covers both the checked
and annotated returns, including all choices of dead scalar words.
Outside that event the statement is in range, the key has the required
dimensions and the proof header is bound. The typed correctness
conclusion holds unless the setup and verifier together use more
than $2^{40}$ requests or a verifier input is longer than $m$.
For $m \ge 1830$ and at most $2^{64}$ adversary queries, the event
has probability at most $2^{-131}$ in the ideal byte experiment.
`Native.LiveCode.concrete` gives the bound as a function of both query
budgets. `Native.LiveCode.pq128` bounds the event of an incorrect,
in-budget acceptance by $2^{-128}$ using a finite-read cover.

The checked interface requires a successful extracted constructor and
a finite call tree using the installed procedures. For an unwritten
result, the selected local computation must produce a value.
The live-code projection relies on frame-local code for live scalar
inputs, free operands and table calculations. The heap-backed model
computes the live scalar inputs and passes the corresponding source
values to the marshaller and worker interface. A proof that a value
is dead concerns the reads in this projection. An erased calculation
in Rust can still use it internally. The projection uses
`Native.Ordinary.Arithmetic` for the contracts of silent external calls
and models a linearization of Rayon callbacks.
Applying the result to an arbitrary return of a compiled verifier requires
faithfulness of these choices, the projection and the compiler.
The theorem gives no concrete SHAKE reduction, decryption error
estimate or running time guarantee.

### Reproducing the source checks

Run the following from FormalProof4FHE with the sibling HasteBoots
checkout. Use the pinned Charon and Aeneas binaries under
`build/aeneas-release` and a backend checkout containing the revision
in `scripts/extract-hasteboots-sampler` under `build/aeneas-probe`.
The checks also use the locked Cargo sources, the Rust nightly for
expansion, the project's Lean container and Lake dependencies.

```bash
python3 scripts/test-hayate-entry.py
python3 scripts/test-hayate-foreign.py
python3 scripts/test-hayate-dispatch.py
python3 scripts/test-hayate-support.py
python3 scripts/test-hayate-assertions.py
python3 scripts/test-hayate-words.py
python3 scripts/test-hayate-indexing.py
python3 scripts/test-hayate-ullbc.py
python3 scripts/check-hayate-source.py
python3 scripts/check-hayate-kernels.py
```

The first eight commands test public layouts, signatures, dispatch,
result tags, helper discovery, compiler checks, word operations,
indexing and the ULLBC reader on small inputs.
The two source checks compare generated data with the checked-in
sources, build the required Lean targets and report the checked
theorems and their axiom dependencies. The kernel script prepares
a separate runtime and prints the path to its proof and logs.
Use `--write` on the source checker only to regenerate the projection
after an intentional Rust change.

### Checking a Rust verifier journal in Lean

The instrumented SHAKE256 PQ128 benchmark can export the call
journal alongside the public statements. The export comes from
the invocation that verified the proof. It records the label and
shape of every transcript reader, including receipts and
checkpoints. It also records observed setup and PCS hash counts.

`HayateExecutionJournal.exact` proves that a successful journal
read has a canonical encoding and a valid embedded public
statement. `HayateExecutionJournal.schedule` identifies the full
ordered draw sequence and permits retries only at scheduled
reciprocal draws. The checker requires a receipt immediately
after each field request. `HayateExecutionJournal.budget` proves
that both the observed total and the total with modeled setup
are at most $2^{40}$. It treats the reported hash counts as
observations from the Rust audit.

The journal checks the request shapes and accounting for one
invocation. The table lists what a journal alone can establish
about the premises of `HayateConformance.Conforms`. The source
checks above treat the control and setup obligations separately.

| Premise | Evidence from the executable check | Beyond the journal |
| --- | --- | --- |
| Finite reads | All observed readers occur in the journal. | Each successful native reader consumes the finite prefix modeled by the corresponding Lean command. |
| Ordered requests | Lean checks draw kinds, labels, lengths and retry positions in order. | Actual framed addresses, responses and child histories agree with the model in the same oracle world. |
| Decoded packet | Lean checks the canonical public statements and the two ordered commitment lists. | Native proof bytes decode to the corresponding typed opening, lookup and packed-proof objects. |
| Valid equations and public data | Rust checks the native equations and Lean checks public gate references and the wired program. | Rust's accepting branches imply the Lean equation and public-data predicates for every accepted proof. |
| Trusted setup | Rust recomputes and counts setup in the audit. | The stored key and profile bytes used by both verifiers agree with the key and profile supplied by the application. |

The direct V16 borrow offsets also have a source check. With an
Aeneas backend built for the project's Lean toolchain, run

```bash
python3 scripts/check-hayate-offsets.py --backend-lib "$aeneas_lib"
```

The script extracts the actual Rust audit function and checks
that its sextic offsets agree with the Lean plan at all three
blowups. It also checks the quartic offsets. Its axiom check runs
on the extracted arithmetic and the comparison theorem.

### Public statements and the trusted setup

`HayateStatementSecurity` uses the key supplied to the verifier.
`HayateParentBytes` reads the first occurrence of the two public
frames using fixed counts and canonical bincode lengths. The first
one contains the setup, the 17 matrix identifiers, gate inputs,
claimed ciphertexts, commitments and handoffs. The second repeats
the switching setup, six identifiers, the handoffs and the outputs.
Key and digest bytes must match exactly. Each mask has 728 raw
64-bit words. The two halves of an accumulator have 1,024 words
each. Ciphertext and accumulator comparisons use Goldilocks residues.

`HayateFrameCheck.accept` compares the fused layout with both operands.
In the prefix layout it compares their sum and the stride-one NAND
table. Different pairs can have the same sum. Replacing the pair by
its sum and zero preserves the public front end, the entire trace
relation and the value returned by `HayateExtractor.recover`, including
failure. See `HayatePublicClaim.recovered` and
`HayateStatementMatch.exact_match`.

`HayateProfileSecurity` also fixes the application label, field basis
and eight parameter preimages. These are the profile, the four matrix
parameters, inner WHIR, LiftWHIR and plain WHIR. `HayateProfileRun`
relates their receipts to actual calls. The WHIR context is first
read from the child when its instance is visible. Earlier address
comparisons use the layout without that context. Binding of the
opening still uses the context.

On an accepted regular execution, `HayateCommandOrigin` and
`HayateBookOrigin` recover the caller's original identifier, even
with a suspended parent. `HayateStatementPages` uses monotonicity
of parent frames to show that every effective request sees the
same profile header and rotation payload. Every switching request
also sees its own payload. `HayateProfileGuard.Confirmed` ties these
statements, the numerical equations and the authentication checks to
the same packet and recorded addresses. For a constant setup,
`HayateFixedProfile.observed` identifies both key slices and all
17 and 6 context positions with the supplied setup and hash log.

`HayatePublicStart` computes the setup in the same byte world as
the proof. `HayateFirstHash.equal` establishes that using the
first reply to initialize the transcript preserves the full recorded
run when the caller supplied the correct identifier. The initial
cursor is never read. `HayatePublicTrace.exact` recovers the full
sequence of setup requests and replies with repetitions. Its
`split` and `accepts` theorems identify the remaining book and
verdict with those of the proof driver given the computed setup.

For blowup $b$, the setup issues eight parameter requests, hashes
the nodes of two complete trees with $b · 2^{18}$ and $b · 2^{11}$
leaves, and hashes the 16 and 13 slot descriptors for those trees.
`HayatePreprocess.counts` checks these totals. The address bound
must be at least 1,830 bytes for setup and large enough for the
proof requests. The step-bound result charges
`HayatePreprocess.cost prof + steps`. The budget check adds the
actual number of proof calls to setup and its reserve. The table
gives the cost of the model's setup program.

| Blowup | Setup requests |
| ---: | ---: |
| 2 | 1,056,803 |
| 4 | 2,113,571 |
| 8 | 4,227,107 |

For a key supplied as stored NTT tables `t`, use
`HayateStoredKey.decode (HayateStoredKey.read t)` as the public key.
`HayateStoredKey.unique` proves uniqueness. Two raw keys decode to the
same coefficient key exactly when their entries agree modulo the
Goldilocks prime. `HayateStoredRows` verifies the table order, the
two ciphertext halves, all three rotation blocks and the last 40
zero rounds. `HayateKeyEvaluation.same` proves that Boolean coefficient
conversion, zero padding and a radix-two transform in bit-reversed
order give the same canonical word as polynomial evaluation.

`HayateStoredSetup.result` identifies the resulting slot digests.
`HayateLayerTrace.perm` and `HayateKeyLevels.recorded` allow each
tree level and each list of slots to finish in any order. The
permutation includes replies and keeps repeated calls. It concerns
setup only. `HayateSetupReplay.equivalent` allows repeated parameter
calls and later reads of deferred parameters from the same oracle.
All eight inputs must be covered. For $r$ parameter calls during
setup, `HayateSetupReplay.budget` charges $\max(8,r)$ plus the
tree and slot calls and the proof work. `HayateStoredPins.confirmed`
derives the two public-row checks from this log, the stored key,
matching opening metadata, sampled checks and collision freedom.

The Rust audit rebuilds both public trees from the NTT key. It
checks every recorded leaf, parent and slot against the reference
codewords and compares the resulting digests to the openings. In
the tested PQ128 runs, setup used 11 parameter calls. The audit
charged 1,056,806, 2,113,574 or 4,227,110 total setup calls at
blowups 2, 4 or 8. The longest setup input was 1,830 bytes at
blowups 2 and 4 and 1,826 bytes at blowup 8.
`HayateBudgetSetup.checked` identifies the charged test with the
conjunction of bounds on the observed and modeled totals under
the replay hypothesis. These counts alone cannot establish that
hypothesis for arbitrary executions.

`HayateKeyMatch.both` uses the setup record and the two sampled
authentication checks to derive the public-column checks in the
absence of a collision. `HayateOnlineComparison.equivalent` proves
both implications on accepting paths. `HayatePublicInspection.observed`
identifies the source key, the two ordered slices of commitments,
each of the 17 and 6 contexts and the same public gate frames.
The setup calls in this conclusion occur before any proof command.

For applications supplying the two lists of key commitments,
`HayateSetupResult.observed` checks the eight-call parameter setup.
Use `HayateSetupDriver.init init` with an empty reply list and
`8 + steps` in the profile theorem. For a fixed byte string use
`HayateFixedProfile.fixed id s`. A constant identifier can rarely
match a fresh oracle. The general `wire : S → Input` of
`HayateProfileSecurity` reads the final driver state. Its type
alone does not establish external trust.

### Wired programs

`HayateWireSelectors.Program` checks that the gate count is positive,
each input selector is in bounds, and a gate can use only earlier
gate outputs. It checks every public output against its specified
wire. The output list may be empty or repeat an index.
`HayateWireBytes.checked` characterizes the canonical bincode encoding
of the public program paired with its gate ciphertexts. The public
program is supplied by the application. It need not occur in the proof.

`HayateWireFrames.exactTrace` connects the reference selections to
the same recovered trace, including for operands represented by their
sum. `HayateWirePacket.packet` constructs the original pairs from
the program and gate ciphertexts. `HayateWirePacket.decision` adds
the selector and output checks to the driver's decision on every
path. For the setup computed from the key, `HayatePublicProgram`
uses `HayateWireEvents.Bound`. Its `plaintext` projection charges
one joint honest error and one inspection gap for every selected
output taken together. Both layouts use stride one here. The Rust
wired benchmark uses layout 17.

`HayateWireSecurity.one17With` and `protocol17With` accept
a setup reader such as `HayateSetupDriver.wire roots`. The variants
`one17` and `protocol17` specialize to a fixed setup.
Their `HayateWireRisk.Bound` gives the inspected bound,
exact transfer and a bound for a measured inspection gap.
`HayateWirePlaintext.pq128` charges that gap plus one joint honest
plaintext error on the canonical outputs against 7 · 2⁻¹³¹. A bound
on honest decryption error needs a separate argument.

### From the claim to the circuit certificate

`HayateClaimCheck.inspected` uses the recorded replies for a role.
It checks the packet alignment, equations and opening, and compares
the public key codewords with the committed rows. The page at each
draw must yield the packet's statement, handoff and outputs.
`HayateClaimBinding.bind` then lets the proof use a fixed claim on
those pages. The claim can differ across executions.

`HayatePackedSource` compiles the affine expressions into eight-lane
sources. `HayatePackedOrder` gives the coefficient, half, round and
gate indices. In Protocol 16, `HayatePackedContinuity` tests the two
endpoints and the cyclic successor relation on 1,024 slots. The last
active round has index 727. The wrap from 1,023 to zero uses the initial
accumulator. In Protocol 17, `HayatePrefixProduct` uses only increments
strictly before the current round in the multiplicand. The separate
final sum includes all increments. `HayatePackedExtraction` uses the
same handoff for switching and checks the output coefficients.

`HayateReadSlots.atStart` proves the early computation is fixed by
the first lookup draw. `HayateClaimBatch` also reads the first draw
of each gate's 37-draw fused block or 9-draw extraction block.
`HayateClaimSingle` handles the single-gate blocks. These comparisons
derive the `HayatePublic` checks for the specified key rows. The
verifier still checks the numerical equations at the sampled points.

### Lookup declarations

`HayateLookupRead.decoded` ties the 18 rotation jobs and 13 switching
jobs to the parent requests, ordered tuple entries, virtual linear
coefficients, backend records and child challenge indices. If
$e=\lceil\log_2 K\rceil$, the rotation length is $2^{21+e}$.
The switching request length is $K\cdot 2^{11}$ even when the
gate count is not a power of two. `HayateLookupManifest.determined`
shows that the records determine a single helper identifier, source
identifier and digest for every referenced slot. For a candidate
satisfying the lookup constraints on the base-field list,
`HayateLookupRecovery` derives the canonical bytes and base-32 digits.

`HayateManifestRead` recovers the manifest by taking a fixed public
occurrence of each required slot and checking every repetition.
For a stacked lookup, `HayateManifestReplies.reconstructed` recovers
the two context digests and all slot replies from the same records.
`HayateLookupLog` checks the tagged preimages of those digests against
the verifier's query log. This uses width eight, with $21+e$ logical
variables for rotation and $11+e$ for switching. The direct path
checks the helper parameters and uses the actual header commitments.
`HayateDigestLog.receipt` identifies the log checks with recorded
64-byte calls on non-challenge inputs.

`HayateRecognizeLookup` shows that equality of the decoded jobs on
all candidate tuples determines each required affine row. It tests
the constant and each coordinate separately. In the reverse direction,
`HayateLookupBackend.rotation` and `switching` build registries with
$54K$ and $25K$ physical source slots and prove that they give the
decoded jobs. Both row descriptions extend by zero outside their
local domains. This construction covers the lookup part of a packet.
It does not establish honest acceptance of the full verifier.

`HayateLeafSecurity` replaces the abstract opening condition by
equations at the recorded first opening request. `HayateOpeningIndex`
locates that request after the early, lookup and late phases.
`HayateTerminalLeaf.Check` reads the source evaluations and checks
all terminal values after compression, including virtual affine
sources. `HayateLeafPages.Equations` covers the first reciprocal
retry or the early checks, product tree, terminal equations and
late checks. The parameter and authentication checks remain in the
acceptance predicate.

### Physical tables

The following table gives zero-based table indices. Each switching
table has one row. Rotation uses three rows for a digit or a borrow
and six for a product, accumulator or key.

| Layout | Rotation key | Rotation borrow for gate $g$ | Switching key | Switching borrows for gate $g$ |
| --- | --- | --- | --- | --- |
| Protocol 16, one gate | 18–33 | 34–35 | 14–26 | 27–38 |
| Protocol 16, batch | $20K$ to $20K+15$ | $20g+18$ and $20g+19$ | $26K$ to $26K+12$ | $26g+14$ to $26g+25$ |
| Protocol 17, any size | $19K$ to $19K+15$ | $19g+17$ and $19g+18$ | $26K$ to $26K+12$ | $26g+14$ to $26g+25$ |

`HayateGeometryAddresses` and `HayateGeometrySwitching` prove the
physical positions, including the special one-gate order.
`HayateGeometryPlans.frame` fixes the encoded layouts on a successful
opening. The logical block sequence is either `0 1 2 – 0 1 2 –` or
`0 1 2 – 3 4 5 –`, where a dash denotes a zero block.
`HayateGeometryBindings.one16` selects the direct lookup commitments.
The stacked jobs use separate tagged inputs for the contexts and
slots, with width eight.

On the direct single-gate path the prover commits to both coefficient
and borrow tables before the first challenge. It publishes the borrow
digests later. The PQ128 frame offsets are 19 draws into rotation and
17 into switching. The quartic C128 offsets are 20 and 19.
`HayateDelayed` and `HayateJointOrder` use the initially visible
commitment to identify the common witness tree and the ordered slots.
`HayateParentRoots` shows that the early entries do not depend on
the unseen trailer. `HayateRootEvidence` proves the exact commitment
and row-height lists used for authentication once the trailer is
available.

The native direct verifier checks the same tree, consecutive slots
and joint group size in `deferred_witness_group`. Rotation uses
18 early and 2 delayed tables, switching 14 and 12. The key tables
between these ranges are independent. This is a verifier check on
the existing format. It leaves the wire order unchanged.

### Sparse requests

`HayateSparseReader` reads the parent declaration, including the
matrix context, ordered commitment list, tables, queries and values.
It reads the virtual NTT flags from the opening child. Rotation also
uses the child's physical evaluations and maps of eight logical rows.
The second and fourth forks determine which declarations to use.
The matrix entries and deferred values are canonical on this path.

`HayateStageOrder` lists the exact PQ128 table positions, query counts
and transform flags for each stage. `HayateStageView.projected` identifies
these three lists on the decoded source with their projections from the
sparse polynomial. On ordered openings, `HayateStageLimits` proves the
following sizes and requires a transform message with one flag per stage.

| Role | Stages | Maximum queries per stage | Row occurrences |
| --- | ---: | ---: | ---: |
| Fused rotation | $3+5K$ | 14 | $174K+96-3a$ |
| Prefix rotation | 7 | 10 | $168K+96$ |
| Switching | $2K+3$ | 1 at $K=1$, otherwise 6 | $53K+13-b$ |

Only the single-gate fused path can have nonzero $a$ or $b$. They count
rotation and switching sources omitted because an earlier source in the
same lookup had an equal commitment. The other paths preserve each slot.
A row appearing in two stages is charged twice. The decoded dimensions
meet the general parser's $320K+96$ limit without an extra size assumption.

`HayateDeferredParser.target_eq` expresses the compressed target as a sum
of stages. The lane index varies fastest, the inner
powers restart at each occurrence, and the outer exponent runs
continuously across stage boundaries. Short stages have zero padding.
`HayateDeferredWeights.action` verifies the coefficients by linearity,
including the optional NTT on each 1024-word block.

For any recovered base-field rows satisfying the sparse claims,
`HayateDeferredTop.parent` proves every original parent answer. It
combines the low-variable matrix evaluations with the three high
variables on rotation. It also covers repeated or omitted logical
rows. The switching path uses one physical row per table.

`HayateGeometryAnswers.rotation` and `switching` specialize this
to the protocol layout. `HayateGeometrySecurity` allows supplied
packed sources. `HayatePackedSecurity` generates them from the claim.
`HayateClaimSecurity` additionally derives the circuit certificates.
`HayateLoggedSecurity` strengthens the acceptance check to require
the ordered sparse plan and recorded parameter and lookup hashes.
Its context functions supply the claim, commitment headers and
parameter identifiers. Public inputs include the serialized parameter
structures. The verifier checks those identifiers against the log and
recovers stacked replies from the manifest. The packet decoder and
verifier driver remain parameters.

## Shared oracle and compact proofs

1. `HayateReversible.Circuit` uses a single uniform function on the
   disjoint union of two finite address types. A query preserves the
   address and applies a permutation of the remaining register controlled
   by that address and its full 4,608-byte answer. Quantum queries may
   mix both input types. `HayateXor.standard` is bytewise bitwise XOR.
   `HayateReversible.measure` proves exact simulation with two byte-addition
   queries and a clean temporary tape. `HayateXof.exact` handles mixed
   addresses in one layer per addition. Splitting off the unused suffix
   on digest addresses preserves uniform sampling by
   `HayateRandomTape.uniform`. The additive model also has a separate
   2⁻¹³³ bound at 2⁶⁴ + 2⁴⁰ additions in `HayateJoint.sound`.
2. The more general `HayateGame` bound permits a log supplied with
   the circuit output. Its measured output names a challenge address for each request.
   These names need not be distinct. The output and the challenge table
   determine a `HayateOnce.Receipt` with a claim, an optional proof
   and a log of at most 2⁶⁵ distinct digest inputs. Hash addresses
   have an injective byte encoding. Only log agreement may inspect
   the digest table directly. Further hash calls have to be recorded
   through the measured output. The log may contain guesses.
3. `HayateLeaves`, `HayateBlocks` and `HayateMultiproof` cover the
   leaf formats, grouping, requested positions and compact authentication.
   `HayateAuthenticated` combines the checks for the initial and later rounds.
   `HayatePins` checks public rows via their containing groups.
   `HayateRecheck` through `HayateReopen` transport the checks from the
   partial log to any collision-free extension. `HayateRebase` and
   `HayateUpdates` replace the extracted words while preserving the
   submitted equations and maps. Both roles must agree on the handoff.
4. For each request number, the reader is fixed in advance. It receives
   its name and the challenge table with that entry erased. It can
   follow hash links to decode an instruction which then reconstructs
   the necessary received words. `HayateInstructions.Match` requires
   successful decoding on the submitted log and **equality as functions
   of the database** with the instruction specified by the submitted
   prefix. This is stronger than agreement just on the submitted log.
   `HayateNamed.admitted` and `HayateOnce.registered` propagate the
   result. `HayateAncestry` handles paths through seed and finish
   hashes. `HayateByteReader.Source` recovers the preceding tuple hash
   for a reciprocal draw from its framed request, including early stops.
5. `HayateFill.capacity` reserves 3 · 2³⁸ watched digests for all trees.
   `HayateInstructions` reserves 2³⁸ more for links. A new cell changes
   a label only by hitting a stored or watched digest. `HayateDatabase`
   bounds the fraction by (m + 2⁴⁰) / 2⁵¹² for a table of size at most m.
   `HayateSide.drift` bounds the projector commutator norm by 2⁻²²¹.
   `HayateTwoOracles.Program.simulation` proves the exact compressed
   simulation. `HayateMeasurement.collisions` charges at most 2⁻³¹⁰
   for a collision in the final database. `HayateLogTransfer.transfer`
   adds at most 2⁻²²¹ for moving all log comparisons to this database.
6. `HayateFinding.find` resamples one named address. The reader sees the
   same erased table. For exceptional fraction ε and m additive queries,
   the bound is ((2m + 1)√ε + 2⁻²²¹ m(m + 1))². The proof sums squared
   amplitudes over names and averages over replacement tapes. It uses
   no assumption about the probability of picking a particular name.
   `HayateQueryCosts` charges up to 2¹⁸ pairs of sampler and algebraic
   tests per role. The respective fractions are 2⁻³¹⁸ and 2⁻²⁹⁴ with
   up to six additional 2⁻²⁶⁷ terms. `HayateExceptions.both` sums the
   two roles, the database collision and the single log comparison.

**Remaining implementation obligations.** The [source theorem](#what-an-ordinary-verifier-return-establishes)
starts at the typed verifier API. An application accepting proof files
must connect its decoder to the same statement and proof. A deployment
must also justify the projection and enforce or prove the address and
call bounds. Replacing the ideal function by SHAKE256 is a separate
assumption.

## Alternative parallel-query experiment

The **registered parallel-query experiment** has
probability at most **2⁻¹³²** of a wrong ciphertext, a wrong handoff
or failed canonical trace extraction under the stated checks. The submission, public statements,
handoff accumulators and outputs may depend on the oracle. A single
adversary and oracle are used for both roles. Every computation path
has at most 2⁶⁴ oracle calls and at most 2⁶⁴ query points. A parallel
batch counts as one call and contributes its width to the point count.

| Target | Single gate | Two or more gates |
| --- | --- | --- |
| Fused | `HayateBound.one16` | `HayateBound.protocol16` |
| Prefix | `HayateBound.one17` | `HayateBound.protocol17` |

Read `HayateBound.accepted`, `HayateDecoding.Submission.checked` and
`HayateSecurity.Sound` to see the event and its quantifiers.
The fixed parser receives a request index, the oracle outside this
request domain and the request bytes. At each request of a completed
proof its output has to agree with the pre-challenge data for that
phase. `HayateDecoding.determined` proves that this fixes the current
exceptional set. `HayateBound.sound` therefore reduces this experiment
to the more general `HayatePublic` theorems, which allow any reader
covering the exceptional sets.
`HayateCertified.refines` shows that the public layout checks imply
the candidate-by-candidate conditions of `HayateExecution`.
`HayateDispatch.Plan` constructs both roles' requests from the leaf,
prior answers and the side oracle. The input domain must have a unique
byte representation, as in `HayateFramed.uniqueBytes`. The check admits
certain exceptional paths even without a complete opening. An early
failure in the main sampler requires no switching proof.
`HayatePartial.matchedAt` requires the seed and overlapping headers
only for the current key child, so a failed key lookup can be charged
before the opening child exists.

`HayateSecurity.transfer` adds the probability of external acceptance
outside this experiment. `HayateSecurity.pq128` proves the 2⁻¹²⁸
integrity conclusion when that extra probability is at most
15 · 2⁻¹³². `HayateWired.trace_integrity` handles all wires, selected
outputs and handoffs of the prefix program together. `HayateWired.total` and
`HayateWired.pq128` account separately for honest decryption error.
The latter shares the same remaining budget with the correspondence
error.

Applying this alternative parallel-query theorem to the Rust verifier
still requires a bound on that correspondence error. The source
result above uses the ideal byte experiment. The executable
`HayateExtractor.recover` recomputes the traces from the gate statements
and checks the handoffs and ciphertexts for the entire batch. Its
`sound` theorem characterizes every successful return. `failure`
identifies a return of `none` with the failure event in the security
statement. `HayateGate.Trace.exactTrace` proves equality with any satisfying
arithmetic trace, including each rotation step, the pre-bias accumulator,
the switching increment and the switched ciphertext.
`HayateCircuit.Claim.faithful_of` ties every submitted handoff to that
trace. Computational knowledge extraction from an arbitrary external
proof requires a separate reduction. Encryption privacy also
requires its own analysis.

## Proof map

| Question | Where to start |
| --- | --- |
| Which field and basis does the proof use? | `HayateGoldSix.irreducible`, `basis_power`, `card` and `descriptor_eq` use the Goldilocks extension defined by X⁶ − 7. |
| What happens on a short XOF prefix or a rejected reciprocal? | `HayateTape`, `HayateRetry`, `HayateCoins`, `HayateStops.rate`, `HayateTable.reciprocal` and `HayatePositions.retry`. |
| How are the opening schedules certified? | `HayateRounds`, `HayateProfiles.shape`, `HayateQuery.powers` and `HayateEta`. The key opening uses powers of **one** shared eta. |
| How are sparse claims linked to a common word? | `HayateBatchScript`, `HayateWhir`, `HayatePcs`, `HayateStage.main`, `HayateStage.key` and `HayateStage.Stage.recover`. |
| Where are the algebraic checks? | `HayateGkr.Data.recover`, `HayateComparison`, `HayateProducts`, `HayateEquality` and `HayateRole.Role.recover`. |
| What do the recovered rows mean? | `HayateBase`, `HayateProjection`, `HayateTransform`, `HayateRotation` and `HayateSwitch`. Both roles use the same accumulator in `HayateCircuit.Claim.finish`. |
| How is the public layout verified? | `HayateLocations`, `HayateRouting`, `HayateMapping`, `HayateAffine`, `HayateKeyMap`, `HayateMainMap` and `HayateRotationMap` specify the slots, addresses, offsets and coefficients. |
| What can the current test depend on? | `HayateGuide`, `HayateBatchPrefix`, `HayateWhirPrefix`, `HayateGkrPrefix`, `HayatePackedPrefix` and `HayateVisible` specify the phase data. |
| How does the parser give a valid reader? | `HayatePresentation.View.fixed`, `HayateDecoding.Submission.covered`, `HayateReader.replay`, `HayateFramed.previous` and `HayatePartial.atInput`. |
| How is the arithmetic witness computed? | `HayateEvaluator.blind_eq` and `trace_eq` verify one pass over the rotations. `HayateExtractor.backward`, `issued`, `interactive` and `quantum` connect the evaluator to extraction. |
| How are the two roles composed? | `HayatePaths.supportedAt`, `HayateIndex`, `HayatePartial.distinctAt`, `HayateReader.Reader.key` and `HayateExecution.sound`. |

The opening constructors instantiate the main LiftWHIR and plain
switching paths. The generic role theorem permits any opening satisfying
its recovery contract. Applying it to native data requires the specific
received words, public keys, claims, layouts, transformations and
messages. The `linked` predicate checks the correspondence between the opening
weights and source matrices. `HayateAffine.pinnedRows` checks the
public rows against the received codeword. `fromCode` then fixes these
rows for every candidate on the common list. The rotation and switching
maps compare the remaining affine coefficients using these public
substitutions. `Certificate.registered` transfers those checks to the
actual pool. The proof checks the resulting products, lookup
membership, radix conditions, rotations, switching and output equations.
In particular, `HayateSwitch.uniqueDigits` and `duplicate` derive equality
of the two switching halves from both reconstructions and their range
checks.

## Randomness and parallel replay costs

The core table at each address contains 576 eight-byte words. Rejection sampling uses
the leading words for up to 548 prime-field coefficients. The WHIR
queries use ordered positions with replacement before sorting and
deduplication. The first reciprocal rejection can be charged without a
later opening. The bound counts zero and every allowed public row of
one to three entries with values up to 1024, even if the table is chosen
adaptively. The reciprocal address must preserve the preceding tuple
hash request within its child.

`HayateFiatShamir.conditioned` bounds quantum finding after fixing the
other domains. The one-role charge before repeated labels is at most

    C = 2^-169 + (1 + 2^65)^2 (6 · 2^-267 + 2^18 · 2^-294)
      ≤ 25 · 2^-139.

The 2⁻¹⁶⁹ term covers early sampler exceptions. The main role has a
causal request sequence. The second role can also use a previous
main-role answer in the same domain. `HayatePartition.separate` and
`HayatePrior.find` pay a factor of four when the addresses differ.
The proof uses a random subset of addresses that separates them with
probability one quarter. This adds no verifier randomness.

A lookup child and a PCS child each occur twice on the same parent.
`HayateSeeds.recorded` reads the earlier seed from its kind-3 response
frame in the later request. The native child header fixes the seed.
The two specified repetitions together cost at most 2⁻³⁸⁰. Thus the
joint bound is C + 4C + 2⁻³⁸⁰ ≤ 2⁻¹³². This does not require an ideal
hash to be injective on its entire input space.

The stream and position checks use the native frame format with valid
64-bit lengths. A fixed reader can see the request and the oracle
outside its domain. Its exceptional set must contain the verifier's
bad answers at each reached address and satisfy the same rate bound.
`HayateSequential` gives an alternative proof for exact agreement on
admissible runs with complete child headers. Recovering an earlier seed from a parent frame does
not prove that a hashed child header uniquely binds a parent statement
or commitment. Those semantics and the connection of actual proof
bytes to each registered test are open obligations.

## Profiles and the separate compiler calculation

| Blowup | C128 main queries | PQ128 main queries |
| --- | --- | --- |
| 2 | 278, 278, 102, 62 | 576, 576, 212, 127 |
| 4 | 122, 122, 68, 45 | 254, 254, 140, 94 |
| 8 | 82, 82, 55, 39 | 168, 168, 111, 80 |

The switching opening uses the first three entries in each row.
C128 uses extension degree 4 and width 4. PQ128 uses degree 6 and
width 8. The batch fold of shared-key checks takes three or six
challenges, respectively. A singleton skips those challenges.

`Protocol16VirtualAndQromSecurity` and `Protocol17PrefixAndVfheSecurity`
contain the classical expected-work results and the compiler estimates.
The modeled PQ128 round-by-round error is at most 2⁻²⁷⁰ for blowups
2 and 4 and 2⁻²⁶⁶ for blowup 8. The arithmetic includes the lookup,
packing, both DEEP rounds and the switching eta term.
`bcsExtractionError` retains the theorem coefficients for state
restoration, extraction, offline, online and commutativity errors.
`HayateMerkle.profiles` also treats fractional query masses.

`HayateKnowledge.Verifier.rrbr` checks the empty, prover and terminal
knowledge-state conditions and the existential restoration event of
Definitions 3.5 and 3.6 of [Chiesa et al.](https://opencryptology.org/2025/2166/versions/20260428T172000Z.pdf#page=26).
The ideal interactive experiment has an explicit instance and no
implicit input. Its witness records every canonical trace and the
submitted handoff. The backward extractor evaluates the public circuit
for every gate. The state, which may be inefficient, uses one accepting
continuation to determine the current exceptional set. Earlier prover
messages, the current prover message and earlier public tapes must
determine this set across accepting completions.

`HayateTyped.protocol16`, `protocol17`, `one16` and `one17` combine
this state argument with the numerical estimate. Their parser takes
the public instance, earlier interaction and current prover message.
For two complete transcripts with the same prefix through that message,
`HayateAnnounce.fixed` gives equality of the current exceptional sets.
`HayateTyped.of_complete` transfers the estimate to an existing game
when all of its complete accepting transcripts display these data. The interactive
verifier uses at most 2¹⁹ rounds and reveals an independent uniform
36,864-bit tape before decoding each answer. The one-step restoration
probability is at most 2⁻²⁶⁶, including sampler failures. The per-step
bound enters the compiler as a maximum. That is separate from the
tighter profile estimates and from the sum of losses in direct QROM
replay. The calculation allows 2⁶⁴ each for the query budget, verifier
and decider queries, aggregate openings and implicit input count.

`HayateTransitions.games` instantiates two VCVio games. The first
bounds the probability of restoring any witness. In the second,
a message whose probability of leaving the doomed set exceeds the
threshold gives a valid extracted witness. `HayateAdaptive.total` and
`HayateExtractor.interactive` prove the full fresh-coin bound **2⁻²⁴⁷**
after summing the one-step losses. Arbitrary randomized setup chooses
the claim together with private state. Prover moves can use that
state and the whole preceding interaction.

`HayateAttached.protocol16`, `protocol17`, `one16` and `one17` take
the phase data explicitly in the interactive messages. For a complete
history with the two required packet representations, they prove an
equivalence between acceptance of the algebraic checks and the
existence of an accepted annotated history erasing to that history.
This pointwise statement does not implement online annotation by an
honest prover.

The proof does not include a runtime model for the extractor or a
reduction of the deployed transcript to this interactive experiment.
The raw alphabet size concerns the ideal verifier. The Rust transcript
need only consume the requested prefix and can use a variable number
of bytes. A query trace alone cannot prove the compiler hypotheses.
`HayateMerkle.pq128_indexed` applies VCVio multi-extractability to
independently indexed ideal trees with 512-bit digests. The native
Merkle implementation shares node hashing across trees. A level and
position alone do not supply a unique tree identifier. There is no
proved replacement of the ideal oracle by the concrete SHAKE256
implementation in this development.

The indexed theorem uses VCVio's `MultiExtractor.Admissible`.
The literal clauses in Definition 7.1 of the cited draft require
a repeated index to produce all ⊥ and prefix consistency on every
tuple. Extend a short tuple by repeating its final index and apply
prefix consistency. This forces all ⊥ already on the short tuple, as
shown by `MultiExtractor.AdmissibleLiteral.extract_eq_bot`.
The indexed library theorem restricts prefix consistency to tuples
with distinct indices.

`HayateConditions.literal` proves the unmodified conditions for a
**single commitment index**. `HayateVcTree.concrete` proves perfect
completeness and the VCVio P1–P5 games for the addressed tree with
expanded path logs. `HayateVcTree.compact` converts a verified native
multiproof to such a check. `HayateVcPrice.pq128_sup` verifies the
numerical compiler estimate using these error functions for length ℓ
and path cost b with ℓb ≤ 2⁴⁵ and b ≤ 23. This single-index theorem
does not supply independent oracles for the full indexed compiler.
The direct `HayateGame` proof uses neither the compiler theorem nor
its index convention.

## Reproducing the checks

With the project dependencies installed, run the focused Lean targets
from this repository.

```bash
scripts/in-container lake build \
  FormalProof4FHETest.HasteBootsHayateAudit \
  FormalProof4FHETest.HasteBootsProtocol16Audit \
  FormalProof4FHETest.HasteBootsProtocol17Audit
```

The audits guard the axiom lists of the selected declarations.
They allow only the standard Lean axioms `propext`, `Classical.choice`
and `Quot.sound`. The local project configuration treats warnings
as errors.

To compare the Rust schedules to Lean, export the fixtures from this
repository after building the targets. The suite covers both layouts
at all three blowups and 1, 2, 3 and 1,024 gates.

```bash
work=$(mktemp -d)
scripts/in-container lake env lean -s65536 --run scripts/HayatePlan.lean --suite >"$work/suite"
scripts/in-container lake env lean --run scripts/HayatePlan.lean 17 4 2 >"$work/plan"
```

Run the following in the same shell from the sibling HasteBoots repository.

```bash
cargo test --locked --release -p helper extension_basis_and_coefficient_order_match_binomial_reference
cargo test --locked -p pcs --test classical_word_history
cargo test --locked -p pcs --features hash-audit --test hash_audit
cargo test --locked -p pcs --lib pq128_leaf_encodings_match_raw_word_layouts
cargo test --locked -p pcs --lib ranked_queries_preserve_all_draws
cargo test --locked -p snarks --lib --features transcript-audit \
  reciprocal_retry_observer_follows_actual_rejection_branch
HAYATE_AUDIT_FIXTURES="$work/suite" cargo test --locked --release -p vfhe \
  --features transcript-audit --example native_whir_pbs_benchmark -- --include-ignored
HAYATE_AUDIT_PLAN="$work/plan" HAYATE_AUDIT_PUBLIC="$work/public.bin" \
  cargo run --locked --release -p vfhe --features transcript-audit \
  --example native_whir_pbs_benchmark -- \
  --v17 --pq128 --batch 2 --batchfold --no-pow --blowup 4
```

Return to FormalProof4FHE in the same shell. The fixture path must be
visible inside the container.

```bash
scripts/in-container lake env lean -s65536 --run scripts/HayateStatements.lean \
  --self-test "$work/public.bin"
```

`HAYATE_AUDIT_PUBLIC` is optional. It writes a new file after the
PQ128 SHAKE256 audit succeeds and refuses to overwrite an existing
file. Use a fresh name for each run. The `HayatePQ2` tuple is a test
transport. It contains the observed typed parent header, setup,
public frames and draw counters, resolved operands and outputs,
both lists of commitments and the observed reciprocal rejections.
`HayateFixture.exact` proves that a successful read gives the canonical
encoding of the entire export and agrees with the two public statements.
`HayateRetryBoundary.switch` determines the switching frame boundary
from the reciprocal retry positions. `HayateFixture.recovered` proves
that, for a fixed public key, the decoded statement and the exported
gate references give the same canonical trace recovery result.

The self-test rejects altered headers, suite bytes, frame labels,
positions, handoffs, commitments, malformed retry lists, noncanonical
integer encodings and truncated or extra bytes. Run without a flag
to check unmodified fixtures. Use `--expect-reject` to check that each
supplied fixture is rejected.

To test all three blowups and batches of one, two and three gates on
the fused, prefix and wired variants, build the benchmark with the
`transcript-audit` feature and run this from FormalProof4FHE. The
runner creates the output directory and keeps the logs and fixtures
there. With Cargo's default target directory, the commands are

```bash
python3 scripts/check-hayate-runs.py "$work/suite" \
  ../HasteBoots/target/release/examples/native_whir_pbs_benchmark \
  "$work/matrix" --classical
scripts/in-container lake env lean -s65536 --run scripts/HayateStatements.lean \
  "$work/matrix/"*.bin
```

The runner checks 27 PQ128 configurations. The `--classical` flag
adds the corresponding 27 C128 runs. Pass `--execution` to
also export and check the ordered call journal for each PQ128 run.
To rerun only the Lean check in the same container, run

```bash
scripts/in-container lake env lean -s65536 --run scripts/HayateExecution.lean \
  "$work/matrix/"*.execution
```

For one benchmark run set `HAYATE_AUDIT_EXECUTION` to a fresh
file path. Use `HayateExecution.lean --self-test` to check the
export and reject test mutations of the reader sequence, setup
and PCS counts, and framing. A wired run writes an additional
file with suffix `.wires`. Pass `--wired` to require it. Lean
checks the actual public selectors and intermediate ciphertexts,
compares every resolved reference with the journal's gate inputs
and outputs, and proves that they give the same canonical claim
for a fixed key.

Use `--v16` for the fused layout and `--v17 --wired` for dependent
gates. Regenerate the plan with the matching layout, blowup and batch
size for each run. Wired runs use layout 17. Omit `HAYATE_AUDIT_PLAN`,
`HAYATE_AUDIT_PUBLIC` and `--pq128` for C128. The audit adds observation cost.
Use the paper repository's `benchmark.md` for timing measurements.

| Target | Gates | Fused requests | Prefix or wired requests |
| --- | ---: | ---: | ---: |
| PQ128 | 1 | 713 | 697 |
| PQ128 | 2 | 1011 | 953 |
| PQ128 | 3 | 1169 | 1069 |
| C128 | 1 | 719 | 703 |
| C128 | 2 | 941 | 881 |

These counts include four child seeds and four finishes. They exclude
checkpoints, field receipts, four zero-length type declarations and
extra reciprocal draws on retries. `HayateDrawCharges` proves that
erasing the twelve structural entries gives exactly the two security
schedules with their per-slot costs. `HayateDrawSizes` bounds every
effective request. `HayateIdentify` proves uniqueness of the label,
kind, size and preceding bytes at any well-formed planned address.

The Rust audit compares the request order, scalar or vector marker,
field basis, size and retry positions. It replays the parent and child
prefixes, response frames and field receipts from the observed bytes.
It independently derives the profile and parameter inputs, checks
the four leaf formats, compares the later roots at the OOD requests,
and matches the authenticated positions to all seven WHIR query
lists. It checks each indexed prover message at its challenge and
compares the commitment, tree, slot, group size and physical row count
in each opening with the recorded SHAKE calls. It compares the
ordered lookup tables, affine terms and backend identifiers with
the direct or stacked commitments. It checks the deferred stage order,
query counts and transform positions, and recomputes the three high folds.
It verifies the multiplicity totals and recomputes the compressed
lookup terms, table products, product tree reductions and terminal
values for both roles.
The exported Lean suite includes 24 draw schedules, 24 parameter
preimages, three typed parent queries, one wired program and 48
opening plans covering both roles, both layouts, four batch sizes
and three patterns of equal commitments. Negative tests cover
truncated cubics, noncanonical lengths, misplaced messages, unequal
multiplicity totals, altered borrow transitions and exchanged
row groups with the same total number of rows. The PQ128 leaf tests
include lazy Goldilocks words. The query tests include 576 positions.
The separate
executable first-declaration tests check the 134-byte SHA-512 node
format including the height and position. These tests exercise the
audit machinery. They do not prove binding for SHAKE256.
