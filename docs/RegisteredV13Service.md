# Registered Protocol 13 in Lean and Rust

This guide covers the **registered Goldilocks service with trusted local
installation** in HasteBoots. The Rust examples are
`pcs/examples/registered_batch.rs` and `pcs/examples/registered_v13.rs`.
The HasteBoots integration guide is `docs/registered-v13.md`.
Keep this result separate from the single-shot Protocol 13 implementation
and the older Protocol 12 results in [the proof history](HasteBootsProofStatus.md).

## What a successful execution means

The service reuses one trusted evaluation key. A host may select slots,
register new input pairs, read a shared oracle, request local preparation
and adapt typed or encoded submissions to previous replies. Local
preparation derives a verification plan and expected PBS output from the
registered pair, key, salt and packet. Installation remains under trusted
control. An untrusted client gets no installation operation.

[HostExecution](../interop/aeneas/calibrated-statement/V13FractionLiveContract.lean.in)
records the extracted execution for every unused salt suffix, replies,
fresh activations, the final consistent registry, exact public counters,
prepaid limits and honest delivery totals on one history. For every
positive submission, `AllClientAccepts` requires the original inputs,
canonical PBS output and a request that reattaches to the retained plan
and verifies in the Lean protocol. A positive byte submission also
requires [a proper transfer](../interop/aeneas/calibrated-statement/V13FractionWireAccepted.lean.in).
This result does not give a permissionless proof system, a privacy theorem
or a claim about the compiled binary.

## The registered batch

For `PublicKey::batch_serial`, start with
[`registeredOwnedSerial`](../interop/aeneas/calibrated-statement/V13FractionRunnerRateSerial.lean.in).
For `batch_indexed`, use
[`registeredOwnedIndexed`](../interop/aeneas/calibrated-statement/V13FractionRunnerRateIndexed.lean.in).
Each bounds the probability that a sampled execution lacks
[`OwnedCoverage`](../interop/aeneas/calibrated-statement/V13FractionRunnerCoverage.lean.in).
The input, key and sampler schedule must meet the stated tests.
[`serialOwnedWithAdvice` and `indexedOwnedWithAdvice`](../interop/aeneas/calibrated-statement/V13FractionRunnerRateAdvice.lean.in)
also cover seed-dependent selection from a finite menu, with a factor
for the menu size.

Follow [`OwnedCoverage.execution`](../interop/aeneas/calibrated-statement/V13FractionExecutionCoverage.lean.in)
to [`ExecutionBatchRun`](../interop/aeneas/calibrated-statement/V13FractionExecutionRun.lean.in).
It adds the public grant counter to the
[`OwnedRun`](../interop/aeneas/calibrated-statement/V13FractionRunnerRun.lean.in)
from `OwnedCoverage.session` on the same event.
For every valid coefficient realization of the key, admitted input width
and finite list of clock grants, this relates one `HostExecution` to all
of the following observations.

* [The batch receipt](../interop/aeneas/calibrated-statement/V13FractionBatchPrefixReceipt.lean.in)
  counts a consecutive prefix of the actual input. Every accepted slot
  has a matching verified submission. Completion covers every slot.
* [The public Rust result](../interop/aeneas/calibrated-statement/V13FractionExecutionReturn.lean.in)
  fixes a unique handle. [Its receipt](../interop/aeneas/calibrated-statement/V13FractionExecutionReceipt.lean.in)
  records the number of grants and the combined cost query.
  [The inner receipt](../interop/aeneas/calibrated-statement/V13FractionRunnerViews.lean.in)
  gives the status, state, balance, measurement, resources and three cost
  queries directly on that handle. The underlying
  [registry receipt](../interop/aeneas/calibrated-statement/V13FractionRegistryBatchReceipt.lean.in)
  identifies the key, commitments, successor private stream and counters.
* [The priced history](../interop/aeneas/calibrated-statement/V13FractionBatchCertifiedResult.lean.in)
  ties that receipt to the reached verifier and prover computations.
  The resource snapshot is fixed before the choice of operation weights.
  [Dispatch accounting](../interop/aeneas/calibrated-statement/V13FractionDispatchPricesUsage.lean.in)
  covers setup, PBS, row transforms and cache use. The operation counts
  are bounds on the selected computations.

The batch constructor checks the length of the selected stream bank
and rejects partial records or mismatched bank lengths
[before installation](../interop/aeneas/calibrated-statement/V13FractionExecutionEntry.lean.in).
The measured client reads two arrays of 729 little-endian field words
per record. `owner::install` keeps the key, binding, client and verifier
cache together. A [remote borrow](../interop/aeneas/calibrated-statement/V13FractionRegistryOwnerFields.lean.in)
can update the client and a local borrow can update the cache. The
[serial and indexed preparations](../interop/aeneas/calibrated-statement/V13FractionRegistryTransportSources.lean.in)
preserve the returned generator or bank even on a failed attempt.
[`driveBatchExact`](../interop/aeneas/calibrated-statement/V13FractionRunnerAdvance.lean.in)
uses those updates in the next call to the extracted `runner.Session.advance`.
The [empty handle](../interop/aeneas/calibrated-statement/V13FractionRunnerClosed.lean.in)
retains no usable credit, receipt or continuation. The Rust tests
separately exercise the effect of unwinding on that handle.

### Completion and prices

On a certified run, suppose all `n` input records are canonical and the
initial credit covers `110580000000003 * n`. Let `G` be the sum of the
requested grants. The journal records `min(G, 3*n)` calls and
`min(G, 3*n+1)` decodes. Each complete triple registers, prepares and
verifies one pair. Completion holds exactly when `G ≥ 3*n`. The status
becomes `Halted` at `G > 3*n`. For an empty batch the initial state is
already complete. For arbitrary inputs use `complete()` to distinguish
success from early termination.

Let `B` be the sum of the submitted proof encoding lengths in a completed
batch. [The invoice](../interop/aeneas/calibrated-statement/V13FractionBatchInvoiceJournal.lean.in)
determines `B` uniquely. The following quantities are cumulative.

| Quantity | Logical amount |
| --- | --- |
| Sent payload | `29160*n + B` bytes |
| Received payload | `11945*n + B` bytes |
| Controller | `127973*n + 5*B`, plus `13123` if halt was observed |
| Program | Controller plus `110580000000003*n`, strictly below `2^111` |
| Weighted session | Controller plus the selected service allowance once |

The controller includes advice, decodes, both directions of traffic and
the reserved work for pair checks and proof handling. An outstanding
prepared proof already counts as received at an
[intermediate cutoff](../interop/aeneas/calibrated-statement/V13FractionBatchInvoiceCost.lean.in).
The standard client has [defined lengths](../interop/aeneas/calibrated-statement/V13FractionBatchVolumeTrace.lean.in)
even on a denied contact. Its
[weighted session price](../interop/aeneas/calibrated-statement/V13FractionBatchLedgerCharges.lean.in)
is below `2^230`.

### Charging the host

The [grant counter](../interop/aeneas/calibrated-statement/V13FractionExecutionSchedule.lean.in)
distinguishes the length `L` of the grant list from its sum `G`. Each
call to `advance` counts once, even for zero fuel or a terminal client.
For example, grants `[2, 1, 1]` give `L = 3` and `G = 4`. On a successful
one-record run these produce three service calls and four decodes.

Use `execution_cost(&weights, per_grant, external)` to charge for
entering the handler and for work outside the measured client. Both
returned prices already include `external + L * per_grant`. Supply
preprocessing, auxiliary computation, transport framing and observation
costs once for the whole prefix. Choose one of the two prices.

[`ExecutionInvoice.covers`](../interop/aeneas/calibrated-statement/V13FractionExecutionInvoice.lean.in)
covers any external work bounded by the surcharge and any service
counts covered by the snapshot, at the requested weights. The caller
must justify these prices. For a representable grant count the surcharge
is below `2^160`, the combined program below `2^198`, and the combined
session below `2^231`. For a [completed canonical batch](../interop/aeneas/calibrated-statement/V13FractionExecutionFinished.lean.in)
with sufficient credit, the combined program is below `2^161`. The quote
is unavailable after more than `u128::MAX` grants. Counter exhaustion
preserves the protocol receipt. An interrupted handle has no receipt.

## Programmable measured sessions

For the programmable exchange in `registered_v13.rs`, start at
[`registeredProgramSerial`](../interop/aeneas/calibrated-statement/V13FractionProgramRateSerial.lean.in)
or [`registeredProgramIndexed`](../interop/aeneas/calibrated-statement/V13FractionProgramRateIndexed.lean.in).
The failure event is the absence of a certified execution for the
chosen [array program](../interop/aeneas/calibrated-statement/V13FractionPacketClockProgram.lean.in).
The hypotheses fix the program distribution, input bytes and loading
function. Success provides one
[`ProgramCoverage`](../interop/aeneas/calibrated-statement/V13FractionProgramCoverage.lean.in)
history. Every finite grant list selects a [cutoff](../interop/aeneas/calibrated-statement/V13FractionProgramCut.lean.in), including cuts
during local computation, after prior decisions and before an unfunded
call. The
[finite advice selection results](../interop/aeneas/calibrated-statement/V13FractionProgramRateAdvice.lean.in)
account separately for choosing among a finite family of programs.

| Rust boundary | Lean result |
| --- | --- |
| `PublicKey::new` | [`installIff`](../interop/aeneas/calibrated-statement/V13FractionKeyOwnerReady.lean.in) identifies the admitted matrices. [`keyWorkersSchedule`](../interop/aeneas/calibrated-statement/V13FractionKeyOwnerWorkers.lean.in) covers each complete permutation of the independent workers. |
| `tree_fold::start` and `packet` | [`installRegistryExact`](../interop/aeneas/calibrated-statement/V13FractionKeyServiceInstall.lean.in) binds the client, cache and key groups. [`loadedPacket`](../interop/aeneas/calibrated-statement/V13FractionTreeRegistrySlot.lean.in) uses the same key and framed slot. |
| `measure_serial` and `measure_indexed` | [`coefficientMeasureExact`](../interop/aeneas/calibrated-statement/V13FractionKeyLaunchMeasure.lean.in) composes key admission with the measured device. The corresponding `coefficientRunExact` covers the unmetered clock. |
| `metered_serial` and `metered_indexed` | [`ProgramLayout`](../interop/aeneas/calibrated-statement/V13FractionProgramLayout.lean.in) relates each stream layout to the device. [`ServiceConfig.programExact`](../interop/aeneas/calibrated-statement/V13FractionProgramExact.lean.in) identifies the resulting handle after key admission and any sequence of grants. |
| `MeasuredSession::advance` | [`ProgramRestores`](../interop/aeneas/calibrated-statement/V13FractionProgramDrive.lean.in) ties each returned status to the successor handle. [`LedgerReturn.program`](../interop/aeneas/calibrated-statement/V13FractionProgramDispatch.lean.in) ties the handle to the measured ledger and dispatch trace. |
| `program_cost`, `session_cost` and `execution_cost` | [`ProgramReceipt`](../interop/aeneas/calibrated-statement/V13FractionProgramReceipt.lean.in) relates all three queries to the same ledger and resource snapshot. [`ProgramInvoice`](../interop/aeneas/calibrated-statement/V13FractionProgramInvoice.lean.in) reconciles the two execution prices. |

The session execution horizon is the sum of requested fuel clipped at
`u128::MAX`. Calls after halt, denial or exhaustion count as host
grants and leave the protocol receipt unchanged. A halt check counts
as one decode. Resuming an already halted
state manually via the lower-level measurement API can pay for that
check again. The ledger prevents such re-entry.

### Programmable controller costs

Write `D` for decoded instructions, `A` for advice bytes, `B` for
transferred bytes, `E` for external computational work, `C` for the
admission debit, and `S` for one weighted service allowance. In common
logical units the report satisfies

```text
controller = D + A + B + E
program    = controller + C
session    = controller + S
```

[`TimeReceipt.calibrated`](../interop/aeneas/calibrated-statement/V13FractionMeterChargeRefine.lean.in)
reconciles these units with the machine history, including terminal
checks and payloads beyond the service's funded counters.
[`sessionQuote`](../interop/aeneas/calibrated-statement/V13FractionSessionQuoteTotal.lean.in)
proves a strict 230-bit bound on the last sum for `session_cost`.
For `execution_cost`, replace `E` by `external + L * per_grant` in the
controller formula. The combined session then fits in 231 bits.
[`ProgramViews.unavailable`](../interop/aeneas/calibrated-statement/V13FractionProgramAvailability.lean.in)
characterizes the two causes of a missing combined quote on a certified
live handle. Either a structural payload length is missing or the grant
count exceeds `u128::MAX`. An [interrupted handle](../interop/aeneas/calibrated-statement/V13FractionProgramClosed.lean.in)
has zero usable credit and no retrievable state or quote. A denial
retains the unspent balance.

The example uses grants of 2 and 3, four service calls and five decodes.
The two grants cost 34 units at the example rate, and the caller adds
113 external units. The host must justify these prices, including any
callback work. The example weights only private words and SHAKE rate
blocks on the service side.

## Probability statement

The underlying host theorems are [registeredSerial](../interop/aeneas/calibrated-statement/V13FractionAuditChronological.lean.in)
for one dedicated private word stream in chronological preparation order
and [registeredIndexed](../interop/aeneas/calibrated-statement/V13FractionAuditBank.lean.in)
for a separate stream at each fixed slot. These schedules have different
sampler hypotheses. Both bound failure to supply a certified execution
at **any finite stopping point** with the same history for **every
registry-wide retry allowance**, including zero. The indexed case also
covers every initial scratch buffer. The certified execution includes
the public work report, private read accounting and transform bounds.
See [CappedPrefix](../interop/aeneas/calibrated-statement/V13FractionAuditPrefix.lean.in)
for the exact states and [TransformReceipt](../interop/aeneas/calibrated-statement/V13FractionAuditTransforms.lean.in)
for the conditions on transform implementations.

Let `n` be the registry size, `W` the initial remote credits,
`w = floor(W / 2)` and `k = min(n, w)`. Lean requires `n ≤ 2^64`,
`n ≤ Usize.max` and a `u128` balance. The conditional upper bound is

```text
(w - k + k * (1023 * 2^117) + n * 2334052 * 2^64) / 2^256 + δH + δR
```

The [exposure calculation](../FormalProof4FHE/HasteBoots/WhirNativeFractionExposureExact.lean)
pools prepaid credits. The [private sampling term](../interop/aeneas/calibrated-statement/V13FractionSourceRngPrice.lean.in)
covers six rejected candidates at any required address. The residual
losses bound specific comparisons for **each finite prefix**.

* `HostHashBound` compares the fixed hash provider against the ideal
  shared oracle on the activation failure tests. Its loss is `δH`.
* `SerialSamplerBound` or `WordSamplerBound` compares the applicable joint
  seed and salt distribution with the ideal stopped sampling experiment
  on the corresponding tests. Its loss is `δR`. The word callback must
  return a word and successor state on every call.

These are explicit hypotheses. Neither a `CryptoRng` implementation nor a
choice of SHAKE256 establishes the two numerical losses. The [ServiceRates](../interop/aeneas/calibrated-statement/V13FractionAuditRates.lean.in)
fields below give sufficient conditions for either theorem. Its
`reserved` field handles other choices by an integer inequality.

| Field | Slots | W | Maximum δH + δR | Failure at most |
| --- | --- | --- | --- | --- |
| `one128` | ≤ 1 | any | 2⁻¹⁴⁰ | 2⁻¹²⁸ |
| `pair128` | ≤ 2 | ≤ 3 · 2¹¹⁷ + 5 | 2⁻¹⁴¹ | 2⁻¹²⁸ |
| `many80` | ≤ 2⁴⁹ | any | 2⁻⁹¹ | 2⁻⁸⁰ |
| `modest80` | any fitting | ≤ 2⁵⁰ | 2⁻⁹¹ | 2⁻⁸⁰ |
| `any65` | any fitting | any | 2⁻⁷⁶ | 2⁻⁶⁵ |

These exponents bound the joint service failure probability under the
given assumptions. A claim about 128 bits of concrete computational
security additionally needs justified replacement losses at the relevant
adversarial budget and a cost interpretation for that implementation.

## Following a work report

The proof templates live in [calibrated-statement](../interop/aeneas/calibrated-statement/).
Search for the following declarations in the generated `ServiceProof.lean`
or the templates.

| Starting declaration | What to inspect |
| --- | --- |
| `ServiceConfig.registeredBytesAccept`, `ServiceConfig.boundInvokeExact` | Retained packet, input comparison, byte decoding and the installed verification call |
| `HostExecution.reported`, `AccountedRun` | The extracted public report, logical oracle costs, proof bytes and the 532,009-byte parser limit |
| `HostExecution.capped` | Preservation of every certified trace with a finite shared retry allowance, including zero |
| `ServiceConfig.localCharges`, `ServiceConfig.cappedSerial`, `ServiceConfig.cappedIndexed` | Funded operations and actual local starts on returning runs, including partial sampling and failed attempts |
| `HostExecution.pbs`, `LocalCharges.pbs` | External products, forward and inverse transform counts and pointwise multiply-adds |
| `HostExecution.readout` | Key and session row readers, saved PBS rounds, row encoding, commitment roots and the public transform report |

The Rust reports count logical operations. Raw reads cost two admission
credits whatever their buffer size. Their input, output and rate blocks
are separately counted using 192-bit volumes. `work_bound()` allows one
successful proof per fresh registration. Use the enforced
`registered_service_with_retries` and `capped_work()` for private draws
and transforms including failed local attempts. For a combined allowance,
`capped_resources()` also covers local oracle traffic on failed preparations.
Choose a single final snapshot to avoid counting setup and the unused retry
allowance repeatedly.

## Rechecking

Use matching checkouts of both repositories. Prepare the FormalProof4FHE
container (`scripts/container-build`), the patched backend
(`scripts/probe-hasteboots-aeneas`), and the matching Charon, Charon
driver and Aeneas release tools in `build/aeneas-release/`. This workspace
uses the 2026-07-11 release bundle with its specified Rust toolchain.
The Cargo tests run offline and require the locked dependencies locally.

```sh
scripts/check-whir-v13-service --source ../HasteBoots
python3 scripts/test-v13-service-audit.py
(cd ../HasteBoots && cargo test --locked --offline -p pcs --release --lib v13:: -- --include-ignored)
(cd ../HasteBoots && cargo test --locked --offline -p pcs --release --test v13_service -- --include-ignored --test-threads=1)
```

The [checker](../scripts/check-whir-v13-service) runs the Rust tests,
extracts the kernel and selected arithmetic with Charon and Aeneas, checks
the reviewed source adapters, builds the Lean modules and assembles the
service proof. It regenerates byte fixtures and audits the dependencies
of each listed theorem against `propext`, `Classical.choice` and
`Quot.sound`. Inspect `ServiceProof.lean` in the printed build directory.
The [Lean driver](../scripts/CheckV13Service.lean) releases editor
snapshots between groups of complete templates in the same module.
Pass `--standard-lean` to process the identical source with the regular
command-line frontend in one pass. Both modes run `ServiceAudit.lean`
in a fresh process against the newly compiled module and replay
`ServiceProof` with `leanchecker`. The checker requires one complete
dependency report for each listed declaration.
The release tests additionally exercise the ignored full-size fixtures,
including two-record replay and the completion and denial receipts.

The checker distinguishes extracted code from source checks and
mathematical interfaces. Source digests detect drift in reviewed
wrappers, including the generic `&mut S` forwarding methods used by the
lower-level service calls, public constructor calls and private source
adapters. Both measured clients pass the owned registry and streams
through the same extracted transition. The digests alone
cannot establish semantic equivalence. Transform, oracle and randomness
callbacks must satisfy their stated contracts. The full Rust dependency
graph, allocator, Rayon scheduler, compiler, runtime, timing and side
channels remain outside this theorem.

### Linked verification adapter audit

On the inspected x86-64 release profile, the linked audit builds
`registered_v13` and uses Cargo's artifact records to select the executable,
SHAKE library and Keccak archive from that build. Pass the directory
printed by the service checker so the audit can compare the linked fork
frames and scalar descriptor with the Lean-generated fixture files.

```sh
scripts/check-v13-linked-verifier --source ../HasteBoots \
  --service-fixtures "$service_build" --llvm-dis llvm-dis \
  --aeneas-backend build/aeneas-probe
```

Use an LLVM disassembler compatible with the Rust compiler's bitcode.
The audit also accepts a previously inspected disassembly through
`--keccak-archive-ir`. Its manifest identifies the executable, linked LLVM,
and the nested callback and permutation audits by SHA-256.

The callback audit checks the inspected LLVM bodies and verifies that
both submission routes must pass the retained-record guards before invoking
the verifier. The permutation audit checks the linked Keccak equations.
With `--aeneas-backend`, the audit also runs the sampler checker against
the compiled `ServiceProof.olean` and the same Keccak archive. This
composes the packed SHAKE model with the extracted typed and wire verifier adapters. These checks
use a fixed release code shape, reviewed mappings from LLVM operations
to Lean, and the service theorem's existing runtime assumptions.
