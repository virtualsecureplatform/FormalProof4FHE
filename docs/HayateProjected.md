# Projected openings in HayateBoots

The Rust example `pcs/examples/hayate_codes` has two schedules for
a single weighted opening, switching and rotation. They share one
public setup and one ideal byte oracle. The bounds here do not cover
a whole bootstrapping circuit. For the BatchFold protocols in the
main paper see [the main proof guide](HayateBoots.md).

## Security statements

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

## What an accepted Rust frame means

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

## Where to look in Lean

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
lake build FormalProof4FHE.HasteBoots.HayateSwitchXofTotal FormalProof4FHE.HasteBoots.HayateSwitchFrameReplay
python3 scripts/check-hayate-projected-source.py
python3 scripts/check-hayate-alternatives.py --paper ../HayateBoots-paper
```

The source check uses the pinned Charon toolchain from the main
source audit and an offline locked release build. It compares the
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
