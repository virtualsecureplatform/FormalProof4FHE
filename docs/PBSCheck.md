# Checking a conventional TFHE programmable bootstrap

The target is **at most $2^{-40}$ probability of a wrong Boolean output
for one PBS**. The input is a level-1 TLWE word. The operation switches
to level 0, blind rotates a test vector, extracts coefficient zero and
decrypts the resulting level-1 word. The default test vector refreshes
a bit encoded as $\pm 1/8$. A supplied table programs the output bit.
The checker can also include the signed sum and body offset of a TFHEpp
two-input Boolean gate before switching.

The [stock proof from primitive draws](#stock-parameters-without-gaussian-accumulated-noise)
certifies the unchanged 7×2 switch and 3×6 gadget under independent
uniform prefix and bootstrapping-key masks and independent error words.
For [stock NAND and XOR](#stock-nand-and-xor), a single $2^{-40}$
budget covers both gates on the same fresh input pair and sampled keys,
including each output bit and a strict $1/44$-turn phase radius. Run `scripts/pbs-check stock nand` or
`scripts/pbs-check stock xor`.
For the Python variance model and its additional tail assumptions, see
[Gaussian variance checker](#gaussian-variance-checker).

**For arbitrary fixed masks**, use **8 switching rows of 2 bits** and
**3 gadget levels of 8 bits** in the conventional subset-switch path.
With the interleaved AVX2 model, this passes the worst-case rounding
test and minimizes both evaluation-key payloads among passing
decompositions. The switching key grows by 994,456 bytes from stock.
The FFT bootstrapping key stays the same size. For a stronger output
contract, [reserve a phase radius](#require-the-output-to-be-a-valid-input-again)
and check the extracted ciphertext itself.

[`word40`](../FormalProof4FHETest/PBSProbability.lean) covers this choice
for any accepted lookup window and any trigonometric table that passes
the integer checks. It fixes arbitrary allowed secrets and masks, samples
independent ideal normal errors for the input and evaluation keys,
quantizes them and evaluates the word program with a finite-exponent
transform. The proof allows dependent CMUX digits and uses no distribution
assumption on the discarded bits. `wordHalves40` specializes this to all
four positions of a two-half table. `wordGate40` covers the ten two-input
gates below. [`discrete40`](../FormalProof4FHETest/PBSProbability.lean)
gives the same guarantee for two [finite symmetric error laws](#finite-symmetric-errors)
with kernel-checked integer weights.

**Scope.** The theorem is about the Lean program. The native checks
compare the model with the local TFHEpp code. They cannot prove that a
particular compiled binary implements the program, or that its PRNG
and normal sampler realize the ideal law. The probabilities include input and evaluation-key errors and, in
the stock proof, fresh masks. The [chain result](#arbitrary-depth-shared-key-chains) permits one
shared key throughout a fixed sequence with fresh left operands.
The probability averages over evaluation-key generation.
[Several calls](#several-calls-and-key-reuse) explains the available
batch and independent-key program bounds.
Cryptographic security needs a separate assessment.

## Quick start

Run from `Parameter-Selection/lean/FormalProof4FHE`. The standalone
checker needs Lean 4.35.0 and Std. If `lean` is absent from `PATH`,
`scripts/pbs-check` uses `build/formalproof4fhe.sif` via
`scripts/in-container`. Build it with `scripts/container-build` or copy
the matching image from `../VC-workspace/FormalProof4FHE/build/`
relative to the workspace root.

```sh
scripts/pbs-check search tfhepp 40 fresh rn45
scripts/pbs-check tail tfhepp 40 fresh rn45 8 2 3 8
```

`fresh` gives the incoming sub-Gaussian proxy $2^{-50}$ here.
`rn45` specifies transform accuracy $2^{-45}$ and conversion within
half a unit. The quick checks take these as a contract. To establish
that contract for the modeled word program using the local TFHEpp
coefficients, [prepare the proof dependencies](#run-and-export-proofs)
and run

```sh
mkdir -p build
scripts/pbs-check --tfhepp-proof search tfhepp 40 fresh rn45 > build/Verified40.lean
scripts/in-container lake env lean -s 64000 build/Verified40.lean
```

The first command that writes the file already replays it. The last
line shows how to replay the saved proof independently. Inspect the
definitions `candidate` and `modeledLibrary` and theorem `wordFailureBound`.
The file includes all 2,048 trigonometric coefficient pairs and needs
only the Lean dependencies for replay.

| TFHEpp configuration | Switch rows, bits | Gadget levels, bits | Result at $2^{-40}$ |
|---|---|---|---|
| Selected, `rn45` | 8, 2 | 3, 8 | Pass with worst-case rounding |
| Extra rows, `fft44` | 8, 2 | 4, 6 | Pass with worst-case rounding |
| Stock, `stock` | 7, 2 | 3, 6 | Pass from primitive mask and error-word laws |
| Stock, `means` | 7, 2 | 3, 6 | Pass assuming additional mean caps of 1 and 256 |
| Stock, `tail` | 7, 2 | 3, 6 | Reject at both the address and output stages |

The stock worst-case output radius exceeds $1/8$ even with exact
arithmetic. Rejection means the proof budget is insufficient. The
actual failure probability could be much smaller. The `means` result
retains [open forecast hypotheses](#additional-obligations-for-stock-parameters).

```sh
scripts/pbs-check means tfhepp 40 fresh rn45 1 256
scripts/pbs-check tail tfhepp 40 fresh rn45    # expected rejection
```

### Find the smallest passing keys

[Search](../FormalProof4FHE/TFHE/PBSSearch.lean) enumerates every valid
pair of row counts and base widths, keeping dimensions, word widths,
noise scales and the switch type fixed. The address and output tests
separate, so the two minima can be attained together. For each gadget
setting the checker recomputes the numerical allowance. The exported
`minimumKeys` theorem compares both payloads with **every** passing
decomposition under that same test. It makes no speed claim.

| Backend assumption | Selected `T K L G` | Switching bytes | FFT key bytes |
|---|---|---:|---:|
| `rn45` | `8 2 3 8` | 7,955,648 | 61,931,520 |
| `fft44` | `8 2 4 6` | 7,955,648 | 82,575,360 |
| `fft43` | `8 2 5 5` | 7,955,648 | 103,219,200 |
| `fft40` | No passing decomposition | — | — |

The stock keys occupy 6,961,192 and 61,931,520 bytes. The formula counts
$t2^{k-1}$ low TLWEs per switched coordinate and $2l$ rows of two
1024-double polynomials per low secret coefficient. It excludes temporary
buffers and serialization overhead. The native tests check the sizes
against C++ `sizeof` for all six tested configurations. The
[concrete search proofs](../FormalProof4FHETest/PBSProbability.lean) include
`Sizing.nearestSelected40` and `Sizing.lower40`. The latter establishes
the two lower bounds even when other decompositions can assume zero
input error and exact products. It keeps dimensions, noise scales, word
sizes and the subset switch fixed.

### Program a table

```sh
scripts/pbs-check --lut 10 1610612736 0 tail tfhepp 40 fresh rn45 8 2 3 8
```

`10` puts $+1/8$ in coefficients 0 through 511 and $-1/8$ in 512 through
1023. The input center $1610612736/2^{32}=3/8$ selects a negative
coefficient, so the expected bit is 0. At centers $1,3,5,7$ times
$1/8$ a table `ab` returns $a,b,\neg a,\neg b$ respectively. The second
half of the rotation grid uses $X^{1024}=-1$. A full table uses 1024
bits with coefficient zero **first**. Centers accept signed or unsigned
32-bit decimal representations.

[`checkWindow_iff`](../FormalProof4FHE/TFHE/PBSLookup.lean) proves the
513-index check covers every integer grid point $j$ with
$|2^{21}j-\mathrm{center}|<2^{29}$, including wraparound. A pass requires
the expected bit throughout that open interval. For example,
`--lut 10 536870912 1` passes, while shifting the center one unit to
`536870913` admits grid point 512 and rejects. The proof covers one
center and one Boolean output at a time.

### Stock NAND and XOR

For any fixed pair of bits, encrypt each bit once. Evaluate NAND and
XOR on those same two ciphertexts with the same evaluation key.
**The probability that either output bit is wrong or either output
phase error reaches $1/44$ turn is at most $2^{-40}$.** Each gate
alone has a $2^{-41}$ bound. Both statements include key generation.

Measure the shortest circular distance from the phase of the extracted
level-1 TLWE to the encoding of the correct output, $+2^{29}$ for
true and $-2^{29}$ for false. In integer units the maximum on success
is **97,612,893**. The first failing distance is 97,612,894 units.
The radius is about 9.1% smaller than the previous $1/40$ certificate. The
older Lean theorems remain available for replay.

```sh
mkdir -p build
scripts/pbs-check stock nand
scripts/pbs-check stock xor
scripts/pbs-check --tfhepp-proof stock nand > build/StockNand40.lean
scripts/pbs-check --tfhepp-proof stock xor > build/StockXor40.lean
scripts/in-container lake env lean -s 64000 build/StockXor40.lean
```

The two `--tfhepp-proof` commands each export the joint result and
an individual result for the named gate. `--certificate` checks both
arithmetic budgets. `--proof` leaves the validated FFT table as a parameter.

Use [the conventional binary subset configuration](#profiles-and-native-checks).
The switch has 7 rows of 2 bits and the gadget has 3 levels of 6 bits.
[`Gates.prepare`](../FormalProof4FHE/TFHE/PBSGateKey.lean) builds the
16-bit subset switching table and the packed FFT bootstrapping key. The
TRGSW diagonal is present before the forward transform. The switching
digits are stored most significant first. `Gates.row_order` verifies the
six physical FFT rows are visited in order, three mask rows followed by
three body rows. The payloads are 6,961,192 and 61,931,520 bytes.

In [`Gates.jointNandXor40`](../FormalProof4FHE/TFHE/PBSTightGates.lean),
`Gates.encrypt` constructs two 1,025-word inputs. Both calls to
`Gates.evaluate` use the same prepared tables and ciphertexts. The
evaluator takes the transform constants, gate, evaluation key and
two ciphertexts. It has no secret-key or error-sample argument.
`Native.combine` adds the signed inputs modulo $2^{32}$ and adds the
offset only to the body. The program switches the result, blind rotates
the positive table and extracts a new level-1 ciphertext.
`Gates.evaluate_eq` proves word-for-word agreement with `Native.process`,
which constructs the key rows inline. `Gates.outputPhase` decrypts the
result to a 32-bit word. The proof covers all four plaintext pairs
separately, including wraparound at the XOR centers.

| Gate | Word combination with body offset | Truth values for 00, 01, 10, 11 | Input proxy in turns² |
|---|---|---|---|
| `nand` | $-x-y+2^{29}$ | 1, 1, 1, 0 | $2^{-49}$ |
| `xor` | $2x+2y+2\cdot 2^{29}$ | 0, 1, 1, 0 | $2^{-47}$ |

#### Primitive draws and exported results

The [sampled experiment](../FormalProof4FHE/TFHE/PBSStockGates.lean)
specifies the following independent draws, with one shared secret prefix.

* Draw 630 uniform bits for the low secret. Copy them into the high
  secret and append 394 uniform elements of $\{-1,0,1\}$.
* Draw two independent uniform 1,024-word level-1 input masks,
  $394\cdot7\cdot2\cdot630$ uniform 16-bit switching mask words and
  $630\cdot6\cdot1024$ uniform 32-bit bootstrapping-key mask words.
* [Draw the two input errors separately](../FormalProof4FHE/TFHE/PBSGateLaw.lean).
  Use the same 32-bit law for these and the 3,870,720 bootstrapping-key
  error coefficients. Draw all 5,516 switching candidates with the
  16-bit law. All error draws are independent of one another, the masks
  and the secret. For each signed, quantized error $E$ in turns,
  [`ErrorLaw`](../FormalProof4FHE/TFHE/PBSGaussian.lean) requires
  $\mathbb E[\exp(tE)]\le \exp(t^2\sigma^2/2)$ for every real $t$.
  The scales are $2^{-25}$ at level 1 and
  $853272570516939/2^{63}$ at level 0. The proof derives the combined
  error law after quantization and the identity of the actual input body.

| Exported result | What it covers |
|---|---|
| `ciphertextProgram` | Equality of the selected gate result to evaluation with the prepared key and two encrypted operands |
| `stockNandXorBound` | Both gates together at $2^{-40}$ with ideal centered normal primitive errors truncated to words. With `--tfhepp-proof` only the two bits remain as arguments. |
| `nandXorBound` | Both gates together with any certified primitive error laws |
| `finiteNandXorBound` | Both gates with `--masses FILE` |
| `stockFailureBound` | The selected gate alone at $2^{-41}$ with the ideal primitive laws |
| `outputBound` | The selected gate at $2^{-41}$ with radius $1/44$ for any certified pair of primitive error laws |
| `finiteStockFailureBound` | With `--masses FILE`, the two [checked finite laws](#finite-symmetric-errors) |
| `failureBound` | A $2^{-40}$ bound with radius $1/29$ turn for any fixed admissible secret, both input suffix masks, the second prefix and all switching masks |

The fixed-secret theorem only needs the first input prefix and all
bootstrapping-key masks to be fresh and uniform, independently of
the two input errors and the evaluation-key error tables. The
$1/29$ bound covers all secrets, including unusually dense ones.
The per-gate proof works for every gate in the [gate list](#combine-two-fresh-inputs).
`Gates.jointOutput41` covers each gate separately.
`Gates.jointNandXor40` uses the same draw for both calls, including
both encryptions and the complete evaluation key. The
[program definitions](../FormalProof4FHE/TFHE/PBSGateCipher.lean)
include the earlier $1/32$ bounds. The $1/40$ theorems remain available in `PBSTightGates`.

The single-stage result uses two independently encrypted operands.
The [two-stage theorem](#two-consecutive-stock-gates) covers a specific
feedback pattern. The [chain theorem](#arbitrary-depth-shared-key-chains)
extends this pattern to any finite depth. These results require fixed plaintexts.

#### Checking a fixed secret

Run `scripts/pbs-check stock-key LOW HIGH D` with the **exact nonzero
counts**. LOW counts ones in the 630-bit prefix. HIGH counts nonzero
coefficients in all 1024 positions, including the same prefix. Both
signs of a nonzero ternary coefficient count as one. The checker
requires $0\le L\le630$ and $L\le H\le L+394$.

```sh
scripts/pbs-check stock-key 315 578 51
scripts/pbs-check --tfhepp-proof stock-key 315 578 51 > build/Key51.lean
scripts/in-container lake env lean -s 64000 build/Key51.lean
```

For this example the maximum distance is 84,215,045 word units.
Denominator 52 fails the current budget. A rejection only means the
requested bound was not certified. Replace the counts and denominator
with the ones you want to check. The counts are visible in the command
and certificate. Keep them local if they are sensitive.

The certificate's `failureBound` instantiates [`Gates.keyPair40`](../FormalProof4FHE/TFHE/PBSTightGates.lean).
It requires proofs of `lowWeight s.key = LOW` and `highWeight s = HIGH` for
the actual setup. The checker does not read or validate a key file.
Both gates use the same ciphertexts and evaluation key. For any such
secret, either a wrong bit or a distance reaching $1/D$ on either output
has probability at most $2^{-40}$. No secret sampling law is used. The
first prefix, ring masks, and primitive errors still have the fixed-secret
requirements above. The proof averages over evaluation-key generation.

#### Where the radius comes from

The [gate mask proof](../FormalProof4FHE/TFHE/PBSGateMask.lean)
does not assume that the combined mask is uniform. XOR produces even
words. Translating coordinate $i$ of the first mask by $32768 b_i$
for XOR or $-65536 b_i$ for NAND adds $2^{16}b_i$ to the combined
mask. The discarded five-bit field after switching moves by $b_i$
modulo 32. These translations are permutations for every vector $b$,
so the discarded fields are jointly uniform.

**Exact secret weights.** Let $L$ and $H$ bound the number of nonzero
low and high coefficients. [Lean counts](../FormalProof4FHE/TFHE/PBSExactWeights.lean)
keys with $j$ zeros using the coefficient of $X^j$ in
$P_m=(1+X)^{630}(2+X)^m$. Take $m=0$ for the binary prefix and
$m=394$ for the whole key. Differentiating gives

$$
(2+3X+X^2)P'_m=((1260+m)+(630+m)X)P_m.
$$

This gives a linear recurrence for the integer counts. The checker sums
the first 221 and 330 coefficients respectively and compares to the full
key counts $2^{630}$ and $2^{630}3^{394}$. Thus the probability of
exceeding $L=409$ or $H=694$ is at most $2^{-45}$ for each weight.
These are exact marginal counts. Their union bound allows the shared
prefix. For arbitrary fixed keys use $L=630$, $H=1024$.

**Squared gadget digits.** The [mask row proof](../FormalProof4FHE/TFHE/PBSMaskEnergy.lean)
fixes all error words. After a live update, translations of the fresh
mask allow stepping a selected six-bit digit through all 64 values,
independently in each coordinate. A perturbation of at most 34 word
units can change a digit by one step modulo 64. The signed magnitude
in bin $k$ is therefore bounded by $a_k=\min(32,|k-32|+1)$, including
wraparound. Lean sums a cubic upper bound for $\exp(a_k^2/1024)$
and verifies a mean of at most $\exp(0.433)$.

**Body translations.** The [body proof](../FormalProof4FHE/TFHE/PBSBodyEnergy.lean)
works with the same primitive draws. With errors fixed, translating a
row mask by $u$ moves the row body by the negacyclic product $s u$,
where $s$ is the high secret. For any nonzero admissible $s$, at least
one coefficient has magnitude one. The [image lemma](../FormalProof4FHE/TFHE/PBSMaskImage.lean)
then realizes every even polynomial modulo $2^{32}$. The previous
digit product and rotation difference can realize multiples of 128,
so the body difference can realize multiples of 256. The smallest
digit step is 16,384, divisible by 256. The same six-bit argument
therefore applies separately to both components, including the
34-unit perturbation. It requires no independence between them.

For either component, a row sum of squares above 512,000 costs at most
$\exp(1024\cdot0.433-500)\le 2^{-78}$ after a live update.
The initial mask is zero. The initial body difference is zero or
$\pm 2^{30}$ modulo $2^{32}$, so its digits have magnitude at most 16.
Idle rounds preserve the previous state. Resampling each possible last
live block gives $3\cdot630^2\cdot 2^{-78}\le 2^{-55}$ per component.
A union bound costs $2^{-54}$ for the two components together. Outside
this event the [total energy](../FormalProof4FHE/TFHE/PBSDigitEnergy.lean)
of all six signed rows per round is at most

$$
E=630\cdot6\cdot512000=1{,}935{,}360{,}000.
$$

For the all-zero secret the body translation argument is unavailable.
The checker instead uses the existing deterministic body bound of
$1024\cdot32^2$ per row, giving $E=2{,}949{,}488{,}640$ and $L=H=0$.
Both the sampled and arbitrary-secret certificates verify this branch
separately. The exact-weight checker selects it when $H=0$.

The row weights depend on earlier errors. For the other averaging order,
fix the masks and let $S_k$ be the first $k$ weighted errors and $Q_k$
their sum of squared weights. The [predictable sum proof](../FormalProof4FHE/TFHE/PBSPredictableEnergy.lean)
integrates one primitive draw at a time to prove

$$
\mathbb E\left[\exp\left(t S_k-\tfrac12\sigma^2t^2 Q_k\right)\right]\le 1.
$$

This bounds the joint event of a large error and $Q_k\le E$. Conditioning
the error law on passing the energy check would require extra justification.

**Output budget.** The [signed projection bound](#how-the-rounding-tails-are-derived)
contributes $R$ below. The [FFT proof](../FormalProof4FHE/TFHE/PBSStock.lean)
allows zero key-generation error and 17 word units per CMUX component.
The [phase projection](../FormalProof4FHE/TFHE/PBSKeyWeights.lean)
uses at most $H+1$ components per round. With $V=E\cdot2^{-50}$ and
$c=693147181/10^9\ge\log 2$, the [exact rational tests](../FormalProof4FHE/TFHE/PBSGateCheck.lean)
verify the squared form of

$$
R=\frac{LH\cdot444/10^6+32}{16384}+\frac{8192L}{2^{32}},
\qquad
R+\frac{630\cdot17(H+1)}{2^{32}}+\sqrt{2V\cdot45c}\ \le\ \frac1d.
$$

| Secret | Projection $R$ | FFT | Row tail | Total upper estimate | Strict radius |
|---|---:|---:|---:|---:|---:|
| Sampled, $L=409$, $H=694$ | 0.010426 | 0.001734 | 0.010356 | 0.022514 | $1/44$ |
| Arbitrary, $L=630$, $H=1024$ | 0.020638 | 0.002556 | 0.010356 | 0.033549 | $1/29$ |
| Fixed, $L=315$, $H=578$ | 0.007488 | 0.001444 | 0.010356 | 0.019288 | $1/51$ |
| Fixed, $L=330$, $H=600$ | 0.007949 | 0.001499 | 0.010356 | 0.019803 | $1/50$ |
| Zero secret | 0.001954 | 0.000003 | 0.012784 | 0.014740 | $1/67$ |

Decimals round up independently. The [joint proof](../FormalProof4FHE/TFHE/PBSTightGates.lean)
also checks the address. Its deterministic allowance is $163/2048$ turn.
The remaining space up to $1/8$ absorbs the gate input error and
$394\cdot7$ switching errors with proxy equal to the gate input proxy
plus $2758\,(853272570516939/2^{63})^2$.

| Event per gate | Probability budget |
|---|---:|
| Either secret weight exceeds its cutoff | $2^{-44}$ |
| Any mask or body row exceeds its energy limit | $2^{-44}$ |
| Switched mask exceeds the sum limit of 8,192 | $2^{-43}$ |
| Signed gadget projection reaches $R$ | $2^{-43}$ |
| Input and switching errors spoil the address | $2^{-44}$ |
| Weighted bootstrapping errors spoil the output within the energy limit | $2^{-44}$ |
| **Total per gate** | **$2^{-41}$** |

The union for NAND and XOR costs at most $2^{-40}$. No independence
between the events or accumulated noise law is required.

### Two consecutive stock gates

[Renew.circuit40](../FormalProof4FHE/TFHE/PBSRenewCipher.lean) proves
a single $2^{-40}$ bound for the whole circuit
$u=f(a,b)$ followed by $v=g(c,u)$, where each gate may be NAND or
XOR. The bad event is a wrong decryption or a circular phase error
reaching $1/44$ turn on **either** output. The second evaluator consumes
the first extracted TLWE unchanged. The secret and transform are common.
The three plaintext bits and the two gates are fixed before sampling.
Each input encryption has fresh masks and an independent primitive
error. Each stage has its own independently generated evaluation key
conditional on the secret.

The [product experiment](../FormalProof4FHE/TFHE/PBSRenewChain.lean)
resamples switching masks, switching errors, ring masks and ring errors
for the second step. The auxiliary setup contributes only masks.
[Renew.single_law](../FormalProof4FHE/TFHE/PBSRenewInput.lean) integrates
out the unused input draw. The second right operand carries the actual
previous phase error. No primitive error is added to that operand.

To specialize to the local table, build
`scripts/in-container lake build FormalProof4FHE.TFHE.PBSRenewCipher`.
In the output of `scripts/pbs-check --tfhepp-proof stock xor`, replace
the first import with `import FormalProof4FHE.TFHE.PBSRenewCipher` and
append the following example. The gate argument order is outer, then inner.

```lean
theorem nandThenXor (a b c : Bool) :
    (Gates.Renew.chainLaw (.normal stock)).real
      {v | Gates.Renew.circuitBad coefficients .xorGate a b .nand c v} ≤ 1/2^40 :=
  Gates.Renew.circuit40 coefficients .xorGate a b .nand c _
```

#### Signed modulus switching

[Renew.signed_tail](../FormalProof4FHE/TFHE/PBSSignedRenewal.lean)
uses the fresh **left** prefix to make the discarded five-bit fields
jointly uniform with an arbitrary fixed right mask. For secret bit $s_i$
and five-bit residual $r_i$ the signed sum is
$S=\sum_i(2s_i-1)r_i/32$. A quadratic exponential majorant on
$[-1/2,1/2]$ and a finite sum over the 32 cells give a log moment
bound of $7/100$ per coordinate for either sign. This includes the
half-unit bias of the asymmetric residual range. Hence
$\Pr[|S|\ge77]\le2^{-44}$. The mask contribution is bounded by
$1232/65536$ turn on success, down from $4096/65536$. Truncating
the correction and rounding the body cost another $16.5/65536$.

The [address test](../FormalProof4FHE/TFHE/PBSRenewStep.lean) reserves
$1/21$ turn for an already present **combined** displacement, in addition
to the fresh input and switching errors. The deterministic allowance is

$$
\operatorname{switchRadius}+\frac{1232+16.5}{65536}+\frac1{21}.
$$

The worst coefficient on the previous output is two, so
$2/44<1/21$. Two previous outputs would satisfy the displacement
inequality for NAND, but the proof still needs a fresh left prefix.
For XOR, $4/44>1/21$. A gate with two dependent incoming ciphertexts
is outside this contract.

For fixed low and high weights at most 409 and 694 respectively, the
step bound is $7/2^{44}$, including the zero-secret fallback. The two
steps cost at most $14/2^{44}$ in total. The sampled-secret exception
costs $1/2^{44}$ once, giving $15/2^{44}<2^{-40}$. No Gaussian law
for the accumulated error or independence of the two successes is used.

#### Shared evaluation keys

[Renew.Shared.circuit40](../FormalProof4FHE/TFHE/PBSRenewCircuit.lean)
covers $u=f(a,b)$ followed by $v=g(c,u)$ with **one prepared evaluation
key**. The second gate takes the extracted ciphertext unchanged. The
three input encryptions have independent uniform masks and primitive
errors as in the stock experiment. A single $2^{-40}$ budget covers
either wrong bit or either radius violation.

| Evaluation keys | First radius | Second radius |
|---|---|---|
| Independent under the common secret | $<1/44$ | $<1/44$ |
| Same switch and rotation tables | $<1/44$ | $<1/42$ |

Both choices of NAND and XOR are supported in both positions. In general,
the second gate must have equal left and right coefficients. For the
shared case use the table specialization above with the module
`FormalProof4FHE.TFHE.PBSRenewCircuit` and the following theorem.

```lean
theorem nandThenXor (a b c : Bool) :
    (Gates.Renew.Shared.circuitLaw (.normal stock)).real
      {v | Gates.Renew.Shared.circuitBad coefficients .xorGate a b .nand c v} ≤ 1/2^40 :=
  Gates.Renew.Shared.circuit40 coefficients .xorGate a b _ .nand c (by decide)
```

The proof handles two sources of dependence on the first output.

1. [Mask translation](../FormalProof4FHE/TFHE/PBSRenewShared.lean).
   Add the feedback mask to the fresh mask of $c$ before multiplying
   by the gate coefficient. This is a permutation even for XOR, since
   it requires no division by two. Exchanging the two fresh input draws
   after translation preserves the full joint law point by point.
   The switching and rotation masks and error words stay in place.
2. [Initial rotation](../FormalProof4FHE/TFHE/PBSRenewGrid.lean).
   For an incoming radius below $1/42$, the displacement has magnitude at most
   $2\cdot102{,}261{,}126$ word units. The switched mask is unchanged.
   Accounting for both narrowing operations, wraparound and the signed
   correction, the initial rotation agrees with one obtained using
   $k\cdot2^{21}$ for some $-98\le k\le98$. All subsequent accumulator
   words then agree exactly. The choice of $k$ may depend on the key.

The [per-offset proof](../FormalProof4FHE/TFHE/PBSRenewWide.lean)
uses a fourth-degree exponential majorant to bound each signed log moment
by $59/1000$. This permits a signed threshold of 75, a projection exponent reserve of 38
and 51-bit row tests. The [union bound](../FormalProof4FHE/TFHE/PBSRenewPair.lean)
over all 197 offsets gives a joint cost, including the secret exception,
of $2^{-44}+7/2^{44}+197\cdot15/2^{54} < 2^{-40}$.

The second radius gives an inclusive maximum of 102,261,126 word
units. `Shared.carry42` proves that even twice the residual fits the
$1/21$ displacement allowance of `Renew.step`.

### Arbitrary-depth shared-key chains

[Shared.depth41](../FormalProof4FHE/TFHE/PBSRenewStock.lean) covers a
chain of any finite depth $D\ge1$. The first gate takes two fresh
encryptions. Each later gate takes a fresh left encryption and the
previous output unchanged on the right. NAND and XOR can be mixed in
any fixed order. All evaluations use **the same noisy key**.

Success means that **every** output decrypts to its intended bit and
has circular phase distance strictly below $1/42$ turn, or at most
102,261,126 word units. The radius stays constant with depth. The
joint failure probability grows with the number of gates. In particular,
`Shared.stock_depth` and `Shared.depth41` give

$$
\Pr[\text{any failure}] \le
2^{-41} + (D-1)\frac{197\cdot15}{2^{54}}
\le D\,2^{-41}.
$$

The initial term pays once for the sampled secret and first gate.
[Shared.renewal](../FormalProof4FHE/TFHE/PBSRenewDepth.lean) bounds
the joint event that the incoming ciphertext meets the contract and the
next one fails. This bound averages over key generation. It does not
bound failure conditioned on every particular key or prior success.
The incoming ciphertext may be any function of the original draw.
[Shared.splitLaw](../FormalProof4FHE/TFHE/PBSRenewHistory.lean) separates
the latest fresh encryption from earlier draws. Fixing those earlier
fresh inputs leaves the incoming ciphertext as a function of the
original draw, so the induction can apply the same estimate at every
depth. No Gaussian assumption on accumulated noise is needed.

The fresh input requires a full independent mask, including the suffix.
For a fixed suffix, `Renew.reused_conditional` still needs a transfer
bound. A gate with two feedback operands, or a gate or plaintext chosen
adaptively after observing the key, is outside the chain theorem.

To check a concrete transform table, use the specialization procedure
above with `FormalProof4FHE.TFHE.PBSRenewStock` and append

```lean
open Gates.Renew.Shared
theorem nandChain (a b : Bool) (ls : List Link) :
    (stockLaw (.normal stock) ls.length).real
      (Set.ofPred (failure coefficients .nand a b ls)) ≤ ((ls.length : ℝ) + 1)/2^41 :=
  depth41 coefficients .nand a b _ ls
```

The list contains the $D-1$ subsequent gates, outermost first. For
example, `[⟨.nand,false,by decide⟩,⟨.xorGate,true,by decide⟩]` applies
XOR with a fresh encryption of true and then NAND with a fresh
encryption of false.

### Conventional NAND circuits with arbitrary wiring

[History.Circuit.execute](../FormalProof4FHE/TFHE/PBSHistoryCircuit.lean)
evaluates a fixed list of NAND instructions using one prepared evaluation key.
The last instruction is at the head. Each pair reads two registers, which
may coincide, and pushes the result at register zero. All older wires remain
available. For instance, `[(0,0),(0,1)]` computes $y=\mathrm{NAND}(a,b)$
and then $\mathrm{NAND}(y,y)$. `eval_tree` proves agreement with the
tree semantics even for shared ancestors. A gate is charged once regardless
of its fan-out.

[History.Circuit.stockLaw](../FormalProof4FHE/TFHE/PBSHistoryStock.lean)
draws one binary and ternary secret, one mask and error per primary input,
and one pair of mask tables with one primitive row-error tape for the
entire circuit. Inputs use the ring error law. Evaluation consumes no
other samples. The Stockham table, circuit, and plaintext bits are fixed
before sampling. The failure event covers every register, including
the original inputs. Success implies correct decoding and a strict
$1/42$-turn radius throughout.

**The general result has an open remainder.** For $G\ge 1$ instructions
and at most $2G$ primary inputs,
[History.Circuit.stock_bound](../FormalProof4FHE/TFHE/PBSHistoryFinal.lean)
proves

$$
\Pr[\mathrm{failed}]\le G\frac{2973}{2^{53}}+\Pr[\mathrm{remaining}].
$$

The input count covers a circuit with unused primary inputs removed.
`circuit_bound` retains the input count explicitly for larger input sets.
`sufficient40` isolates the missing estimate
$\Pr[\mathrm{remaining}]\le G\,5219/2^{53}$.
The proof of `layer40` closes the bound for an arbitrary first layer
including repeated reads of any primary input.

#### What is charged

* Secret weight and the absence of a unit high-secret coefficient cost
  at most $2^{-44}+2^{-630}$ once. Each primary input costs $2^{-80}$.
* For [a gate passing the mask tests](../FormalProof4FHE/TFHE/PBSHistoryRenew.lean),
  signed switching and gadget rounding cost $2557/2^{54}$. The adaptive
  row tails cost $1182/2^{53}$ in total. These are joint event bounds.
  The proofs do not condition on passing the tests or on earlier success.
* An [inactive first-layer query](../FormalProof4FHE/TFHE/PBSHistoryLeaf.lean)
  costs at most $2^{-80}$ per gate. Translating eight suffix coordinates
  of one original mask works even if both operands use it.

If the parent lands in the NAND window, only 511 cells contribute
to the gadget bound. A translation of the current query that preserves
both operand histories suffices. No child translation is required there.
Outside the window, the switching-error bound uses a translation at
each non-leaf operand root. If the signed statistic has magnitude below
51, this branch can dispense with the parent translation.
The newer root's translation also preserves the older subtree.
A repeated register requires just one operand translation.
[History.peel](../FormalProof4FHE/TFHE/PBSHistoryMask.lean) preserves
the other subtree's full trace, and
[History.joint_test](../FormalProof4FHE/TFHE/PBSHistoryPath.lean)
bounds a nonnegative indicator using reference outputs with at most
$2048^2$ possible pairs of rotation cells. Those outputs use the same
ring masks and ring errors. No independence of intermediate polynomial
coefficients or of the two subtrees is assumed.

[History.ks_bound and moderate](../FormalProof4FHE/TFHE/PBSHistoryKS.lean)
give costs $2^{-46}$ and $2^{-48}$ for the two switching thresholds.
[History.br_bound](../FormalProof4FHE/TFHE/PBSHistoryBR.lean) charges
$511/2^{52}$ for blind rotation. None of these costs grows with the
number of earlier gates.

#### Checking a numbered NAND circuit

Run these commands in the Lean project directory.

```sh
scripts/pbs-check stock-circuit 84 joint 2 0,1 0,2 1,2 3,4
scripts/pbs-check stock-circuit 86 per-gate 1 0,0 1,1 1,0 2,3
scripts/pbs-check stock-chain self 5323
scripts/pbs-check stock-chain adjacent 5297 76 joint
```

The circuit syntax takes a radius denominator (42 through 86), a
budget mode, a positive input count $N$ and a nonempty sequence of
operand pairs in **execution order**. Inputs are numbered $0$ through
$N-1$. Gate $k$, counting from zero, writes wire $N+k$. The two operands
may coincide. Forward references and out-of-range wires are rejected.
In the first example wires 2, 3 and 4 are the three intermediate
NANDs of XOR. Wire 5 is their final result.

* `joint` asks for failure probability at most $2^{-40}$ over **all**
  gate outputs. `per-gate` asks for a joint upper bound of $G/2^{40}$
  for $G$ gates. Both include faults at unused gates. Neither conditions
  on an observed key or a sequence of successful gates.
* The chain forms use the specialized linked proof. Omitting the last
  two arguments selects `84 per-gate`. The per-gate form checks
  $G/2^{41}$ through 5,324 gates at denominators up to 83, through
  5,323 at 84 and through 5,320 at 85. Other per-gate requests use
  $G/2^{40}$. At $1/84$ the checker covers [5,326 gates](#a-single-weighted-count-of-stalls). For
  `76 joint`, 5,297 gates
  fit in $2^{-40}$ for the entire chain. The input
  limit of 5,517 reflects the range of the counting formula.
  `self` starts with one input and
  applies NAND to two copies of the most recent ciphertext. `adjacent`
  starts with two inputs and always consumes the two newest registers.
* A failure means either wrong decoded logic or an error outside the
  strict radius. [**Program.equivalent**](../FormalProof4FHE/TFHE/PBSProgramWord.lean)
  relates this event on the numbered wires to the internal evaluator.
  [**Program.correct**](../FormalProof4FHE/TFHE/PBSProgramIndex.lean)
  proves the wire translation for an arbitrary binary operation.
* [**Fringe.verify**](../FormalProof4FHE/TFHE/PBSFringeCheck.lean)
  proves that acceptance implies the requested bound. Lean checks the
  wire list, the rational estimate and the integer probability charge.
  The [whole-program check](../FormalProof4FHE/TFHE/PBSFringeBound.lean)
  accepts every valid list of up to
  [2,539 gates](#summing-the-charges-for-groups-of-requests) at `84 per-gate`,
  2,538 at `85 per-gate` or 2,530 at `86 per-gate`.
  It tries the raw count first. A
  [linked list](#charging-the-observed-number-of-eliminations) also gets the
  chain estimate, including in the numbered format. The
  [branching check](../FormalProof4FHE/TFHE/PBSAcceptBranch.lean)
  identifies the last instruction that does not read the
  preceding result. This gives the [prefix length](#branching-prefixes-and-linked-continuations)
  without an extra command argument. For example, 2,048 arbitrary
  gates followed by 3,271 linked gates fit at `84 per-gate`. If
  the initial checks fail, Lean also looks for linked gates after
  caching equal operand pairs in either order. The
  [preservation proof](../FormalProof4FHE/TFHE/PBSFringeBound.lean)
  keeps every previous positive verdict, including the depth-twelve
  test at `86 per-gate`, duplicate removal and compact ancestor tests.
  The numerical limits in the sections below describe individual
  sufficient tests.
* The XOR example passes `84 joint`. [**Compensated.xor84**](../FormalProof4FHE/TFHE/PBSCompensatedGates.lean)
  also proves the Boolean function computed on wire 5. The checker
  rejects `85 joint` for this graph. Rejection means that the available
  proof did not certify the budget. It gives no lower bound on errors.

Use `--proof` to export the checked Lean file, or `--tfhepp-proof` to
also extract and certify the local SPQLIOS-Intl transform table.

```sh
scripts/pbs-check --tfhepp-proof stock-circuit 84 joint 2 0,1 0,2 1,2 3,4 > Xor.lean
scripts/in-container lake env lean -s 64000 Xor.lean
```

The wrapper reports success or emits a theorem only after Lean checks
the candidate. The raw native executable emits **candidates** for
`--proof` and `--table-proof`. The general theorem quantifies over
`RowLaws stock`. Checking the table discharges the twiddle parameter.
The actual C++ random source, error sampler and compiled execution are
outside this proof.

#### Shared-key NAND certificates through 1/86 turn

Each bound includes every decoded output and its strict noise radius.
The bits and wiring are fixed before drawing primitive inputs and one
common key. The total number $G$ counts distinct NANDs in the arbitrary
case and instructions in the linked case. A linked gate uses the
immediately preceding result at least once.

| Wiring | Maximum $G$ | Strict radius in turns | Joint upper bound |
|---|---:|---:|---:|
| Arbitrary, depth at most twelve | Any | $1/86$, $1/85$, $1/84$ | $G/2^{40}$, $G/2^{41}$, $G/2^{42}$ respectively |
| Arbitrary | 2,285, 2,296, 2,297, 2,298 respectively | $1/86$, $1/85$, $1/84$, $1/83$ | $G/2^{40}$ |
| Arbitrary | 2,254, 2,253, 2,251, 1,974 respectively | $1/76$ through $1/79$ | $2^{-40}$ |
| Arbitrary | 598, 189, 62, 21, 7, 2, 1 respectively | $1/80$ through $1/86$ | $2^{-40}$ |
| Linked | 5,161, 5,174, 5,176 respectively | $1/86$, $1/85$, $1/84$ | $G/2^{40}$ |
| Linked | 5,164, 5,170, 5,172 respectively | $1/85$, $1/84$, $1/81$ | $G/2^{41}$ |
| Linked | 5,117, 5,115, 5,107, 1,974 respectively | $1/76$ through $1/79$ | $2^{-40}$ |

See the [combined bounds](../FormalProof4FHE/TFHE/PBSEstimateTable.lean),
[gate-count budgets](../FormalProof4FHE/TFHE/PBSCompensatedSuite.lean)
and [fixed budgets](../FormalProof4FHE/TFHE/PBSCompensatedExamples.lean).
[**Compensated.xor84** and **Compensated.adder83**](../FormalProof4FHE/TFHE/PBSCompensatedGates.lean)
also certify Boolean XOR on four NANDs and integer addition on 18 NANDs
under one $2^{-40}$ budget.

At $1/86$ the inclusive word error limit is 49,941,480.
[**Compensated.each1356**](../FormalProof4FHE/TFHE/PBSCompensatedScope.lean)
permits arbitrary total length $L$ and budget $L/2^{40}$ if each gate
and its ancestors use at most 1,356 distinct NANDs. The [joint event of
accurate operands and a failing output](../FormalProof4FHE/TFHE/PBSCompensatedChosen.lean)
at one specified gate costs at most $925/2^{50}$ with that ancestry, or
$2^{-40}$ through position 5,102 in linked wiring. These statements
average over the primitive draws. Conditioning on a key or on all
previous outputs being correct would be a different claim.

##### Paying for rounding with the actual digit energy

Let $E$ be the sum of squares of the six gadget digit polynomials
of the current rotation difference, including both mask and body.
The earlier argument used the worst possible $E$ in every round.

1. For a uniform word $x$ let $Y=(x-2^{31})^2/2^{62}$. The
   [fourth moment calculation](../FormalProof4FHE/TFHE/PBSCompensatedFourth.lean)
   gives $\mathbb E Y^2\le0.200001$. Using
   $e^v\le1+v+0.59v^2$ for $0\le v\le0.4$ gives
   $\mathbb E\exp(0.4Y)\le\exp(0.1417)$.
   The [block limit](../FormalProof4FHE/TFHE/PBSCompensatedBlock.lean)
   for 6,144 translated uniform mask words is $2336\cdot2^{62}$,
   with exceptional probability at most $2^{-92}$. The change of
   variables acts on the entire mask space. The exceptional part
   contributes at most $2^{42}2^{-92}=2^{-50}$ per exponential test.
2. On an admitted block the integer magnitude $m$ of a CMUX mask
   error satisfies
   [**Compensated.bound**](../FormalProof4FHE/TFHE/PBSCompensatedLimit.lean)
   $m\le\lfloor119/40+E/931000\rfloor$.
   Parseval bounds the square of the real error before rounding by
   $10E/931000$. The step to integers uses $(m-5)(m-6)\ge0$ and the
   allowance of half a unit. Two admissible errors can differ by
   twice the displayed bound.
3. Put $S=E-2113200$. For any fixed prior live accumulator, averaging
   the next block yields
   [**Compensated.after**](../FormalProof4FHE/TFHE/PBSCompensatedEnergy.lean)
   $\mathbb E\exp(S/147456)\le1$ for the resulting digits at
   any prescribed round. Jensen's inequality combines the six
   polynomial estimates. The first LUT has $S\le0$.
4. The [backward exponential test](../FormalProof4FHE/TFHE/PBSCompensatedTest.lean)
   carries an extra $hS$ in its exponent, with
   $0\le h\le1/(384\cdot147456)$. For the same mask block the
   [combined test](../FormalProof4FHE/TFHE/PBSCompensatedRate.lean)
   spends a fraction $\lambda\le383/384$ on the signed projection
   and $1-\lambda$ on this energy term. Convexity applies to the two
   normalized exponentials pointwise. The proof keeps the dependence
   of current rounding on the previous accumulator and the common
   mask words. The constant $119/40+2113200/931000$ enters the
   exponential estimate. It gives no deterministic five-unit cap.

The [rational prices](../FormalProof4FHE/TFHE/PBSCompensatedTable.lean)
are kernel checked. The common table exception and the terminal
arithmetic allowance $8190+3200H$ at high-secret weight $H$ stay
unchanged. For an arbitrary fixed $G$-gate circuit, applying
[**Margin.general**](../FormalProof4FHE/TFHE/PBSMarginBill.lean)
at $1/86$ gives

$$
2^{-896}+2^{-630}+G\,2^{-79}
+\Pr(\mathrm{Signed.interrupted})
+G(2^{-66}+58485/2^{56}).
$$

The history term remains open outside certified classes.
The separate [uniform-frame estimates](../FormalProof4FHE/TFHE/PBSCompensatedRef.lean)
at $1/42,1/44,1/46,1/48$ give $2^{-213},2^{-207},2^{-188},2^{-171}$.
They apply to one or two frame indices averaged by counting, with
shared key and active-key and accuracy guards. They yield
[rank-free bounds for four self-NANDs](../FormalProof4FHE/TFHE/PBSCompensatedFour.lean)
of $2^{-43}$ and $2^{-41}$ at $1/42$ and $1/44$, and for
[two two-gate arms and a join](../FormalProof4FHE/TFHE/PBSCompensatedFive.lean)
of $2^{-61},2^{-59},2^{-53},2^{-48}$ at the four radii. The latter
uses two separate primary draws. The [all-length overflow tests](../FormalProof4FHE/TFHE/PBSCompensatedChains.lean)
now allow clipping levels $2^{172},2^{166},2^{147},2^{130}$ at the
same radii. Bounding that overflow still requires proof.

#### Tighter shared-key NAND bounds through 1/82 turn

Each row bounds the probability of **any** wrong decoded bit or
strict-radius violation. All gates share the key and its row errors.
Here $G$ counts distinct requests for arbitrary wiring, and instructions
for linked wiring. In linked wiring each new gate consumes the previous
result, possibly twice. The inputs, bits and wiring are fixed before
sampling.

| Wiring | Maximum $G$ | Strict radius | Joint probability at most |
|---|---:|---:|---:|
| Arbitrary | 1,356 | $1/82$ | $G/2^{40}$ |
| Arbitrary | 1,356 | $1/81$ | $G/2^{42}$ |
| Arbitrary | 1,356 | $1/76$ | $G/2^{50}$ |
| Arbitrary | 1,356 | $1/76$ | $2^{-40}$ |
| Arbitrary | 540, 158, 48, 15, 5 respectively | $1/77$ through $1/81$ | $2^{-40}$ |
| Linked | 5,171 | $1/82$ | $G/2^{40}$ |
| Linked | 5,168 | $1/81$ | $G/2^{41}$ |
| Linked | 5,175 | $1/81$ | $G/2^{40}$ |
| Linked | 5,176 | $1/80$ | $G/2^{40}$ |
| Linked | 5,117, 5,116, 5,109 respectively | $1/73$ through $1/75$ | $2^{-40}$ |

Lean proves the [bounds proportional to gate count](../FormalProof4FHE/TFHE/PBSMarginSuite.lean)
and [fixed budgets](../FormalProof4FHE/TFHE/PBSMarginExamples.lean)
by checking rational inequalities. With 1,356 gates the fixed budget
at $1/76$ uses the unrounded price. Rounding that price up to
$2^{-50}$ per gate would lose this result.
[**Margin.xor81** and **Margin.adder79**](../FormalProof4FHE/TFHE/PBSMarginGates.lean)
include the decoded truth function of a four-NAND XOR and integer
addition by an 18-NAND two-bit adder with carry.

At $1/82$ the maximum inclusive error is 52,377,649 word units.
[**Margin.each1356**](../FormalProof4FHE/TFHE/PBSMarginScope.lean)
allows arbitrary total length $L$ with a joint bound $L/2^{40}$ when
every gate and its ancestors use at most 1,356 distinct requests.
The [local joint event](../FormalProof4FHE/TFHE/PBSMarginChosen.lean)
of accurate incoming wires and a failing output costs at most
$572/2^{50}$ with this ancestry, or $2^{-40}$ at each of the first
5,111 positions of a linked network. These are unconditional event
bounds. Conditioning on prior success may change the law.

##### An eight-unit CMUX mask estimate

* At any round keep the previous accumulator and all row errors fixed.
  For the six 1,024-word mask polynomials in the next block, include
  the selector offsets and take centered representatives. The scaled
  square of one word lies in $[0,1]$ and has mean at most $0.333334$.
  [**Margin.rare**](../FormalProof4FHE/TFHE/PBSMarginBlock.lean) uses
  Hoeffding's lemma at $9/32$ and the product of primitive uniform masks.
  Block energy above $2496\cdot2^{62}$ costs at most $2^{-92}$.
* Gadget digits are bounded by 32, giving total squared norm at most
  6,291,456 for all six polynomials. The Parseval estimate and
  [Cauchy–Schwarz](../FormalProof4FHE/TFHE/PBSMarginNorm.lean) give
  real error strictly below nine, including the half unit for rounding.
  Thus [each integer error](../FormalProof4FHE/TFHE/PBSMarginEight.lean)
  is at most eight in absolute value on a block within the limit.
* [The counting argument](../FormalProof4FHE/TFHE/PBSMarginScatter.lean)
  retains the entire uniform block for each change of variables. It
  checks the energy limit on the relevant blocks after the change.
  Two admitted mask errors differ by at most 16. The signed
  eight-unit grid estimate uses displacement 16, or 80 at startup.
  On the omitted blocks the [exponential integrand](../FormalProof4FHE/TFHE/PBSMarginRange.lean)
  is at most $2^{42}$. Hence they contribute at most $2^{-50}$
  per test, [absorbed into the exponent](../FormalProof4FHE/TFHE/PBSMarginPrice.lean)
  for nonzero integral projections. The zero projection is exact.
  This avoids assuming that masks conditioned on their energy are uniform.
* The body uses its existing moment bound. The final arithmetic error
  still has the shared-table allowance $8190+3200H$ at high-secret
  weight $H$. The shared exceptional probability $2^{-896}$ is paid
  once. [**Margin.Quote**](../FormalProof4FHE/TFHE/PBSMarginQuote.lean)
  packages a rational price with a proof covering all admitted error
  laws and transform tables. The [table](../FormalProof4FHE/TFHE/PBSMarginTable.lean)
  is checked in the kernel.

For an arbitrary fixed $G$-gate circuit,
[**Margin.general**](../FormalProof4FHE/TFHE/PBSMarginBill.lean)
gives, for example at $1/82$,

$$
2^{-896}+2^{-630}+G\,2^{-79}
+\Pr(\text{Signed.interrupted})+G(2^{-66}+35876/2^{56}).
$$

The interruption term still needs control for long histories. The
rounding calculation itself uses no restriction on the number of gates.

##### Consequences without linear independence

The [reference tests](../FormalProof4FHE/TFHE/PBSMarginAttest.lean)
cover both the same frame used twice and a pair of uniformly counted
frames. All primitive tables are shared. The uniform count is a
comparison measure. No uniformity of the actual intermediate states
is assumed.

| Radius | Reference cost | Sufficient terminal multiplier $a$ | Alternative terminal coincidence bound |
|---|---:|---:|---:|
| $1/42$ | $2^{-212}$ | $2^{171}$ | $2^{-6798}$ |
| $1/44$ | $2^{-196}$ | $2^{155}$ | $2^{-6814}$ |
| $1/46$ | $2^{-178}$ | $2^{137}$ | $2^{-6832}$ |
| $1/48$ | $2^{-161}$ | $2^{120}$ | $2^{-6849}$ |

[**Margin.chain42** through **chain48**](../FormalProof4FHE/TFHE/PBSMarginChains.lean)
give $G/2^{40}$ at every length if the [excess mass](#charging-excess-state-mass-once-in-a-self-nand-chain)
$E_{2^{40}-3}(a)$ is at most $4934/2^{41}$, or if the corresponding
same-key coincidence bound holds. These terminal tests remain open.

For two separate primary encryptions, each followed by two self-NANDs
and then a common NAND, the [five-gate bound](../FormalProof4FHE/TFHE/PBSMarginFive.lean)
has no terminal condition. At the four listed radii the respective joint
bounds are $2^{-60},2^{-56},2^{-50},2^{-44}$. This uses the primitive
pair counts on both branches while retaining the same evaluation key.

#### Counting failures for finite primitive draws

The proof exporter for both `stock-chain` and `stock-circuit` produces
`outputBound` for any two primitive laws satisfying the word moment
bounds, and `normalCircuitBound` for the ideal normal draws followed
by quantization. Both prove the same event. In particular the normal
law applies only to individual primitive draws.

To verify two [finite symmetric error laws](#finite-symmetric-errors),
supply exact integer weights. For example, the following **synthetic**
tables exercise the interface.

```sh
mkdir -p build
printf '3 2 1\n1 2 3 4\n' > build/masses.txt
scripts/pbs-check --tfhepp-proof --masses build/masses.txt stock-circuit 75 joint 2 0,1 0,2 1,2 3,4 > build/FiniteXor.lean
scripts/pbs-check --tfhepp-proof --masses build/masses.txt stock-chain self 5173 > build/FiniteChain.lean
```

For a line of weights $w_0,\ldots,w_h$, draw one uniform index from
$0$ through $\sum_i w_i-1$ and an independent sign. Return magnitude
$i$ when the index lies in the consecutive block of $w_i$ entries.
The first line gives signed 16-bit switching errors. The second
gives signed 32-bit ring-row errors and primary encryption errors.
[**Ticket.lookup_sum**](../FormalProof4FHE/TFHE/PBSTicketFind.lean)
proves the block count by splitting the sum at the head of the list.
[**Ticket.words**](../FormalProof4FHE/TFHE/PBSTicketWords.lean)
proves the exact distribution after modular word conversion, including
zero weights, both signs of zero and coinciding word encodings.

[**Ticket.experiment**](../FormalProof4FHE/TFHE/PBSTicketStream.lean)
maps one uniform finite tuple to the stock circuit law. Its coordinates
are the binary and ternary keys, the primary masks and errors, the two
mask tables, and one index and sign per primitive key error. Nothing
is resampled between gates. Once Lean has checked the two moment
certificates and the transform coefficients, `finiteCircuitBound` and
`countBound` quantify only over the fixed bit vector. The latter is
the [integer inequality](../FormalProof4FHE/TFHE/PBSTicketCount.lean)

$$
   2^e \#\{\text{tuples with any failure}\}
   \le B\,\#\{\text{all tuples}\}.
$$

Here $(B,e)=(1,40)$ for the XOR example and $(5173,40)$ for the
chain. The proof counts failures without enumerating the tuples.
An observed histogram cannot justify the sampling law. These examples
do not implement a discrete normal sampler or identify the C++ PRNG
with the uniform tuple.

#### Arbitrary wiring through 1356 distinct gates

For any fixed NAND wiring with $G\le1356$ distinct requests under
one shared key, the following bounds cover all outputs jointly.
The circuit may reuse a wire as both operands, fan out without
restriction and reconverge. The bit vector is arbitrary and fixed.
Repeated applications with the same two parent wires, in either
order, can share the same calculation in the proof.

| Strict radius | Probability of any wrong bit or radius violation | Certificate |
|---|---:|---|
| $1/69$ | $2^{-44}$ | [Slope.joint69](../FormalProof4FHE/TFHE/PBSSlopeJoint.lean) |
| $1/70$ | $2^{-42}$ | [Slope.joint70](../FormalProof4FHE/TFHE/PBSSlopeJoint.lean) |
| $1/71$ | $2^{-40}$ | [Slope.joint71](../FormalProof4FHE/TFHE/PBSSlopeJoint.lean) |
| $1/76$ | $G/2^{41}$ | [Slope.used76](../FormalProof4FHE/TFHE/PBSSlopePer.lean) |

[**Slope.each1356**](../FormalProof4FHE/TFHE/PBSSlopeScope.lean) allows
any total length $L$ at $L/2^{41}$ if each gate together with all its
ancestors uses at most 1,356 distinct requests. For a single gate with
this ancestry, [**Slope.local76**](../FormalProof4FHE/TFHE/PBSSlopeLocal.lean)
bounds the joint event of accurate input wires and a failing output by
$438/2^{50}$. Conditioning on a successful history can change the law.

The improvement over the 960-gate bound comes from counting compatible
signed digit pairs. In a fixed nonempty subset of incident edges, let
$x,x'$ be two comparison values at the last vertex and $y$ its latest
distinct neighbor in the subset. Cauchy–Schwarz over all earlier targets
charges at most $2^{g-d}$ **before** taking a square root, for $g$ edges
of which $d$ are incident. If $w$ is any successful neighbor, another
success $y$ has to give the same difference of labels between $x$ and
$x'$ as $w$. This four-term identity holds coordinate by coordinate.
The entire common ring tape stays in the comparison.

* [**Slope.local_bound**](../FormalProof4FHE/TFHE/PBSSlopeDigits.lean)
  counts compatible base-four digit pairs at a prescribed signed
  difference. The counts are at most 4, 2, 1, 1 for absolute differences
  0, 1, 2, 3 below the top place. At the top they are at most 4 for
  zero modulo four and 2 otherwise.
  For $n+1$ places let $M_n$ bound multiplicity at a fixed rounded
  difference. With $A=M_n(q)$ and $B=M_n(q+1)$ the next four values at
  $4q$ through $4q+3$ are $4A,2A,\max(A,B),2B$. Adjacent values differ
  by at most a factor two. Thus $3\max(A,B)\le2(A+B)$ and the
  [sum](../FormalProof4FHE/TFHE/PBSSlopeSum.lean) grows by at most $28/3$
  per place. For seven places the sum is at most 6,610,292.
* After the existing counting shifts, each of the two residuals
  ranges over 306,688 values. Fixing both and the rounded difference
  determines either comparison word given the other. Both the row
  and column means of the resulting nonnegative [table](../FormalProof4FHE/TFHE/PBSSlopeTable.lean)
  are bounded by $(6610292(306688/2^{32})^2)^{394}\le2^{-1927}$.
  The inequality $2uv\le u^2+v^2$ [transfers](../FormalProof4FHE/TFHE/PBSSlopeSchur.lean)
  both means against the same smoothed density, costing its second
  moment, at most $2^{16}$ on average.
* Sum the smoothed neighbor densities over the 2,048 possible initial
  cells. The resulting density has second moment at most $2^{38}$.
  [**Slope.unusual**](../FormalProof4FHE/TFHE/PBSSlopeRare.lean) charges
  $2^{39-t}$ when half or more of the shifts exceed density $2^t$.
  This exception is paid once per candidate neighbor across all
  incident subsets. On the complement, counting against uniform words
  costs at most $2^{t+1}$. These shifts occur only in the count.
* After $i$ vertices have moved in the summation order take $t=108+11i$.
  If $d+33i\le286$, [removing the incident edges](../FormalProof4FHE/TFHE/PBSSlopePeel.lean)
  costs at most $d/2^{68+11i}$. Otherwise move the vertex, paying 2,048
  possible cells and removing at least $287-34i$ edges between unmoved
  vertices. Nine moves would require at least 1,359 edges. This changes
  only the summation order. [**Slope.rank_bound**](../FormalProof4FHE/TFHE/PBSSlopeRank.lean)
  bounds loss of the mask translations by $G/2^{57}$.

This argument still uses translations of a full past history. It
does not control arbitrary long dependent histories. A loss of these
translations need not cause any failure of the evaluated NANDs.

#### Linked gates through 5176 requests

These bounds use the [same signed rotation costs](#shared-key-nand-certificates-at-176-turn)
and a tighter count of histories. A linked program starts with an
arbitrary input pair. Each later NAND consumes the preceding output
in either position, with any available register as its other operand.
Repeating that output is allowed. The entire program, including
wiring and inputs, is fixed before the primary encryptions and one
shared evaluation key are drawn.

| Strict radius | Maximum linked gates $G$ | Probability of **any** failure |
|---|---:|---:|
| $1/69$ | 5,103 | $2^{-42}$ |
| $1/70$ | 5,111 | $2^{-40}$ |
| $1/75$ | 5,176 | $G/2^{40}$ |
| $1/76$ | 5,173 | $G/2^{40}$ |
| $1/76$ | 5,159 | $G/2^{41}$ |

[**Folded.linked76**, **linked41** and **linked75**](../FormalProof4FHE/TFHE/PBSFoldedStock.lean)
bound the joint failure event. A distinct
[**Folded.local76**](../FormalProof4FHE/TFHE/PBSFoldedLocal.lean)
bounds a specified gate's accurate-input/output-miss intersection
by $2^{-40}$ through gate 5,113. This is a local event and does
not follow by division of a circuit bound by $G$.

##### Counting after doubling

When an operand is reused, form twice its mask before the finite
smoothing count. The [two halves](../FormalProof4FHE/TFHE/PBSFoldedBox.lean)
of the inverse image of a 21,624-word interval have width 10,812
each. A single operand gives one interval of width 21,624. With
the finite transform error included, each coordinate uses at most
170 grid points either way. The argument applies to shared ring
tables and uses the last unequal gadget row, or the separate
identical-digit estimate. It never adds a random offset to a gate.

Write $D$ for the resulting mean squared density relative to
uniform over the 394 suffix words, averaged over the ring mask table.
After doubling, the [enlarged signed digit window](../FormalProof4FHE/TFHE/PBSFoldedContain.lean)
still has width only $262144+21624=283768$. The
[verified product](../FormalProof4FHE/TFHE/PBSFoldedPrice.lean)
is $D(283768/2^{32})^{394}\le2^{-5458}$. This
[reduces the risk](../FormalProof4FHE/TFHE/PBSFoldedList.lean)
of hitting a list of $M$ signed responses to at most
$\sqrt M/2^{2718}$, including all 2,048 cells.

##### Summing charges in order

With $m$ previous requests, the [pivot count](../FormalProof4FHE/TFHE/PBSFoldedCapacity.lean)
gives $M\le2^{5516}(3/4)^{5516-m}$ for $m\le5516$. No rounding
up to a power of four is needed. Since $(181/209)^2\ge3/4$, the
charge for the next possible interruption is bounded by
$C_m=2^{40}(181/209)^{5516-m}$. The
[chronological sum](../FormalProof4FHE/TFHE/PBSFoldedRank.lean)
for $1\le G\le5517$ is at most $2^{-80}+(209/28) C_{G-1}$,
including the first gate. The [checker](../FormalProof4FHE/TFHE/PBSFoldedCost.lean)
adds the initial, spectral, address and rotation terms before
testing the requested budget. The [boundary tests](../FormalProof4FHE/TFHE/PBSFoldedExamples.lean)
include a rejection at 5,174 gates for $1/76$ and $G/2^{40}$ and
at 5,112 gates for $1/70$ and $2^{-40}$. These are boundaries for
this certificate. A failed translation need not cause a wrong bit
or large noise. The general adaptive-history obligation remains.

#### Shared-key NAND certificates at 1/76 turn

A strict radius of $1/76$ permits an absolute centered phase error
of at most **56,512,727** units in a 32-bit torus word, measured from
the intended encoding. The event includes incorrect decoding and
**any** output outside the bound, even at unused wires. All programs
and logical inputs are fixed before sampling. The table uses a single
stock key and the original primitive laws.

| Strict radius | Linked gates | Distinct gates with arbitrary wiring | Joint bound |
|---|---:|---:|---:|
| $1/69$ | 4,933 | | $2^{-42}$ |
| $1/69$ | | 960 | $2^{-45}$ |
| $1/70$ | 4,933 | | $2^{-40}$ |
| $1/70$ | | 960 | $2^{-43}$ |
| $1/71$ | 1,846 | 960 | $2^{-40}$ |
| $1/72$ | | 437 | $2^{-40}$ |
| $1/73$ | | 109 | $2^{-40}$ |
| $1/74$ | | 29 | $2^{-40}$ |
| $1/75$ | | 8 | $2^{-40}$ |
| $1/76$ | | 2 | $2^{-40}$ |
| $1/76$ | 4,933 | 960 | $G/2^{41}$ |

[**RMS.linked76**, **used76**, and the linked bounds](../FormalProof4FHE/TFHE/PBSRMSStock.lean)
use $G$ equal to the list length in a linked run or the number
of distinct gates in the arbitrary wiring test. The latter also
allows duplicate gates, repeated operands and arbitrary fan-out.
[**RMS.joint69** through **joint76**](../FormalProof4FHE/TFHE/PBSRMSWide.lean)
give the fixed joint budgets for arbitrary wiring. These are
sufficient sizes. Larger programs may pass a different test.

[**RMS.local76**](../FormalProof4FHE/TFHE/PBSRMSCone.lean)
bounds the **joint** probability of two inputs within $1/42$ and
a gate failure at $1/76$ by $435/2^{50}$. This is a statement about
a selected gate in a fixed circuit. It does not condition on seeing
good operands. [**RMS.each960**](../FormalProof4FHE/TFHE/PBSRMSScope.lean)
charges $L/2^{41}$ for all $L$ gates at any width when the ancestor
circuit of each output, including itself, has at most 960 distinct
NANDs. [**RMS.accepts76**](../FormalProof4FHE/TFHE/PBSRMSProgram.lean)
verifies acceptance by the numbered checker for every valid
nonempty circuit of length at most 960 at the requested $L/2^{40}$.

##### Cost of the complete run

Let $d$ be the denominator of the requested radius. Write $R(d,t,n)$
for the signed rotation bound after the polynomial energy tests.
For a history interruption bound $b$, [**RMS.joint**](../FormalProof4FHE/TFHE/PBSRMSJoint.lean)
proves the following upper bound, using the $1/42$ input test.

$$
  2^{-896}+2^{-630}+G2^{-79}+b+G(2^{23} B_A(36)+R(d,t,n)).
$$

These terms cover the shared mask table, inactive key, primary errors,
loss of a permitted mask translation, address exit and blind rotation.
The [energy bound on finite transforms](#bounding-the-sum-of-cmux-errors-by-polynomial-energy)
replaces $8190(H+1)$ by $8190+3200H$ in the signed exponential moment.
The [exact log estimate](../FormalProof4FHE/TFHE/PBSRMSGap.lean)
uses both secret weights and their shared prefix. The [rotation
table](../FormalProof4FHE/TFHE/PBSRMSTable.lean) gives
$R(42,13438,213)\le2^{-197}$,
$R(44,12811,193)\le2^{-177}$,
$R(46,12230,175)\le2^{-159}$ and
$R(48,11691,160)\le2^{-143}$.
At $d=76,t=6912,n=59$ the [combined address and rotation charge](../FormalProof4FHE/TFHE/PBSRMSLocal.lean)
is at most $427/2^{50}$. The two wiring tests above give $b=G2^{-57}$.
[**RMS.withinBudget**](../FormalProof4FHE/TFHE/PBSRMSCharge.lean)
checks the arithmetic with rationals, including the omitted energy
tails. All 511 in-window cells and both signs are included.

**Remaining obligation.** For unrestricted wiring, $b$ can still
be the probability of losing the permitted mask translation.
This event can occur without a gate error. A depth-independent
theorem needs a bound on the failures on dependent histories or
an argument that avoids that split. Tightening $R$ alone leaves
that question open.

#### Thirteen-unit CMUX bound and 1/72 renewal

[**Precise.fused**](../FormalProof4FHE/TFHE/PBSPreciseCMUX.lean)
bounds the error of the finite stock six-row CMUX by **13 integer
word units** for each output coefficient. The previous bound was 17.
Both refer to the verified interleaved network, including its
conversion to an integer. No new floating-point hypothesis is needed.

[**Precise.insert_error**](../FormalProof4FHE/TFHE/PBSPreciseDot.lean)
charges the rounding of the accumulator at $u=2^{-53}$ and the new
product at $5u$. The first product has no accumulator addition.
[**Precise.dot_total**](../FormalProof4FHE/TFHE/PBSPreciseTotal.lean)
uses $(1+u)^n(1+5u)-1$, at most $12u$ for six rows. With the original
transform tolerance $\epsilon$, the [**mixed bound**](../FormalProof4FHE/TFHE/PBSPreciseSpectrum.lean)
for the final coefficient is

$$
  6\cdot1024\cdot32\cdot2^{31}
  \left(\epsilon(1+\epsilon)^3+(1+\epsilon)^2(1+12u)-1\right)+1/2 < 14.
$$

Integrality gives the 13-unit bound. A mask difference moves by at
most 26 units. This reduces the mask log moment at the existing tilt
to $119501/10^9$ per unit weight. The body still uses its previous
moment estimate. The [**combined estimate**](../FormalProof4FHE/TFHE/PBSPreciseForecast.lean)
keeps both on the same primitive draws.

For binary weight $L$ and full secret weight $H$, the deterministic
phase allowance per CMUX is now $13(H+1)$ units. The signed moment
includes a term proportional to $H$ from that allowance, as well as
terms proportional to $LH$ and $L$. [**Precise.joint_mean**](../FormalProof4FHE/TFHE/PBSPrecisePremium.lean)
integrates these using the common binary prefix. The proof does not
discard high-weight keys. The initial charge is now
$2^{-630}+G2^{-79}$ for an inactive key and primary inputs.
The $2^{-44}$ weight exception in earlier results is gone.

**One joint budget.** Each row bounds the probability of any wrong bit
or any phase error outside the stated radius, across every gate.
The table uses [**Precise.joint_link64** through **joint_link67**](../FormalProof4FHE/TFHE/PBSPreciseLinked.lean)
and [**Precise.joint67** through **joint72**](../FormalProof4FHE/TFHE/PBSPreciseStock.lean).

| Strict radius | Linked gates | Arbitrarily wired distinct gates | Joint failure at most |
|---|---:|---:|---:|
| $1/64$ | 4,933 | | $2^{-44}$ |
| $1/65$ | 4,933 | | $2^{-42}$ |
| $1/66$ | 4,933 | | $2^{-41}$ |
| $1/67$ | 2,456 | 596 | $2^{-40}$ |
| $1/68$ | | 575 | $2^{-40}$ |
| $1/69$ | | 138 | $2^{-40}$ |
| $1/70$ | | 34 | $2^{-40}$ |
| $1/71$ | | 8 | $2^{-40}$ |
| $1/72$ | | 2 | $2^{-40}$ |

**Per-gate accounting.** A strict radius of $1/72$ turn permits
an inclusive absolute word error of **59,652,323**. For $G$ linked
gates through 4,933, including self-NAND and adjacent-operand chains,
the probability of any failure is at most $G/2^{41}$. With arbitrary
wiring the earlier separate union bounds give $G/2^{40}$ through 605
distinct gates at $1/72$ or 606 at $1/71$. Grouping the relations
below improves both figures to 960 with $G/2^{41}$. [**Precise.to_check**](../FormalProof4FHE/TFHE/PBSPreciseFlat.lean)
proves the price for the entire interval of sizes from one checked endpoint.
These numbers are sufficient bounds from the checker. A failed
numerical check would leave the program uncertified.

**Local renewal.** For a gate whose inputs are both within $1/42$
turn, consider the event that this condition holds and the output
misses $1/72$ turn. Its probability is at most $2^{-41}$ in a linked
prefix through 4,933 gates. It is at most $938/2^{50}$ when the
gate needs at most 596 distinct NANDs including itself.
[**Precise.each596** and **paths**](../FormalProof4FHE/TFHE/PBSPreciseWide.lean)
give the $G/2^{40}$ result at $1/72$ for unrestricted-width programs
under either the local size test or the earlier 4,933-gate ancestor
path test. [**Precise.each**](../FormalProof4FHE/TFHE/PBSPreciseReach.lean)
also allows a mix of tests across gates.

These proofs account for dependencies within the polynomial products,
between mask and body, between repeated operands and across calls with
the same key. They retain the primitive sampling and arithmetic model
described above. The full-history translation limits still prevent
these tests alone from proving the unrestricted depth claim.

#### Bounding the sum of CMUX errors by polynomial energy

[**Spectral.fused**](../FormalProof4FHE/TFHE/PBSSpectralFused.lean)
uses the verified finite transforms and conversion. For one CMUX
let $A_r,B_r$ be the root-mean-square values of the two integer
input polynomials of row $r$. For **each** output coefficient the
absolute error in word units is at most

$$
   \tfrac12 + F\sum_{r=1}^6 A_r B_r,\qquad
   F=1024\bigl((1+\epsilon)^3(1+12u)-1\bigr)
   \le 3232/10^{14}.
$$

The half unit covers the final rounding. The
[forward error](../FormalProof4FHE/TFHE/PBSSpectralRMS.lean)
uses Parseval and the energy estimate of the existing Stockham
network on the actual polynomial. Cauchy-Schwarz across the six
rows and 630 steps now gives the following sufficient conditions.

* The sum of squares of the signed gadget digits over the 3,780
  polynomials is at most 1,360,800,000.
  [**Spectral.digit_sum**](../FormalProof4FHE/TFHE/PBSSpectralDigits.lean)
  identifies this with exactly the energy used in the row-error
  concentration proof. The six cutoff tests above imply this
  condition through $n=222$.
* The sum of squares of the 3,870,720 centered **mask** words of
  the evaluation table after diagonal shifts is at most
  $1\,330\,560\cdot 2^{62}$. For any fixed translations,
  [**Spectral.table**](../FormalProof4FHE/TFHE/PBSSpectralTable.lean)
  bounds the exceptional probability by $2^{-896}$. The proof uses
  the exact centered sum of squares, a signed-word permutation and
  an exponential moment at $1/32$ of the normalized square.
  [**Spectral.shared**](../FormalProof4FHE/TFHE/PBSSpectralShared.lean)
  applies it once to the shared key, regardless of circuit length.

Under these tests, the sum of the absolute per-step bounds for the
mask is at most **3,200** word units. The body retains $630\cdot13$
units. Thus for full secret weight $H$,
[**Spectral.sum**](../FormalProof4FHE/TFHE/PBSSpectralPhase.lean)
bounds the absolute total contribution to the phase by
$(8190+3200H)/2^{32}$ turns. The original 13-unit bound still applies
at every step, including those used to prove the digit tests. The
two energy sums can be dependent. No cancellation of numerical
errors, resampling or conditional independence is used.

#### Grouping relations for arbitrary NAND wiring

[**Grouped.used72**](../FormalProof4FHE/TFHE/PBSGroupedStock.lean)
bounds the probability of **any** incorrect bit or output outside
the strict $1/72$ radius by $G/2^{41}$, where $G\le960$ counts
distinct NANDs after duplicate removal. The input bits and the wiring
are fixed before sampling. All gates use the same key. Fan-out,
loops (both operands are the same ciphertext), and branches that
rejoin are permitted. [**Grouped.numbered72**](../FormalProof4FHE/TFHE/PBSGroupedWide.lean)
uses the ordinary length bound on a valid numbered circuit.
[**Verifier.accepts72**](../FormalProof4FHE/TFHE/PBSVerifierProgram.lean)
proves that the executable check accepts every such nonempty circuit
at the requested $2^{-40}$ per gate.

| Strict radius | Maximum distinct NANDs | Verified upper bound for any failure |
|---|---:|---:|
| $1/66$ | 960 | $2^{-43}$ |
| $1/67$ | 960 | $2^{-41}$ |
| $1/72$ | 960 | $G/2^{41}$ |

[**Grouped.local72**](../FormalProof4FHE/TFHE/PBSGroupedLocal.lean)
bounds the event of two operands within $1/42$ and a missed
$1/72$ output by $433/2^{50}$ when at most 960 distinct NANDs are
needed up to and including that gate. One can apply the same test
to its ancestors alone. [**Grouped.each960**](../FormalProof4FHE/TFHE/PBSGroupedWide.lean)
allows an arbitrary total length $L$ with the 960 test at **each**
output, giving $L/2^{41}$ for the entire run.

##### Counting choices of earlier gates

Consider the undirected graph whose edges are the two operands of
each distinct NAND. A vertex denotes a primary or a computed wire.
At the first loss of a unit shift, some nonempty edge subset has
zero sum of binary row responses. The condition on earlier successful
shifts is retained in the averaging. In a graph with $g$ edges, let
$a$ be the last vertex in the current order and $d$ the number of
edges incident to it. Relations avoiding $a$ use a smaller graph.

For an incident subset, all choices among earlier edges give a set
$T$ of at most $2^{g-d}$ target sums. At fixed earlier values,
[**Grouped.many**](../FormalProof4FHE/TFHE/PBSGroupedSquare.lean)
proves the finite inequality

$$
  \Pr[f(u)\in T]^2 \le |T|\,\Pr[f(u)=f(u')].
$$

Here $u,u'$ are comparison indices. The same ring table is used in
both terms. Differencing cancels the earlier target, leaving a
rectangle estimate at the latest neighbor or a one-vertex bound
for a loop. The cost of the entire block of targets is at most
$2^{\lceil(g-d)/2\rceil}/2^{637}$ in this range.
[**Grouped.peel**](../FormalProof4FHE/TFHE/PBSGroupedPeel.lean)
sums over the at most $2^d$ incident subsets. This is where the
earlier choices become cheaper than a separate union bound.

##### Limiting the cost of fan-out

A large $d$ can make this estimate expensive.
[**Grouped.promote**](../FormalProof4FHE/TFHE/PBSGroupedPromote.lean)
first applies the comparison at $a$, paying for the 2,048 initial
cells, then places the comparison value at the front of the order.
Reversing an edge preserves its response. The earlier values keep
their original guard and use the same ring table. This operation on
finite sums changes neither the actual gate order nor the sampler.

After $i$ such moves, use another move only if $d+22i>198$.
At most $i$ of the edges at $a$ can lead to previously moved
vertices. Each move therefore removes at least $199-23i$ edges
from the count with both endpoints still in original order. Nine
moves would require at least 963 edges. The
[**recursion**](../FormalProof4FHE/TFHE/PBSGroupedEstimate.lean)
has at most eight moves and uses the bound

$$
   \bigl(g+54\max(g-940,0)\bigr) 2^{569-11i}/2^{637}.
$$

Each move spends exactly the factor $2^{11}$ saved by increasing
$i$. Removing a vertex instead pays for its incident subsets by
the decrease in the expression as $g$ decreases.
[**Grouped.first_loss**](../FormalProof4FHE/TFHE/PBSGroupedRank.lean)
concludes $2^{-57}$ per possible first loss, on the original
primitive probability space. The existing linked-case numerical
reserve is now valid over this range for every fixed wiring.
Beyond this range the grouped estimate does not bound the risk on
arbitrary dependent histories. The full-history capacity limits
still apply.

#### One joint budget for linked and arbitrarily wired NANDs

The following bounds apply to the probability that **at least one**
gate decodes incorrectly or misses the stated strict phase radius.
Each bound is for the entire run, with no factor of $G$ on its
right-hand side. All gates use the same evaluation key. The program
and input bits are fixed before sampling. A linked program reads
the latest output at every step after the first. Its other operand
can be any register, including that same output.

| Strict radius | Linked gates | Arbitrary distinct gates | Joint budget |
|---|---:|---:|---:|
| $1/59$ | 4,933 | | $2^{-43}$ |
| $1/60$ | 4,933 | | $2^{-42}$ |
| $1/61$ | 4,933 | 596 | $2^{-40}$ |
| $1/62$ | 966 | 595 | $2^{-40}$ |
| $1/63$ | | 175 | $2^{-40}$ |
| $1/64$ | | 33 | $2^{-40}$ |
| $1/65$ | | 6 | $2^{-40}$ |
| $1/66$ | | 1 | $2^{-40}$ |

[**Mirror.linked61, self61, adjacent61**](../FormalProof4FHE/TFHE/PBSMirrorLinked.lean)
cover linked programs, including the repeated-operand and adjacent-wire
chains. [**Mirror.joint61** through **joint66**](../FormalProof4FHE/TFHE/PBSMirrorStock.lean)
count distinct unordered NANDs after caching. The guarantees include
every output of the original program. At $1/61$ the inclusive maximum
absolute word error is **70,409,299**. The earlier $G/2^{40}$ results
at $1/66$ still apply at larger sizes. These checks give sufficient
sizes only.

**Signed address estimate.** A stride-four translation fixes the two
lowest bits of each observed word. To compare the actual five-bit
residue with the uniform reference, group residues in blocks of
four. Within a block the signed rounding rule is affine, including
at the block that starts at the half-step tie. Pair each reference
vector with the vector obtained by reversing the order within each
block. [**Mirror.error**](../FormalProof4FHE/TFHE/PBSMirrorBucket.lean)
bounds the difference from the pair's midpoint by $3/2$ low units
per coordinate, hence $945/131072$ turn in all. No distribution for
the two fixed bits is needed.

[**Mirror.transfer**](../FormalProof4FHE/TFHE/PBSMirrorTransfer.lean)
allows a failed signed check at input radius $1/55$ to be charged
to either member of the pair at reference radius $1/45$. Inputs
within $1/42$ use $1/36$ instead. Both members have the same reference
law. The proof pays for both, as well as $2048^2$ possible cell
pairs for the two operands. The resulting address contributions are
at most $2^{-107}$ and $2^{-66}$ respectively, on the applicable
translation tests. The comparison permutes the original table and
retains the joint evaluation-key row law.

**Rotation estimate.** [**Mirror.discard**](../FormalProof4FHE/TFHE/PBSMirrorCell.lean)
combines the sharper omission count with the existing energy cutoff
of $630\cdot356000$ for each of the six digit arrays. It bounds the
discarded mass for a fixed candidate cell by $2^{-73}$.
The retained part uses the same signed joint moment of the row,
mask and body errors. The resulting charge for one tested gate with
inputs within $1/55$ is at most

$$
  U(d)=2^{-107}+511\left(2\exp(\mathrm{premium}-\mathrm{threshold}(d))+2^{-73}\right).
$$

[**Mirror.numeric**](../FormalProof4FHE/TFHE/PBSMirrorCert.lean)
uses rational upper bounds on this expression. For $G$ linked gates
the joint bound is $S(G)+G/2^{57}+G U(d)$ with $G\le4933$.
For arbitrary wiring it is $S(G)+(2^G-1)/2^{637}+G U(d)$, using
the distinct count. In both cases $S(G)=2^{-44}+2^{-630}+G/2^{79}$.
This accounts for the secret and primary inputs once per execution.
The proof does not require a bound on a conditional error probability
after observing earlier gate results.

**Local renewal.** [**Mirror.cone66** and **linked_local66**](../FormalProof4FHE/TFHE/PBSMirrorLocal.lean)
bound the joint event that both operands are within $1/42$ turn
and the result misses $1/66$ turn by $2^{-40}$. They cover a gate
with up to 595 distinct NANDs in its ancestor computation, including
itself, or any gate of a linked program through 4,933 gates.
[**Mirror.each**](../FormalProof4FHE/TFHE/PBSMirrorCones.lean)
gives $G/2^{40}$ for programs of unrestricted width satisfying the
595-gate condition separately at each output. The full-history
translation limits below still apply to deeper chains.

#### First mergers in a self-NAND chain

[**Merge.residual**](../FormalProof4FHE/TFHE/PBSMergeBudget.lean)
is an arbitrary-depth bound for one encrypted bit and one shared key.
It avoids a comparison of complete histories. The new open quantity
involves coincidences of two trajectories under the **same** key.

Let $K$ comprise the secret, both mask tables and all evaluation-key
error words. For a primary input draw $x$, let $F_j(K,x)$ denote the
rotation state at the $(j+1)$-st gate. It consists of the 2,048-way
initial cell and 630 rounded angles in $[0,2048]$. The state space has
size $N=2048\cdot2049^{630}$. The value 2048 is a separate bin.
[**Merge.reconstruct**](../FormalProof4FHE/TFHE/PBSMergeResponse.lean)
recovers every ciphertext coefficient from $K$ and this state.
Consequently two states equal at one step remain equal at later steps.

For a fixed key compare two primary draws $x,y$ with the same input
bit. The product of primary laws only expresses a sum of squares.
No extra encryption is made during evaluation.
[**Merge.keep**](../FormalProof4FHE/TFHE/PBSMergeScreen.lean)
retains a path at step $j$ when its secret passes the original
weight and activity tests, its outputs through gate $j+1$ meet the
radius, and no pair of intended bit and rotation state repeats through
gate $j+2$. This last condition may inspect the next state. A first
failure at that gate must satisfy it. No conditional distribution
given this selection is assumed.

Write $D_j=N\Pr[\text{both retained at }j, F_j(K,x)=F_j(K,y)]$.
The probability averages over the **one** key. The entry bound is
$D_0\le2786$. Indeed the [primary mask permutations](../FormalProof4FHE/TFHE/PBSMergeOrigin.lean)
bound the mass of any given state, even with the key fixed, by
$2048^{-630}$. For each transition define

$$
  H_j = N\Pr[\text{both retained at }j+1,\,
  F_j(K,x)\ne F_j(K,y),\, F_{j+1}(K,x)=F_{j+1}(K,y)].
$$

[**Merge.step**](../FormalProof4FHE/TFHE/PBSMergeStep.lean)
splits the coincidence probability exactly for a common selection.
Stopping can only reduce the old contribution, so
$D_{j+1}\le D_j+H_j$. Each pair contributes to at most one $H_j$.

For a *reference* gate start from a uniformly counted previous
rotation state, keeping the actual evaluation key. A nonzero
switch request admits uniform mask translations. The previous
ciphertext uses the ring rows and can be held fixed when integrating
the switch row errors. This gives the verified address bound $B_A(d)$
and blind-rotation bound $B_R(d)$ without factoring the output noise.
[**Merge.idle_cell**](../FormalProof4FHE/TFHE/PBSMergeIdle.lean)
bounds the remaining all-zero request by $2^{-2075}$ in this
reference average. Every angle bin has at least 16 representatives,
so switching from uniform mask words to uniform bins costs at most
$2^{630}$ against the single-target signed digit bound $2^{-2705}$.

Let $B(d)=2^{-2075}+B_A(d)+B_R(d)$ and $S=2^{-44}+2^{-630}+2^{-63}$.
The terms in $S$ cover an exceptional secret and the first gate.
For $g+1$ gates, $42\le d\le55$ and any $a>0$,
[**Merge.joint**](../FormalProof4FHE/TFHE/PBSMergeCost.lean) proves

$$
  \Pr[\text{any failure}]\le
  S+\frac{\sum_{j<g}D_j+g a^2 B(d)}{2a}.
$$

This follows from a [finite sum of squares](../FormalProof4FHE/TFHE/PBSMergePairs.lean)
over states for each key. In particular, set
$I_g=\sum_{i<g}\sum_{j<i}H_j$. Each of the following bounds on
$I_g$ suffices for a joint risk of $(g+1)/2^{40}$.

| Strict radius | $a$ | Sufficient $I_g$ |
|---|---:|---:|
| $1/42$ | $2^{78}$ | $266287969565 g$ |
| $1/44$ | $2^{73}$ | $8588883229 g$ |
| $1/46$ | $2^{63}$ | $8385821 g$ |
| $1/48$ | $2^{55}$ | $29981 g$ |

[**Merge.chain42** through **chain48**](../FormalProof4FHE/TFHE/PBSMergeTable.lean)
are conditional on these explicit inequalities only, in the stated
primitive model. Proving them at arbitrary depth remains open.
An upper bound on ordinary first-merge probability must account for
the factor $N$. The fact that pairs merge at most once is insufficient
on its own. The bounded-depth certificates below need no merger test.

##### Removing the first transition from the merger budget

[**Coincide.second**](../FormalProof4FHE/TFHE/PBSCoincideSecond.lean)
bounds the probability of equal second-gate rotation states for two
primary draws under the same key by $3/2^{6908}$. It needs no conditions
on earlier successes. Thus $H_0\le35048945250$ in the preceding notation.

The [first switched mask](../FormalProof4FHE/TFHE/PBSCoincideSource.lean)
is exactly uniform at a fixed key. Translate the prefix of the same
primary mask by multiples of $2^{15}$ to account for using it twice.
Initially allow all $2048^2$ pairs of starting cells. For a fixed pair
of cells, the [next mask comparison](../FormalProof4FHE/TFHE/PBSCoincidePair.lean)
has three cases.

* When a mask-table translation moves just one request, matching
  angles costs at most $2^{-6930}$.
* If a translation moves the requests in opposite directions and no
  translation moves just one, all switch digit parities must match.
  This costs $2^{-968}$ in the shared-ring calculation. The opposite
  translations provide a further $2^{-6300}$ by counting 1,024
  possible displacements per coordinate.
* If all signed digits agree, matching rounded angles forces all
  1,024 coefficients of twice the ring-mask difference into a
  narrow [box](../FormalProof4FHE/TFHE/PBSCoincideExtract.lean).
  At the last differing gadget decomposition, the mask spread
  estimate bounds this box. Identical subsequent CMUX additions
  cancel exactly. If every decomposition agrees, the
  [first update](../FormalProof4FHE/TFHE/PBSCoincideStart.lean)
  and the [later rotations](../FormalProof4FHE/TFHE/PBSCoincideAngle.lean)
  restrict the possible angle vectors, with a separate bound for
  nearly periodic intermediate masks. These arguments give
  $2^{-6930}+2^{-8168}$ for the box.

For a chain of $g+2$ NANDs, [**Coincide.chain42**](../FormalProof4FHE/TFHE/PBSCoincideLater.lean)
now needs only
$\sum_{i<g}\sum_{j<i} H_{j+1}\le266287969565+231239024315g$
to obtain the joint bound $(g+2)/2^{40}$ at $1/42$ turn.
The sum vanishes through three NANDs. This proof of that special
case uses no test for independence of the entire evaluation history.
The existing linked-program proof still gives stronger finite-depth
guarantees.

##### Preserving both primary responses

[**Edge.second**](../FormalProof4FHE/TFHE/PBSEdgeSecond.lean)
sharpens the second-state coincidence bound to
$3/2^{6930}+1/2^{7245}$ and gives **$H_0\le8357$**. This uses
the same shared table and the same primitive laws as above.

* For a translation that moves just one request, shift the switch
  table and both primary mask prefixes together.
  [**Edge.fixed_req**](../FormalProof4FHE/TFHE/PBSEdgePair.lean)
  preserves both complete requests. A direction selected from the
  requests therefore [gives a permutation](../FormalProof4FHE/TFHE/PBSEdgeOrder.lean)
  even though the selection depends on the key. Averaging pays
  $2^{-6930}$ with the actual starting cells.
* For identical gadget decompositions, the jumps of the initial
  signed test polynomial [locate the first live angle](../FormalProof4FHE/TFHE/PBSEdgeDirection.lean)
  up to a sign, even with two unrelated starting cells. Before this
  step both angles are zero modulo 2048. After it, equality of the
  mask digits determines the rotations modulo 2048 except in the
  previously bounded near-periodic case.
  [**Edge.two**](../FormalProof4FHE/TFHE/PBSEdgeTrace.lean)
  thus leaves at most two target vectors, costing $2/2^{6930}$
  across all choices of cells.
* Only the [other events](../FormalProof4FHE/TFHE/PBSEdgeRare.lean)
  still pay for $2048^2$ cell pairs. They cost at most
  $2^{-7267}$ per pair and $2^{-7245}$ in total.

For $g+2$ gates the [updated conditions](../FormalProof4FHE/TFHE/PBSEdgeBudget.lean)
on $J_g=\sum_{i<g}\sum_{j<i} H_{j+1}$ are as follows.

| Radius | Sufficient upper bound on $J_g$ |
|---|---:|
| $1/42$ | $266287969565+266287961208g$ |
| $1/44$ | $8588883229+8588874872g$ |
| $1/46$ | $8385821+8377464g$ |
| $1/48$ | $29981+21624g$ |

In particular, the calculation now reaches $1/48$ through three calls
without a test on the rank of the history. The joint risk is at most
$(g+2)/2^{40}$ whenever the indicated bound holds. For longer chains,
the two preceding ciphertexts are computed values. Translating their
prefixes as if they were uniform primary inputs would lose the
correlation with the table. A bound on $J_g$ is still needed.

##### Accounting for the actual errors of two previous rotations

For any two **fixed** rotation states $z,w$ and bits $i,j$, reconstruct
both outputs with the same secret, ring table and row errors. Apply the
ordinary NAND switch to those two ciphertexts using the same key.
[**Interior.address**](../FormalProof4FHE/TFHE/PBSInteriorAddress.lean)
bounds the intersection of these events.

* The level-1 secret has at least one nonzero coefficient.
* Both outputs are within $1/42$ turn of their intended bits.
* The combined request has a nonzero switch digit.
* Its address leaves the NAND window for $i,j$.

The probability is at most $1081/2^{200}$ for any such pair. For
$z=w$ and $i=j$, **Interior.repeated** improves this to $545/2^{200}$.
The estimates do not require the previous addresses to be in their
intended windows. [**Interior.previous**](../FormalProof4FHE/TFHE/PBSInteriorPrevious.lean)
uses the phase identity for an arbitrary rotated lookup. An output
inside the wider contract that misses a stricter radius must have a
large sum of row errors and signed rounding terms, since either
encoding within the stricter radius identifies the bit uniquely.

Use successive radii $1/d$ for $d=42,48,55,62,69,76$.
If both operands meet the next radius, continue. Otherwise one of
them is in the band between the two radii. For denominator pair $d,l$,
[**Interior.conditional**](../FormalProof4FHE/TFHE/PBSInteriorUnroll.lean)
first holds the ring rows fixed and averages over the original switch
draws. At fixed secret $k$ the switch cost is at most $p_d(k)$, the
signed address price. The probability in that band is bounded by

$$
  \mathbb E_k[p_d(k)(c_l(k)+2^{-73})]
  \le 2^{33} B_A(d)\,\mathbb E_k[c_l(k)] + B_A(d)2^{-73}.
$$

Here $c_l(k)$ is the two-sided retained rotation estimate at one cell.
The inequality uses $p_d(k)\le 2^{33}B_A(d)$ for **every** key and
$\mathbb E_k[p_d(k)]\le B_A(d)$. It retains the dependence on the
shared secret. The [two-operand sum](../FormalProof4FHE/TFHE/PBSInteriorRisk.lean)
charges each band twice, or once for a repeated operand. It ends with
the unrestricted signed address estimate at $1/76$.

These are **reference** risks. A state selected from the evaluation
history can depend on all the primitive draws. To apply the bounds to
it one still needs a distribution comparison, such as the first-merger
estimate for self-NAND. The all-zero digit case requires its own bound.

##### Averaging the address and rotation costs on the same secret

[**Mixed.address** and **repeated**](../FormalProof4FHE/TFHE/PBSMixedAddress.lean)
sharpen the joint address bounds above to **$2^{-236}$** for two
arbitrary fixed states and **$2^{-237}$** for a repeated state with
a common intended bit. The event still includes activity of the key,
both operands within $1/42$, and a nonzero switch request. These
probabilities are unconditional measures of the stated intersections.

The switch price has two signed exponential terms. For binary
weight $L$ and ternary suffix weight $U$, the part of each log price
that depends on the key is

$$
 p(L-315)+r(U-788/3),\qquad p\in\{0,5/128\},\quad r=5/64.
$$

[**Mixed.split**](../FormalProof4FHE/TFHE/PBSMixedMoment.lean)
adds this term to the preceding rotation log cost before averaging.
For a rotation coefficient $g$ on $H=L+U$, replace $g$ by $g+r$,
add $(p-r)L$ and subtract $315p+788r/3$.
The [averaged moment](../FormalProof4FHE/TFHE/PBSMixedMean.lean)
uses the ternary and binary laws in that order. This removes the
$2^{33}$ worst-case multiplier on the retained terms.
[**Mixed.for_key**](../FormalProof4FHE/TFHE/PBSMixedKey.lean)
keeps the ring mask and rotation errors fixed when charging the
new switch operation. The finite FFT bound and the digit energy
bound apply to the same rotation.

The [24 cuts](../FormalProof4FHE/TFHE/PBSMixedTable.lean)
begin at $1/42$ turn and end at $1/147$. Each band carries its own
tilt and energy cutoff. [**Mixed.layers**](../FormalProof4FHE/TFHE/PBSMixedSchedule.lean)
sums the verified costs once for a repeated state or twice for
two states. The shared-table exception enters once, outside the sum.

[**Mixed.pair_bound** and **self_bound**](../FormalProof4FHE/TFHE/PBSMixedActive.lean)
also include the all-zero switch request and the new rotation.
For this step the input states are averaged over the uniform
reference pair or a uniform diagonal, respectively. For an active
binary key and incoming errors within $1/42$, the reference
probability of these conditions together with an output miss is at
most $2^{-197},2^{-177},2^{-159},2^{-143}$ for denominators
$42,44,46,48$ in order. These estimates retain all secret weights.
They do not yet bound the distribution of states reached by adaptive
evaluation. The comparison for those states remains a separate step.

##### Choosing the signed moment and energy cutoff together

[**Dyadic.centered**](../FormalProof4FHE/TFHE/PBSDyadicGrid.lean)
proves, for $m=2^k$ and any real $x$,

$$
  m^{-1}\sum_{j=0}^{m-1}\exp(x(j-(m-1)/2))
  \le \exp(x^2(m^2-1)/24).
$$

Split the sum into halves and bound the resulting hyperbolic cosine
at each step. The powers of two come from a permutation of actual
ring masks. No continuous approximation to the rounding law is needed.

For displacement $d$ in word units, grid spacing $h$ and scaled
moment parameter $x$, the resulting log cost is

$$
  P(x,h,d)=x(h/2+2d)+x^2(16384^2-h^2)/24.
$$

Choose an integer $1\le t\le14000$. The mask uses
$P(32t/(31\cdot2^{32}),8,26)$ and the body uses
$P(32t/2^{32},256,34)$. The wider displacement at the initial step
still fits the half unit reserved for that purpose. The
[combined moment](../FormalProof4FHE/TFHE/PBSDyadicForecast.lean)
uses weights $31/32$ and $1/32$ on the same draw. The mask
coefficient, body and row errors are projected along the realized
rotation. [**Dyadic.joint_mean**](../FormalProof4FHE/TFHE/PBSDyadicPremium.lean)
averages over the two secret weights with their common prefix.

The [cutoff](../FormalProof4FHE/TFHE/PBSDyadicEnergy.lean) for one
polynomial over 630 steps is the rational number

$$
  24576(128/3 + 630\cdot14.333 + (n+3)\cdot0.693147181).
$$

[**Dyadic.discard**](../FormalProof4FHE/TFHE/PBSDyadicCut.lean)
charges at most $2^{-n}$ per starting cell for omitted steps and any
of the six energy violations, for $n\le1003$. The threshold used on
retained paths includes all six polynomials.

[**Dyadic.checked**](../FormalProof4FHE/TFHE/PBSDyadicNumeric.lean)
validates each choice by rational arithmetic. The following
[reference bounds](../FormalProof4FHE/TFHE/PBSDyadicTable.lean)
include both signs and all 511 in-window initial cells.
They are for the rotation contribution alone, before paying for
address exits and selection of the rotation request by the circuit.

| Radius | Moment $t$ | Cutoff bits $n$ | Rotation risk at most |
|---|---:|---:|---:|
| $1/42$ | 12951 | 199 | $2^{-183}$ |
| $1/43$ | 12631 | 189 | $2^{-173}$ |
| $1/44$ | 12324 | 180 | $2^{-163}$ |
| $1/45$ | 12029 | 171 | $2^{-155}$ |
| $1/46$ | 11746 | 163 | $2^{-146}$ |
| $1/47$ | 11473 | 155 | $2^{-139}$ |
| $1/48$ | 11209 | 148 | $2^{-132}$ |
| $1/50$ | 10709 | 135 | $2^{-119}$ |
| $1/52$ | 10244 | 124 | $2^{-107}$ |
| $1/55$ | 9604 | 109 | $2^{-92}$ |
| $1/64$ | 8012 | 77 | $2^{-60}$ |
| $1/66$ | 7713 | 72 | $2^{-54}$ |
| $1/72$ | 6908 | 59 | $2^{-41}$ |

##### Two sufficient merger estimates for all chain lengths

[**Renewal.reference**](../FormalProof4FHE/TFHE/PBSRenewalReference.lean)
combines the improved switch and signed rotation estimates. In the
self-NAND argument, the previous reference bill can now be replaced by

$$
 B(d,t,n) = 2^{-2075} + 545/2^{200} + B_R(d,t,n).
$$

Here $B_R$ is the rotation cost from the preceding table. Two
different sufficient tests are available for $G=g+1$ gates. Each
yields the joint bound $G/2^{40}$ under the original primitive laws.

* [**Renewal.chain42** through **chain48**](../FormalProof4FHE/TFHE/PBSRenewalChains.lean)
  require $\sum_{j<i}H_{j+1}\le i h$ for every
  $i<\min(g,2^{40})$. The first merger $H_0$ is already bounded by
  8,357. [**Renewal.up_to**](../FormalProof4FHE/TFHE/PBSRenewalLadder.lean)
  gives $I_g\le 8357g+g^2h/2$ for $g\le 2^{40}$.
  A large individual $H_j$ can therefore be offset by smaller earlier
  terms. The first numeric column below limits the **average scaled**
  cost. Divide by $N$ for the corresponding probability bound.
* [**Renewal.once42** through **once48**](../FormalProof4FHE/TFHE/PBSRenewalOnce.lean)
  use just $p=\Pr[F_{2^{40}-3}(K,x)=F_{2^{40}-3}(K,y)]$ **without**
  any stopping test, at the same key and input bit. This is the final
  predecessor index needed for a nontrivial joint bound. Equal states
  remain equal, so $Np$ bounds every earlier stopped second moment.
  [**Renewal.from_terminal**](../FormalProof4FHE/TFHE/PBSRenewalHorizon.lean)
  works at a shorter horizon too, for example at index $G-2$ for
  a specified chain of $G\ge2$ calls.

| Strict radius | Sufficient $h$ | Alternative upper bound on $p$ |
|---|---:|---:|
| $1/42$ | 18,370,042,142,555,897,855 | $2^{-6839}$ |
| $1/44$ | 17,592,185,974,655 | $2^{-6859}$ |
| $1/46$ | 134,217,727 | $2^{-6876}$ |
| $1/48$ | 8,191 | $2^{-6890}$ |

**Open.** Neither sufficient test has been proved in general. In
particular, $2^{-6839}$ is a target for the second test. The
primitive sampler laws remain unchanged. At $G\ge2^{40}$ the target joint inequality follows from
probability being at most one. That observation gives no local renewal
claim for a gate reached at such a depth.

##### Working backward from the first failure

For a frame $z$ and a fixed key $k$, write $T_k z$ for the self-NAND
successor. Let $A_k$ consist of frames with active key and output
within the requested strict radius of one of the two bits. For $d\ge42$
the bit is unique. In $B_k\subseteq A_k$ the successor misses the
radius of the intended next bit. Write

$$
 U_0=\varnothing,\qquad U_{i+1}=B_k\cup(A_k\cap T_k^{-1}U_i),
 \qquad L_i=U_{i+1}\setminus U_i .
$$

[**Backward.exact_chain**](../FormalProof4FHE/TFHE/PBSBackwardVisit.lean)
shows that for an active key and accurate first NAND, a failure among
$g+1$ outputs is **equivalent** to the first frame belonging to $U_g$.
In particular a cycle of safe states never contributes to any $U_g$,
even if many paths merge into it.

Use $\rho(S)=\mathbb E_k |S_k|/N$ for the average fraction of the
frame space. Let $D_k(z)$ count the predecessors of $z$ in
$A_k\setminus B_k$. The actual starting frame assigns at most
$2786/N$ to each point at fixed key.
[**Backward.initial**](../FormalProof4FHE/TFHE/PBSBackwardEntry.lean)
therefore gives joint failure at most
$2^{-630}+2^{-63}+2786\rho(U_g)$.
A [signed identity](../FormalProof4FHE/TFHE/PBSBackwardDrift.lean)
for the first-hit layers gives

$$
 \rho(L_i)=\rho(B)+
 \mathbb E_k\frac1N\sum_{z\in U_i} (D_k(z)-1).
$$

A state without allowed predecessors contributes $-1$. A state
with one predecessor contributes zero. Replacing the signed term by
a positive part loses this cancellation. The same masks, errors and
key occur in both factors.

One number covers all nontrivial lengths. With $M=2^{40}$ put
$C=\sum_{i<M}\rho(L_i)/(i+1)$. Then $\rho(U_g)\le gC$ for $g\le M$.
Conversely if $\rho(U_g)\le gb$ throughout this interval, then
$C\le H_M b\le41b$ by [summation by parts](../FormalProof4FHE/TFHE/PBSBackwardSharp.lean).
This comparison concerns the **uniform frame count**, before the
entry estimate for the actual primary distribution.

The first two layers have [unconditional bounds](../FormalProof4FHE/TFHE/PBSBackwardSecond.lean).
The second uses the same-key predecessor moment at most 6,964.

| Radius | $\rho(L_0)$ at most | $\rho(L_1)$ at most |
|---|---:|---:|
| $1/42$ | $2^{-211}$ | $2^{-99}$ |
| $1/44$ | $2^{-195}$ | $2^{-91}$ |
| $1/48$ | $2^{-160}$ | $2^{-73}$ |

[**Backward.trimmed**](../FormalProof4FHE/TFHE/PBSBackwardTrim.lean)
separates these terms. It gives
$C\le41(\rho(L_0)+\rho(L_1))+R$ where

$$
 R = \mathbb E_k \frac1N\sum_z (D_k(z)-1)
     \sum_{i<M}\frac{\mathbf 1\{z\in U_i\setminus B_k\}}{i+1}.
$$

[**Backward.later42, later44 and later48**](../FormalProof4FHE/TFHE/PBSBackwardNumbers.lean)
each require just $R\le11/2^{55}$ at the chosen radius for
$G/2^{40}$ jointly at **every** length $G$. No condition on full
history rank or on the mass of safe attractors is used. The bound on
$R$ is open. Only states from which the first failure is still at
least one move away and within the finite horizon contribute to it.

##### Following the switched body and mask together

In the linked proof the permutation at a gate preserves all earlier
requests. Hold the starting table fixed and let $v$ be the switched
mask before this permutation. The [translated mask](../FormalProof4FHE/TFHE/PBSCellShiftSplit.lean)
has the form $v+4\lfloor u/4\rfloor$ with 16-bit wraparound.
Write $y=4\lfloor v/4\rfloor+u$, $d=v\bmod 4$ componentwise and
$z=4\lfloor y/4\rfloor$. The new mask is $z+d$. Its rounded mask
angles equal those of $y$, with the bins 0 and 2,048 kept separate.
Its signed correction is $C(z)+\sum_i d_i$, where $C$ sums all
centered residues modulo 32. In particular $C(z)$ is even.

The switched body also changes. Let $b$ be its value before the
permutation, $s$ the binary secret and
$x=b-\langle s,4\lfloor v/4\rfloor\rangle$ modulo $2^{16}$.
The [new body](../FormalProof4FHE/TFHE/PBSCellShiftCarry.lean)
is $x+\langle s,z\rangle$ modulo the same modulus. Put

$$
 j=-\left\lfloor\frac{x-\lfloor(\sum_i d_i)/2\rfloor+15}{32}\right\rfloor,
 \qquad
 J_k(y)=k-\left\lfloor\frac{\langle s,z\rangle-C(z)/2}{32}\right\rfloor
 \pmod {2048}.
$$

The [division toward zero proof](../FormalProof4FHE/TFHE/PBSCellShiftRound.lean)
includes negative corrections. Its one-unit ambiguity and the two
remainders modulo 32 add to at most 63. Thus the
[actual output](../FormalProof4FHE/TFHE/PBSCellShiftOutput.lean)
is one of the two rotations on $y$ starting in $J_j(y)$ or
$J_{j-1}(y)$. The offset $j$ may depend on the entire history
before the permutation. It is fixed throughout this mask average.

For any fixed function $J$ of the mask, use a comparison rotation
starting in $J(y)$. In the [last-row calculation](../FormalProof4FHE/TFHE/PBSCellShiftVariable.lean)
a distinct row contributes at most $c+2^{-8169}$. Only the
equal-row term requires a sum over starting cells. Each summand
has the factor $1/2048$ for matching its last angle. This gives

$$
 c+2^{-8169}+2^{-6919}+\frac{2048}{2047}(c+2^{-8169}).
$$

For both a single and a doubled operand use
[width 22,136](../FormalProof4FHE/TFHE/PBSCellShiftGrid.lean)
and $c=(174/2^{25})^{394}$. The
[second moment times the volume per entry](../FormalProof4FHE/TFHE/PBSCellShiftDensity.lean)
is at most $(867/1000)2^{-5465}$. If $f_k$ counts hits at $J_k$,
then $(f_j+f_{j-1})^2\le2\sum_k f_k^2$. This handles the adaptive
choice of $j$. The [mean squared rate](../FormalProof4FHE/TFHE/PBSPriorityMean.lean)
for a list of size at most $y$ is therefore at most
$E(y)=y(867/1000)2^{-5453}$. All comparisons use the same ring
tape. The offsets serve only to count possibilities in the proof.

##### Counting adjacent lowest digits together

There are 394 suffix words. Each supplies seven base-four digits
after the stock offset and rounding. At a stalled request, the
selected magnitude-two tags determine all remaining such tags.
[Only the six higher digits](../FormalProof4FHE/TFHE/PBSBundleRecovery.lean)
need to be recovered exactly. The lowest digit is either $-2$ or
one of $-1,0,1$. These last three occupy consecutive intervals of
width $B=262144$ in the shifted word. Enlarging that block just once
by the counting shift of width $w=22136$ saves two overlaps.

| Lowest site | Sum of interval widths for a fixed higher record | Previous number of labels |
|---|---:|---:|
| Selected | $(B+w)+(3B+w)=1092848$ | 4 |
| Unselected | at most $3B+w=808568$ | 3 |

Both rows cost at most 273212 per previous label. The
[weighted product](../FormalProof4FHE/TFHE/PBSBundleMass.lean)
sums over the recorded choices. An unselected site may use
different blocks for different records. The proof uses its larger
width and retains the start determined by that record.
[Containment](../FormalProof4FHE/TFHE/PBSBundleWindow.lean) holds
modulo $2^{32}$ for a single operand and for a doubled operand.
The ratio of the new bound to the separate-window bound is at most

$$
 \left(\frac{273212}{284280}\right)^{394}
 \le \rho=\frac{673}{1000\cdot2^{22}}.
$$

This saves more than 22 bits in the **squared stall rate**.
[The weighted inequality](../FormalProof4FHE/TFHE/PBSBundleShift.lean)
holds at fixed ring tape and fixed row errors with any nonnegative
weight on the prior requests. It uses the original switch-mask
permutation. No independence between the 394 actual words is
assumed. The product is a volume in the comparison space.
The separate bound for a lost stride-four translation is unchanged.

##### Charging the observed number of eliminations

The [linked table](../FormalProof4FHE/TFHE/PBSCascadeTable.lean),
[smaller budgets](../FormalProof4FHE/TFHE/PBSCascadeJoint.lean)
and [branching cases](../FormalProof4FHE/TFHE/PBSOpeningTable.lean)
bound the **joint** probability of a wrong bit or a violation of
the strict radius at any output. They use one shared evaluation
key, the stated primitive laws and the word arithmetic model.
They require no condition on the overlap of long trajectories.

| Opening gates with arbitrary wiring | Maximum total $G$ | Radius in turns | Joint failure |
|---:|---:|---:|---:|
| 1 | 5,324 | $1/83$ | $G/2^{40}$ |
| 1 | 5,323 | $1/84$ | $G/2^{40}$ |
| 1 | 5,322 | $1/85$ | $G/2^{40}$ |
| 1 | 5,316 | $1/86$ | $G/2^{40}$ |
| 1 | 5,321 | $1/83$ | $G/2^{41}$ |
| 1 | 5,320 | $1/84$ | $G/2^{41}$ |
| 1 | 5,317 | $1/85$ | $G/2^{41}$ |
| 1 | 5,294 | $1/76$ | $2^{-40}$ |
| 1 | 5,293 | $1/77$ | $2^{-40}$ |
| 1 | 5,289 | $1/78$ | $2^{-40}$ |
| 2,048 | 5,316 | $1/84$ | $G/2^{40}$ |
| 2,048 | 5,315 | $1/85$ | $G/2^{40}$ |
| 2,048 | 5,309 | $1/86$ | $G/2^{40}$ |
| 1,994 | 5,287 | $1/76$ | $2^{-40}$ |
| 1,994 | 5,286 | $1/77$ | $2^{-40}$ |
| 1,994 | 5,282 | $1/78$ | $2^{-40}$ |

Each operation after the opening uses the preceding result on at
least one side. Any earlier wire can be the other operand, including
the preceding result again. For the branching rows the opening length
is counted before caching and the total after caching. The
[proof of preservation](../FormalProof4FHE/TFHE/PBSOpeningCache.lean)
uses the fact that a cache hit before the linked part frees a position
in the opening. The same theorems can be applied directly to the
compressed graph.

Use the [binary pivot construction](#counting-magnitude-two-slots-first),
[the coupled cell estimate](#following-the-switched-body-and-mask-together)
and the [grouped interval bound](#counting-adjacent-lowest-digits-together).
Let $h$ be the number of successful binary eliminations in the
first $m$ switch requests. Call the history clear when all its
stride-four translations exist. Write

$$
 E(y)=y(867/1000)/2^{5453},\quad
 W_j=\rho\,2^{5516}(3/4)^{2758-j},\quad
 S_j(m)=2^m(3/2)^{2758-j}.
$$

Let $a$ be the opening length with $a\ge1$. Count stalls at heights
**at most** $j$ only after the opening. On a clear history with
$h\le j$, at least $m-j-a$ such stalls have occurred.
At request $i+1$ the height cannot exceed $i$. The
[earlier, smaller lists](../FormalProof4FHE/TFHE/PBSCascadeDecay.lean)
allow a factor $(7/8)^{(j-i)_+}$ on the square root of the
stall cost. Their sum through $m\ge j$ is at most $m-j+7$.
Consequently the [second factorial moment](../FormalProof4FHE/TFHE/PBSCascadeMoment.lean)
is at most $(m-j+7)^2E(W_j)$, including all shared-tape correlations.
For $m\ge L\ge2662+a+2$ and $0\le j\le2662$ this yields

$$
 \Pr[\text{clear},\ h\le j]\le vE(W_j)
 \quad\text{for}\quad
 v\ge\left(\frac{L-2662+7}{L-2662-a-1}\right)^2.
$$

**Using every additional elimination.** At fixed switch and ring
tables, put $D_j=(2/3)^{(\min(h,2662)-j)_+}$. For $j<2662$,

$$
 D_j=\tfrac13\mathbf1_{h\le j}+\tfrac23 D_{j+1}.
$$

Since $E(W_{j+1})=\tfrac43 E(W_j)$ and $E(W_{2662})\ge1$, a
[backward induction](../FormalProof4FHE/TFHE/PBSCascadeAverage.lean)
gives $\mathbb E[\mathbf1_{\rm clear}D_j]\le3vE(W_j)$.
On a clear history with $h\ge k$, the list of possible interruptions
now has size at most $D_k S_k(m)$. The
[permutation used to count the next request](../FormalProof4FHE/TFHE/PBSCascadeLocal.lean)
preserves the earlier requests, their height and all the earlier
translation tests. This is why the observed height may be used.
[Cauchy–Schwarz on the same draw](../FormalProof4FHE/TFHE/PBSCascadeRisk.lean)
bounds the next interruption by $\sqrt{3vE(W_k)E(S_k(m))}$.

For $G\ge L$ the total charge for losing a shift is at most

$$
 B_L + vE(W_{k-1}) + \frac{140}{41}\sqrt{3vE(W_k)E(S_k(G-1))}.
$$

Here $B_L$ pays for interruptions through the initial $L$ gates.
For linked lists use the [initial cell count](#counting-the-last-unequal-gadget-row)
with $L=5050$, $v=101/100$, $k=G-2735$ at the tabulated endpoints.
For a branching opening include its [graph charge](#branching-prefixes-and-linked-continuations)
and use the table values $k=G-2740$ and $(L,v)=(5150,33)$ or $(5100,31)$
for the two opening sizes.
The [rational comparison](../FormalProof4FHE/TFHE/PBSCascadeNumbers.lean)
adds the primitive exclusions and the separate local error charge
before checking the budget. Failure of this calculation at 5,325
linked gates gives no lower bound on actual NAND failure. The method
still relies on translations of the full history.

##### A single weighted count of stalls

The [linked bounds](../FormalProof4FHE/TFHE/PBSTaperTable.lean),
[smaller budgets](../FormalProof4FHE/TFHE/PBSTaperJoint.lean) and
[branching bounds](../FormalProof4FHE/TFHE/PBSRampTable.lean)
use the same opening and caching conventions as above. Every row
bounds failure anywhere in the indicated sequence, under one
stock evaluation key. The radius is strict.

| Arbitrary opening | Maximum total $G$ | Radius in turns | Joint failure |
|---:|---:|---:|---:|
| 1 | 5,327 | $1/82$ | $G/2^{40}$ |
| 1 | 5,326 | $1/84$ | $G/2^{40}$ |
| 1 | 5,325 | $1/85$ | $G/2^{40}$ |
| 1 | 5,319 | $1/86$ | $G/2^{40}$ |
| 1 | 5,324 | $1/83$ | $G/2^{41}$ |
| 1 | 5,323 | $1/84$ | $G/2^{41}$ |
| 1 | 5,320 | $1/85$ | $G/2^{41}$ |
| 1 | 5,297 | $1/76$ | $2^{-40}$ |
| 1 | 5,296 | $1/77$ | $2^{-40}$ |
| 1 | 5,292 | $1/78$ | $2^{-40}$ |
| 2,048 | 5,319 | $1/84$ | $G/2^{40}$ |
| 2,048 | 5,318 | $1/85$ | $G/2^{40}$ |
| 2,048 | 5,311 | $1/86$ | $G/2^{40}$ |
| 1,994 | 5,290 | $1/76$ | $2^{-40}$ |
| 1,994 | 5,289 | $1/77$ | $2^{-40}$ |
| 1,994 | 5,284 | $1/78$ | $2^{-40}$ |

Keep $E,W,S$ from the preceding argument. Weight a stall at height
$h\le2662$ after the opening by $\sqrt{w(h)}$ with
$w(h)=(3/4)^{(h-k)_+}$. The [normalization](../FormalProof4FHE/TFHE/PBSTaperScale.lean)
$w(h)W_h\le W_{\min(k,m)}$ holds after $m$ requests.
The [weighted second factorial moment](../FormalProof4FHE/TFHE/PBSTaperMoment.lean)
through $L$ requests is at most $(L-k+7)^2 E(W_k)$. This counts
ordered pairs of different stalls. It uses the same permutation of the
switch table at fixed ring masks and errors, with the sum of all
earlier weights preserved. On a clear history ending at height
$h\le2662$, at least $N=L-2662-a$ stalls contribute. Monotonicity
makes [each pair worth at least $w(h)$](../FormalProof4FHE/TFHE/PBSTaperLower.lean).
This gives one bound for the expected weight over all such heights.

For the continuation set $D(h)=(2/3)^{(\min(h,2662)-k-1)_+}$.
[Assign cost one](../FormalProof4FHE/TFHE/PBSTaperPotential.lean)
after any interruption or at $h\le k$. Above $k$ on a clear
history the cost is $(1-b)(3/4)D(h)$. Take $b=1$ at the end and
replace $b$ by $29b/41$ at each step backward. For an interruption
rate bounded by $\sqrt{D(h)}\,x$ after translation, use
[the square inequality](../FormalProof4FHE/TFHE/PBSTaperDebit.lean)
$$
 \sqrt{D(h)}\,x\le (9b/41)D(h)+41x^2/(36b).
$$
The first term is the change in cost. The second uses
$\mathbb E_R x^2\le E(S_{k+1}(m))$. Since $S$ doubles at each step,
[the remaining charges sum](../FormalProof4FHE/TFHE/PBSTaperExpectation.lean)
with ratio $41/58$ backward. Including the through-$L$ charge $B_L$,
the [whole interruption bound](../FormalProof4FHE/TFHE/PBSTaperStock.lean) is
$$
 B_L+\frac{(L-k+7)^2 E(W_k)}{N(N-1)}
 +\frac34 (2/3)^{2662-k-1}+\frac{1189}{306} E(S_{k+1}(G-1)).
$$
The [rational checker](../FormalProof4FHE/TFHE/PBSTaperCode.lean)
adds the primitive exclusions and local error costs separately.
It uses $k=G-2735,L=5050$ at the linked endpoints and
$k=G-2740,L=5150$ or $5100$ for the two opening lengths.
This improves the unconditional range. It still charges loss of a
translation even when every later NAND is accurate.

##### Counting first frames with the switched body

For a single encrypted input read twice, fix the bit, stock evaluation
key and twiddles. For **each** frame $z$, the
[primary probability](../FormalProof4FHE/TFHE/PBSPolarDensity.lean)
of $z$ is at most $311/N$, where $N=2048\cdot2049^{630}$. The
earlier $2786/N$ estimate used only the angles.

A [permutation of the primary mask](../FormalProof4FHE/TFHE/PBSPolarShift.lean)
by $-32768v_i$ at each prefix position translates the switched mask
by $v$ and changes the body by $\langle s,v\rangle$ modulo 65536.
Fix the rounded angles. For a 16-bit mask word $u_i$ put
$l_i=(u_i+16)\bmod 32$. Use $l_i$ when the secret bit is one and
$31-l_i$ when it is zero. These digits together with the angles
recover the whole switched mask, including at the two endpoint bins.

The difference between two such digit sums is twice the difference
of the secret dot products minus the change of the correction sum.
Equal initial cells allow the corrected bodies to differ by at most
31 modulo 65536. Truncation toward zero of each half correction
costs at most one after doubling. The [two sums therefore differ
by at most 64](../FormalProof4FHE/TFHE/PBSPolarCell.lean) since the
sums range only from 0 to 19530. So every fiber fits in a single
interval of 65 consecutive sums.

The [exact largest count](../FormalProof4FHE/TFHE/PBSPeakInterval.lean)
is the coefficient of $X^{9797}$ in

$$
 (1+X+\cdots+X^{64})(1+X+\cdots+X^{31})^{630}.
$$

Lean proves unimodality under each convolution. Evaluation at
$2^{3157}$ packs all the coefficients without carries because the
total count is $65\cdot32^{630}$. Kernel reduction verifies that
the largest count times 2786 is at most $311\cdot32^{630}$.
Only a comparison count uses the full box of digits. No assumption
on the distribution of their sum is needed.

For $42\le d\le55$ the [joint bound](../FormalProof4FHE/TFHE/PBSPolarPrices.lean)
for $G\ge1$ self-NAND gates is now $2^{-630}+2^{-114}+311P(G-1)$,
using the backward estimate $P$ below. This gives $2^{-84}$ through
4,876 gates, $2^{-64}$ through 4,982, $2^{-60}$ through 5,001
and $2^{-40}$ through 5,097. The [linked bounds](#charging-the-observed-number-of-eliminations)
already cover longer prefixes. The benefit here is that
[Polar.every](../FormalProof4FHE/TFHE/PBSPolarBudget.lean) gives
$G/2^{40}$ at **every** length if the signed late contribution obeys

$$
 R_{5000}\le \frac{1}{311\cdot2^{40}}-\frac{29}{2^{68}}.
$$

The admissible upper bound is almost nine times larger than the one
below. Bounding $R_{5000}$ itself remains open.

##### Starting the backward search from the shared ring table

For every $42\le d\le55$, the new estimates apply to
[the backward first-hit sets](#working-backward-from-the-first-failure).
Here $U_g$ tests the next $g$ transitions of one self-NAND chain.
The frame count uses an independent **index** for the first frame in
the finite sum. It introduces no randomness into an encryption or
an evaluation.

| Maximum $g$ | Bound for $\rho(U_g)$ |
|---:|---:|
| 4,800 | $2^{-92}$ |
| 5,000 | $2^{-68}$ |
| 5,100 | $2^{-47}$ |

[The starting ciphertext](../FormalProof4FHE/TFHE/PBSRevisitPath.lean)
is reconstructed on the same ring table and with the same row errors
used by every later call. A replay lemma identifies the full ciphertext
at each step, including the mask. A switch input in
[the list comparison](../FormalProof4FHE/TFHE/PBSRevisitShift.lean)
can now be a function of that ring tape. The entry cost for a zero
switch request is at most $2^{-2075}$ by the uniform frame count.

Starting within $1/d$ turn implies starting within $1/42$ turn.
The first transition asks for $1/55$ turn. The
[diagonal comparison](../FormalProof4FHE/TFHE/PBSRevisitStart.lean)
costs at most $2^{-124}$ including both bit choices. Every subsequent
successful step maintains this stricter margin. In the
[address calculation](../FormalProof4FHE/TFHE/PBSRevisitAddress.lean)
the operand is a computed tree, so the comparison ciphertext can be
reconstructed using the parent frame without access to the subtrees.
The [rotation calculation](../FormalProof4FHE/TFHE/PBSRevisitRotation.lean)
retains the ring and row dependence of the actual tree.
A local miss on a covered transition costs at most $2^{-105}$ jointly
with the tests that admit it. This is an unconditional event bound.

[Revisit.bound](../FormalProof4FHE/TFHE/PBSRevisitDanger.lean) gives,
for $g\le5517$ and $m=\max(0,g-1)$,

$$
 \rho(U_g)\le P(g)=2^{-2075}+
 \frac{63}{1000}\frac{209}{28}\,2^{40}
 (181/209)^{5516-m}+2^{-124}+2^{-896}+g2^{-105}.
$$

**Actual encrypted input.** The one-gate hybrid correction is zero
because the suffix is empty. [Beyond.head](../FormalProof4FHE/TFHE/PBSBeyondEntry.lean)
bounds its contribution by $2^{-114}$ through $1/55$ turn.
The initial density comparison gives $2^{-630}+2^{-114}+2786P(G-1)$
for a nonempty chain of $G$ gates. The
[checked endpoints](../FormalProof4FHE/TFHE/PBSBeyondPrices.lean)
are $2^{-81}$ jointly through 4,873 gates, $2^{-64}$ through 4,966
and $2^{-56}$ through 5,005.

**The remaining signed count.** For an arbitrary cutoff $m$, set
$V_{m,i}=U_i\setminus U_m$. Whenever $i\ge m$,
[the layer identity](../FormalProof4FHE/TFHE/PBSBeyondDrift.lean) is

$$
 \rho(L_i)=\rho(L_m)+
 \mathbb E_k\frac1N\sum_{z\in V_{m,i}}(D_k(z)-1).
$$

Write $R_m$ for the sum of the signed terms with weights $1/(i+1)$
over $0\le i<2^{40}$. Since $V_{m,i}$ is empty for $i\le m$ and
each of the first $m+1$ layers has mass at most $\rho(U_{m+1})$,
the [discounted cost](../FormalProof4FHE/TFHE/PBSBeyondTail.lean)
is at most $29\rho(U_{m+1})+R_m$. At $m=5000$ the **5,001**-transition
bound is still $2^{-68}$. Thus [Beyond.every](../FormalProof4FHE/TFHE/PBSBeyondStock.lean)
requires only

$$
 R_{5000}\le \frac{1}{2786\cdot 2^{40}}-\frac{29}{2^{68}}
$$

for the actual joint guarantee $G/2^{40}$ at all lengths.
This inequality is open. The omitted states have already been paid
for under the primitive law. No distribution on the later states
is assumed.

##### A ceiling for four discarded-bit shifts

[`Reserve.limit`](../FormalProof4FHE/TFHE/PBSReserveBound.lean)
bounds the number of successful current-request tests in a single
chronological log by **6,895**. This permits arbitrary gaps and
arbitrary choices of the touched positions. It counts even the tests
that have no requirements on the producers of the operands.

Write $H$ for the number of successful tests and $M$ for the number
of earlier requests still admitting an isolated unit shift. Lean
constructs a family of $16^a$ directions distinguished by their
responses to the prefix, such that $16H+4M\le 5a$.

* A new isolated unit response can transmit four base-16 digits,
  while increasing $H$ and $M$ by at most one each.
* Otherwise, suppose $l$ earlier positions lose their isolated
  unit shifts. If $l\ge4$, the decrease in $4M$ already pays for
  one success. If $l<4$, some stage $i\le l$ touches no lost
  position. The [restoration lemma](../FormalProof4FHE/TFHE/PBSReserveSurvivor.lean)
  subtracts a direction still available after this request, leaving
  its current gain unchanged and all earlier responses fixed. This
  encodes $4-i$ new digits.

The whole direction table has $5516$ coordinates of four digits
each, so $a\le4\cdot5516$. [`Reserve.self_chain`](../FormalProof4FHE/TFHE/PBSReserveObstruction.lean)
specializes the deterministic bound to the actual primitive experiment.
From length 6,896 onward, the probability of *some unsuccessful test*
is one, even allowing any number of candidate sites. This gives no
lower bound on the probability of a **first radius miss** there. It
rules out proving the long-run result by bounding the probability of
any test failure on the full log. Slicing, coarser observations and
direct bounds on failures have different proof obligations.

##### Dependent feedback on a repeated bootstrap output

In this fixed 29-gate example, gates 1 through 28 each apply NAND
to two copies of the corresponding primary ciphertext. Gate 29 reads
the output of gate 1 twice. All share one key. For any plaintext
vector and primitive laws, [`Panel.stock_mass`](../FormalProof4FHE/TFHE/PBSPanelLaw.lean)
proves

$$\Pr[\texttt{Panel.event}]\ \ge\ (1-2^{-47})/|\mathrm{MasksIn}(28)|>0.$$

On this event, **every** direction preserving all 28 earlier switch
responses exactly has zero response at the last request. Nevertheless,
`Pinned.passes` holds for that request and its producer using four
fixed positions. [`Panel.at42`, `at44`, `at48`](../FormalProof4FHE/TFHE/PBSPanelRepeat.lean)
bound the probability of this event **and** a first miss at gate 29 by
$2^{-149}$, $2^{-151}$, $2^{-115}$ at $1/42$, $1/44$, $1/48$
respectively. Each uses the corresponding prefix radius and the
repeated-operand estimate, with a $2^{44}$ factor for four cells.

The construction proves reachability under the original input law.

1. A designated first input mask gives an active request using just one
   suffix position. At fixed secret and error words the resulting
   doubled output has fewer than 920 zero digits except on mass at
   most $2^{-47}$ over the original ring and switch tables. Thus at
   least 263 suffix positions carry a nonzero digit.
2. Group the suffix words into 27 sets with an active digit in each
   away from the designated position. The other 27 primary masks
   can match selected groups of the output, with zero words elsewhere.
   The [matrix identities](../FormalProof4FHE/TFHE/PBSPanelMatrix.lean)
   use thirteen pairs of groups and one remaining group. They give
   a linear relation and four shifts with gains $1,16,256,4096$.
3. The proof counts at least one matching input tuple for each such
   draw. [`Panel.rearrange`](../FormalProof4FHE/TFHE/PBSPanelLaw.lean)
   integrates in the original product law. The program is fixed and
   the inputs are sampled before execution. No input is deliberately
   matched to an output during evaluation.

The lower bound concerns membership in the class, irrespective of
success or failure. It says little about a typical long chain. This
example separates full chronological history tests. Slicing out
unrelated operations is also possible for this particular program.

##### A reachable dependent history

[`Stair.positive`](../FormalProof4FHE/TFHE/PBSStairMass.lean)
gives a strict separation between two ways of counting switch masks
in the stock experiment. For each bit vector, take 14 NAND gates.
Gate $j$ reads primary $j$ twice, with both register indices $2j$.
A positive-mass set of original input masks gives the following result
for **every** switch table.

Write $x_i$ for the direction coordinate on the bottom switch row
and first slot of suffix $i$. The first 13 requests respond by
$x_j-\sum_{i<j}x_i$. The last responds by $\sum_{i<13}x_i$.
The actual 32-bit primary mask words $0,2^{17},2^{32}-2^{17}$
give coefficients $0,1,-1$ after the two copies are negated and
added. The proof checks all seven switch rows.

If all earlier responses are fixed, the last must be fixed as well.
But adding one to response $j$ alone adds $2^{12-j}$ to the last.
Thus positions 12, 8, 4 and 0 supply the four successive digits.
`Pinned.passes` holds for these four positions and the full-history
linear shift fails, even for stride 16. The specified mask tuple has
probability $1/|\mathrm{MasksIn}(14)|$. This is an existence result.
It gives neither a decryption failure nor a lower bound on the typical
fraction of histories covered.

##### First misses covered by changes to earlier low bits

For a fixed NAND program of length $G$, let $B$ be the probability
that some output misses the specified strict radius around the correct
bit. All gates use one evaluation key. The theorems in
[`PBSPinnedStock`](../FormalProof4FHE/TFHE/PBSPinnedStock.lean)
give a two-sided bound

$$R \le B \le R + G 2^{-r}.$$

$R$ is `Pinned.remainder`, the sum of the masses of **first** misses
where the usual input and secret guards hold but the test below fails.
The events for different positions are disjoint. A successful gate that
fails the test does not add to $R$. Excluded inputs and keys are charged
in $G2^{-r}$. No conditional probability given the earlier successes
is asserted.

| Earlier cells available to the proof at each gate | Maximum $G$ | $r$ at $1/42$ | $r$ at $1/44$ | $r$ at $1/48$ |
|---|---:|---:|---:|---:|
| Two chosen from the realized prefix | $2^{40}$ | 88 | 82 | 46 |
| Four chosen from the realized prefix | 8192 | 94 | 88 | 52 |
| Six chosen from the realized prefix | 8192 | 46 | | |
| Twelve positions specified in advance | unrestricted | 58 | 52 | |
| Nine positions specified in advance | unrestricted | | | 49 |

At each gate, `passes` checks the current request and the requests that
generated its two operands, omitting primary inputs. For each such
request, `ready` asks for four directions as in the discarded-bit
comparison below, against its **own** chronological prefix. The allowed
positions are shared by the three tests. They can coincide across
tests. The witnesses and their assignments may depend on the actual
log. There is no independence requirement on the remaining requests.
In particular `one` proves that the stride-16 test below suffices
with one adaptive position.

* `condition` partitions by the finite set of realized logs and
  register states and applies the reversible counting identity.
  `frames` lifts this to the entire current frame. The switched
  mask fixes the body given the request and the fixed draws.
* `cell_point` only needs agreement of the angles, even with a
  pinned starting cell. `pair` charges the existing factor 2786
  once for a repeated operand, twice for two distinct computed
  operands, and no additional factor for a primary input.
  The ciphertext at a repeated operand is the same on both reads.
  No row errors, ring coefficients or intermediate masks are resampled.
* `first_cost` uses the actual prefix, including the validity of
  every earlier result. The reference cost is multiplied by $2048^m$
  for $m$ prescribed positions. `adaptive` allows $(l+1)^m$ lists of
  positions for prefix length $l$, including an unused value. Summing
  over choices is a proof step only.
* `power` and `sum_up` combine these charges with the primitive
  `Hybrid.Budget` estimates. The table uses the more expensive
  two-distinct-parent exponents 190, 184 and 148. For example, with
  two adaptive positions and $G\le2^{40}$ the loss is at most 102 bits.

[`certify42`, `certify44` and `certify48`](../FormalProof4FHE/TFHE/PBSPinnedCertified.lean)
give the requested $G/2^{40}$ conclusion if
$R\le G(2^{-40}-2^{-r})$ for the first row. This remaining inequality
is open for arbitrary circuits. The results apply without an added
sampling hypothesis and do not assert that every reached prefix admits
these directions.

##### Using the four discarded bits of earlier responses

`Circuit.Nibble.actual_mask` enlarges the set of histories for which
one can count the current switched mask. For any fixed inputs, secret,
ring tape, row errors, list of earlier operations and next operation,
write $n$ for the length of the list. The actual replay uses **one**
uniform switch-mask table $W$. For any nonnegative test $F$ of the
next switched mask $v(W)$ the theorem gives

$$
  E_W[1_{A(W)} F(v(W))] \le (1+2048n) E_u F(u).
$$

Here $u$ ranges over all vectors of 16-bit words. $A$ is the
`available` test on the actual list of earlier signed requests.

* For each earlier request there is a direction giving response one
  there and zero at all other earlier requests. Independence modulo
  two suffices by `full_of_independent`.
* The next request is active and some direction gives response 16
  there and zero everywhere earlier. All responses are modulo 65536.

`unit_exists` subtracts the earlier directions from a pivot for
the current request. Either the remainder gives an odd response,
or one earlier direction already does. `single_exposed` combines
that direction with multiples of the stride-16 direction.

The more general `conditional` identity allows four directions of
gains $16^i$ times units for $i=0,1,2,3$. Each can affect at most
one earlier response, with coefficient one. The touched indices
must be distinct. No rank test on the untouched requests is needed.
In an earlier response word $x$ the four low bits can be changed
cyclically without affecting $\lfloor (x+16)/32\rfloor$, including
the last bin. `fixed_log` keeps every request, register and angle
unchanged by pinning the starting cells of just the touched gates
in an auxiliary replay. This includes changes to the switched body.
`perm` proves reversibility on tables, even though the directions
can depend on the history. The four digit changes enumerate the
entire current mask exactly once by `uniform`.

`pin` recovers the actual run by summing over possible cell values.
For one previous index this costs 2048, with a separate unit cost
for touching no index. These are finite counting variables. The
evaluation uses no extra random samples. The bound keeps the event
$A$ inside the expectation. It does not estimate how often $A$ fails,
nor does it assert a uniform law conditional on $A$ in the actual run.

##### Two-step counting with equal, opposite and inactive requests

For an ordered pair of uniform starting frames, use **one** secret,
one ring tape, one switch table and one set of row errors throughout
both trajectories. Write $T$ for the self-NAND transition.
[**Parallel.moment**](../FormalProof4FHE/TFHE/PBSParallelLaw.lean)
and **Parallel.missed** prove

$$
 \Pr[\neg H(K,z)]\le 2^{-1238},\qquad
 N\Pr[H(K,z)\land H(K,z')\land T_K^2 z=T_K^2 z']\le 2^{45}.
$$

Here $N=2048\cdot2049^{630}$ and $H$ requires a nonzero initial
switch request and a [clean starting frame](../FormalProof4FHE/TFHE/PBSParallelClean.lean).
The clean test excludes a periodic state or a pair with differing
gadget digits entering the narrow difference box. Its cost uses a
union over **all** possible second frames. The proof charges every
excluded start to failure before applying the moment bound. There is
no hypothesis that either start passes.

Equal or opposite signed requests share their linear response up to
sign. Condition on the exact first switched mask $u$. For a prescribed
second angle vector $v$ the [multiplicity bound](../FormalProof4FHE/TFHE/PBSParallelTarget.lean)
uses the fact that any two admissible second frames can realize $v$
at the **same** table giving $u$. Their signed digits agree. The
clean test forces identical gadget histories. The resulting bound is
the product of 630 factors, $2/2049$ for either endpoint of a
coordinate and $1/2049$ otherwise. Count pairs in the order where
this product on the second frame is at most the first frame's, then
exchange the two roles. Its mean over the first frame is at most
$3/2^{6931}$. This [ordering](../FormalProof4FHE/TFHE/PBSParallelOrder.lean)
keeps every endpoint pattern, including repeated starting frames.

The five coefficient choices now give translated comparisons on
a uniform mask and an angle vector. Including the cases where the
later responses can still move, the [joint contribution](../FormalProof4FHE/TFHE/PBSParallelTie.lean)
of retained equal or opposite starts and matching final angles
is at most $2^{-6900}$. Add the nonproportional bound of $2^{-6897}$
and multiply by $N$ to get the result above.

For the [first-hit layers](#working-backward-from-the-first-failure)
this yields an unconditional [two-step inequality](../FormalProof4FHE/TFHE/PBSParallelLayer.lean)
for any $a>0$,

$$
 \rho(L_{n+2})\le 2^{-1238}+\frac{2^{45}+a^2\rho(L_n)}{2a}.
$$

| Strict radius | $\rho(L_2)$ at most |
|---|---:|
| $1/42$ | $2^{-82}$ |
| $1/44$ | $2^{-74}$ |
| $1/48$ | $2^{-57}$ |

[**Parallel.chain42, chain44 and chain48**](../FormalProof4FHE/TFHE/PBSParallelChains.lean)
suffice for all lengths if
$\sum_{3\le i<2^{40}}\rho(L_i)/(i+1)\le11/2^{55}$ at the requested
radius. This last inequality remains open. The two-step moment
controls arbitrary target sets, including sets depending on all the
key material. Repeated use of the inequality loses a square root
each time. For short prefixes the [separate uniform-frame estimates](#removing-the-first-5000-steps-from-the-long-chain-tests)
already cover more layers.

##### Two successive rotations from nonproportional requests

Fix the secret and the row words. Pick any two starting switch
requests $X(R),Y(R)$ as functions of the same blind-rotation tape
$R$, before seeing the switch masks $W$. From each request perform a
stock bootstrap, combine two copies of the resulting ciphertext for
the next self-NAND and compute its switched angles.

[**TwoStep.distinct**](../FormalProof4FHE/TFHE/PBSTwoStepDistinct.lean)
bounds the probability that both initial requests have a nonzero
digit, their signed switch responses differ by more than a sign,
**and** the two final angle vectors coincide by $2^{-6897}$. The
event includes coincidence of the two full successor frames under
these starting conditions. The bound is on the joint event. It does
not divide by the probability of the starting conditions.

* [**Minor.split**](../FormalProof4FHE/TFHE/PBSMinorSplit.lean)
  constructs two directions with response matrix $2I$. Each has
  response of absolute value at most four on any request. A
  two-column signed minor suffices, including determinant two.
* [**Minor.bill**](../FormalProof4FHE/TFHE/PBSMinorBill.lean)
  counts the later masks without resampling the earlier responses.
  A direction moving only one later response by four gives
  $2^{-6930}$. If a direction can move the difference by 64,
  the cost is $2^{-6300}$ times the mass without the first direction.
  For nonproportional active starts this latter mass is at most
  $2^{-2691}$ by a list of 64 signed fingerprints.
* If neither count applies,
  [**Minor.dependent**](../FormalProof4FHE/TFHE/PBSMinorRelation.lean)
  exhibits an exact response equation $2(q_C-q_D)=a q_X+b q_Y$
  with $-8\le a,b\le8$. [**TwoStep.rank_two**](../FormalProof4FHE/TFHE/PBSTwoStepRigid.lean)
  uses the translated comparison for $17^2$ coefficient pairs and
  $2048^2$ possible starting cells. The retained two low bits and the
  earlier constant mask terms are included in the translated target.

For equal or opposite starts, the exact equation has only
[five choices](../FormalProof4FHE/TFHE/PBSMinorParallel.lean), but
the two earlier responses can no longer be varied separately. Those
starts and inactive requests are outside the joint bound above.

##### Comparing two translated switch requests

For a fixed initial cell and a vector of mask angles, run the stock
blind rotation, extract the ciphertext and combine two copies for the
next self-NAND. [**Mosaic.stamp**](../FormalProof4FHE/TFHE/PBSMosaicStamp.lean)
keeps the pair $(2q,2b)$ modulo $2^{16}$. Here $q$ gives the linear
response of the switch request to any mask-table direction and $b$
is the copied mask prefix, computed with a zero switch table to
isolate the constant term. This identity evaluates an affine map at
zero in the proof. The execution uses the same sampled table.

* Fix any two initial cells. Count every ordered pair of angle
  vectors with equal weight. Use one common ring tape $R$ and fix
  all other row words. Write $(q_u,b_u)$ and $(q_v,b_v)$ for the
  two requests and prefixes.
* Choose any two functions $a(u),c(v)$ before $R$. The target pair
  $(Q,L)$ can use **all** of $R$.
  [**Mosaic.offsets**](../FormalProof4FHE/TFHE/PBSMosaicResult.lean)
  bounds the mean fraction satisfying both
  $2(q_u-q_v)=Q$ and
  $|2(b_u-b_v)+a(u)-c(v)-L|\le64$ by **$2^{-6928}$**.
  The second test uses circular distance in every one of the 630
  coordinates. The same bound holds for a pair of uniform 16-bit
  vectors. These are counting measures over possible arguments.
  Applying the result to adaptive requests still requires controlling
  their multiplicities under the shared switch table.

For a comparison within either sample space the proof initially uses
a wider box of radius 4,351. Equal doubled requests recover the signed
digits. This restricts the last 394 doubled mask words to distance
262,144 and restricts the first 630 quadrupled words to translated
intervals of radius 285,278,208. At a differing gadget step
[one joint translation](../FormalProof4FHE/TFHE/PBSMosaicVolume.lean)
bounds the box by
$(1114369/8388608)^{630}(1025/8388608)^{394}\le2^{-6956}$.
The proof locates the last such step and counts identical histories
separately. The resulting mean for a self-comparison is at most
$1.51/2^{6930}$.

To handle translations that depend on $R$, give each word a
triangular weight of height 2,176 centered at 32,768. The squared
norm is 6,868,872,576 and the inner product at distance at most 64 is
at least 6,859,697,536. The product of these deterministic weights
vanishes outside the wider box. [**Mosaic.translated**](../FormalProof4FHE/TFHE/PBSMosaicTranslate.lean)
applies the squared-distance inequality for the two weighted sums
at each fixed $R$ before averaging. This costs a factor at most
$(6868872576/6859697536)^{630}<2.33$ and uses no independence
between intermediate noise coefficients.

##### One first-visit test for every prefix

Use a fixed list of at most $2^{40}$ gates. Suppose its first $m$
gates cost at most $a/2^{40}$ jointly, where $0\le a\le m$. To
certify every subsequent prefix, take the labels and comparisons
from the [first-visit calculation](#counting-a-rotation-once-across-the-entire-run)
with $r=41$. Weight gate $j>m$ by $w_j=1/(j-a)$, numbering the
first gate 1. All runs still use a single shared evaluation key.

* Let $A_i'$ be the expected $w_j$ at the first occurrence of label
  $i$ in the **whole** run, with a contribution of zero if there
  is no such occurrence or if $j\le m$. The
  [actual run](../FormalProof4FHE/TFHE/PBSLifetimeTime.lean) in this
  definition does not check any input or output tolerances.
* Form $B_i'$ by multiplying every contribution to $B_i$ by the same
  $w_j$ before summing. Use the original reference screening tests.
* Put $V'=\sum_{i:B_i'>0}(A_i')^2/B_i'$. The proof first counts
  admitted visits. For these the zero-denominator terms have zero
  numerator. [Removing the safety tests](../FormalProof4FHE/TFHE/PBSLifetimeRaw.lean)
  can only increase the result.

[**Lifetime.raw_prefixes**](../FormalProof4FHE/TFHE/PBSLifetimeCertificate.lean)
gives $F_g\le g/2^{40}$ at **every** $m\le g\le G$ if
$V'\le1/(15\cdot2^{40})$. When $m-a\ge4096$ the weaker threshold
$1/(10\cdot2^{40})$ suffices. The proof uses the actual increments
$F_j-F_{j-1}\ge0$. With $H=\sum_{m<j\le G}w_j$ and
$I=2^{-630}+2\cdot2^{-512}$ it proves

$$
 \frac{F_g-F_m}{g-a}
 \le\sum_{m<j\le G}w_j(F_j-F_{j-1})
 \le \sqrt{V' H\,2^{-41}}+H I,\qquad g>m .
$$

The [logarithmic estimate](../FormalProof4FHE/TFHE/PBSLifetimeLog.lean)
gives $H\le39/2$ for $m-a\ge4096$. The
[general bound](../FormalProof4FHE/TFHE/PBSLifetimeTable.lean)
is $H\le29$ even with $m=a=0$.

For [self-NAND](../FormalProof4FHE/TFHE/PBSLifetimeChain.lean), set
$m=5207,a=7,G=2^{40}$. One inequality on this finite list implies
the desired bound at **all lengths** for the chosen bit and radius.
The three instances use $1/42,1/44,1/48$. Lengths through 5,327 have
unconditional proofs in the word model and for $g\ge2^{40}$ the target exceeds or equals
one. For an arbitrary fixed list the same method certifies every
prefix of that list. The weighted overlap inequality remains open.
It is a proposed sufficient inequality on the stated primitive law.

##### Counting a rotation once across the entire run

A deterministic blind rotation with the same key and frame always
returns the same ciphertext. Include the intended bit in its
[label](../FormalProof4FHE/TFHE/PBSVisitsMark.lean) along with the
secret, ring masks, rotation row errors and frame. On a run whose
earlier outputs are correct and within the radius, any new failure
must be the **first** visit to its label. This holds for arbitrary
fan-out, repeated operands and reconvergence.

Fix a prefix of $m$ operations and $L$ further operations. Write $F_j$
for the probability of at least one failure through gate $j$. For
each label $i$, form two masses.

* $A_i$ is the probability of visiting $i$ for the first time in the
  continuation, with all earlier outputs safe, active secret and
  passing primary inputs at that visit. Each draw contributes at most
  once per label, even on a cycle. The switch masks and errors are
  shared throughout the run.
* $B_i$ adds up the [reference masses](#counting-only-the-current-rotation-frame)
  for $i$ at all $L$ gates, multiplying each by its own factor $c$ at
  exponent $r$. There is no first-visit restriction in this sum.

The [interval](../FormalProof4FHE/TFHE/PBSVisitsLoss.lean) uses
$\Delta=\sum_{i\text{ failing}}(A_i-B_i)_+$ and
$V=\sum_i A_i^2/B_i$. Terms with $B_i=0$ vanish by
[absolute continuity](../FormalProof4FHE/TFHE/PBSVisitsReference.lean).

$$
  \Delta\le F_{m+L}-F_m \le \Delta + L\,2^{-r},
  \qquad 0\le\Delta\le \sum_i(A_i-B_i)_+ \le V/4 .
$$

The [quadratic cost](../FormalProof4FHE/TFHE/PBSVisitsCompare.lean)
$V/4$ is at most the original sum of costs for the actual chronological
order. The earlier options of rearranging each ancestor list and
skipping individually certified gates remain available separately.

An [equivalent count](../FormalProof4FHE/TFHE/PBSVisitsOverlap.lean)
averages over pairs of draws of the primitive data. Sum $1/B_i$ over
the intersection of their first-visit label sets. The two visits may
occur at different gate numbers. Each of the two indices in this
square of a finite sum still uses one evaluation key throughout.
[An upper bound](../FormalProof4FHE/TFHE/PBSVisitsRaw.lean) also works
if $A_i$ is replaced by the probability of seeing $i$ during the
continuation but never in the prefix, ignoring all safety tests in
the actual run. In this version omit $B_i=0$ terms.

**A concrete remaining inequality.** Set $r=41$. Take
$(d,p,q)=(42,190,193),(44,184,195)$ or $(48,148,159)$ with strict
radius $1/d$ turn. At any cut with $F_m\le a\,2^{-40}$ and $a\le m$,
[Cauchy–Schwarz](../FormalProof4FHE/TFHE/PBSVisitsSchwarz.lean)
and the [prefix credit](../FormalProof4FHE/TFHE/PBSVisitsSlack.lean)
give

$$
   L V\le (L+m-a)^2\,2^{-39}
   \quad\Longrightarrow\quad F_{m+L}\le (m+L)2^{-40}.
$$

This applies with $m=a=0$, with a prefix
[accepted by the checker](../FormalProof4FHE/TFHE/PBSVisitsSplice.lean)
or with any of these [linked prefixes](../FormalProof4FHE/TFHE/PBSVisitsExamples.lean).

| $m$ | Verified $a$ | Available $m-a$ |
|---:|---:|---:|
| 5,207 | 7 | 5,200 |
| 5,224 | 222 | 5,002 |
| 5,232 | 1,133 | 4,099 |
| 5,239 | 4,715 | 524 |

For example, at 5,240 gates take $m=5232$ and $L=8$. The allowed
$V/2^{-39}$ is $4107^2/8$, over 256 times the linear allowance
$8+2\cdot4099$ from the same prefix. This is a larger allowance for a
count that still needs a proof. The [chain theorems](../FormalProof4FHE/TFHE/PBSVisitsStock.lean)
are conditional beyond the certified range. No bound on the overlap
for unrestricted adaptive histories has been established.

##### Counting magnitude-two slots first

The [linked bounds](../FormalProof4FHE/TFHE/PBSPriorityTable.lean)
and [joint bounds](../FormalProof4FHE/TFHE/PBSPriorityJoint.lean)
hold for fixed NAND lists in which every gate after the first uses
the preceding result on at least one side. The other operand can
be any wire, including the same result. All probabilities refer to
one shared evaluation key. They cover any incorrect bit or any
violation of the strict phase radius among the gate outputs.

| Maximum gates $G$ | Strict radius in turns | Joint failure |
|---:|---:|---:|
| 5,239 | $1/83$ | $G/2^{40}$ |
| 5,238 | $1/84$ | $G/2^{40}$ |
| 5,237 | $1/85$ | $G/2^{40}$ |
| 5,228 | $1/86$ | $G/2^{40}$ |
| 5,235 | $1/83$ | $G/2^{41}$ |
| 5,234 | $1/84$ | $G/2^{41}$ |
| 5,230 | $1/85$ | $G/2^{41}$ |
| 5,197 | $1/76$ | $2^{-40}$ |
| 5,196 | $1/77$ | $2^{-40}$ |
| 5,190 | $1/78$ | $2^{-40}$ |

**Two counts for the same requests.** Each of the $394\cdot7=2758$
digit positions has a slot for magnitude one and a slot for magnitude
two. Only the digit $-2$ uses the second slot. Start by
[eliminating unit coefficients](../FormalProof4FHE/TFHE/PBSPriorityReduce.lean)
in those binary columns. A step stalls when every remaining binary
column has even response. After $m$ requests write $h$ for the number
of successful eliminations. For a threshold $k\le2758$, put
$D=2758-k$. The [two covers](../FormalProof4FHE/TFHE/PBSPriorityMenu.lean)
have the following sizes.

* While $h<k$, a stalled request is among at most
  $W=2^{5516}(3/4)^D$ signed fingerprints. The selected binary
  values determine the others for such a request. At an unselected
  position this leaves at most three choices for the digit.
* Once $h\ge k$, failure of a stride-four shift is among at most
  $S_m=2^m(3/2)^D$ fingerprints. The [mixed encoding](../FormalProof4FHE/TFHE/PBSPriorityCount.lean)
  uses the binary columns first, then at most $m-h$ additional
  columns. It takes account of which slots belong to the same digit.

**Dependent stalls.** Put $E(v)=v(867/1000)/2^{5453}$.
For a fixed ring tape $R$, the [comparison](../FormalProof4FHE/TFHE/PBSPriorityWeight.lean)
bounds the switch-mask average of a list hit preceded by a valid shift.
The bound is a rate $a_i(R)$ times the average of any nonnegative
weight depending on the earlier requests. Its
[mean square](../FormalProof4FHE/TFHE/PBSPriorityMean.lean) is at most
$E(v)$ for a list of size at most $v$. The permutation preserves the
earlier requests exactly.

Count stalls before reaching $k$ only when the preceding shift is
available. With $N$ such stalls in $L$ requests, using the earlier
count as the weight gives the [factorial moment](../FormalProof4FHE/TFHE/PBSPriorityFactorial.lean)
bound $\mathbb E[N(N-1)\mid R]\le(\sum_i a_i(R))^2$ with all other
primitive data except the switch masks fixed. Averaging over that
same $R$ costs at most $L^2E(W)$. When no shift has failed and
$h<k$ at $L$, [the count](../FormalProof4FHE/TFHE/PBSPriorityScore.lean)
is at least $L-k$. For $k+2\le L\le5517$, the
[interruption probability](../FormalProof4FHE/TFHE/PBSPriorityLinked.lean)
is therefore bounded by

$$
  \mathrm{AngleCount.reserve}(L)
  +\frac{L^2 E(W)}{(L-k)(L-k-1)}
  +\frac{140}{41}\sqrt{E(S_{G-1})}.
$$

The final term sums the geometric charges after $L$. The tables use
$L=5050$. At $G=5239$ and $1/83$ turn the threshold is $k=2510$.
The [rational check](../FormalProof4FHE/TFHE/PBSPriorityExpense.lean)
checks nonnegativity before squaring the remaining budget. Its failure
at the next gate with the same threshold only limits this calculation.
No assumption is made about independence between stalls, accumulated
errors, or intermediate polynomial coefficients. Longer histories
without an available shift still require a separate bound.

##### Branching prefixes and linked continuations

Let the prefix contain up to $k$ NAND instructions with any wiring.
Each later NAND reads the preceding result on at least one side.
Its other operand may be any available wire. Let $G$ be the total
count after caching duplicates. The [combined bound](../FormalProof4FHE/TFHE/PBSBandsPrograms.lean)
applies to all outputs of the original program under the same
primitive sampling and arithmetic contracts.

| Maximum prefix $k$ | $b$ | Maximum $G$ | Strict radius | Joint failure |
|---:|---:|---:|---:|---:|
| 2,048 | 2,455 | 5,196 | $1/82$ | $G/2^{40}$ |
| 2,048 | 2,455 | 5,195 | $1/84$ | $G/2^{40}$ |
| 2,048 | 2,455 | 5,193 | $1/85$ | $G/2^{40}$ |
| 2,048 | 2,455 | 5,180 | $1/86$ | $G/2^{40}$ |
| 2,012 | 2,415 | 5,136 | $1/76$ | $2^{-40}$ |
| 2,005 | 2,407 | 5,135 | $1/77$ | $2^{-40}$ |
| 1,994 | 2,395 | 5,127 | $1/78$ | $2^{-40}$ |

**Why duplicates are allowed.** The last result may refer back to an
older wire after caching. The [invariant](../FormalProof4FHE/TFHE/PBSBandsCache.lean)
says that either the last output has relative index zero or the
compressed prefix uses fewer than $k$ slots. In the second case
even a new pair of old operands fits in the prefix. Once a gate is
inserted, a read of that gate creates a pair with a new largest
endpoint.

**More general graphs.** For a schedule of distinct pairs, the
[per-gate](../FormalProof4FHE/TFHE/PBSBandsTable.lean) and
[joint](../FormalProof4FHE/TFHE/PBSBandsJoint.lean) results require
only the [profile test](#removing-certified-gates-from-the-remaining-sum)
with the indicated $k,b$. At an endpoint $a$ used as the larger
operand in $d_a\ge2$ pairs, count all $t_a$ pairs with larger operand
at most $a$. It suffices that $t_a\le k$ or $t_a+d_a\le b$.
For example, let $m$ be the length of a prefix of distinct pairs and
$u$ the number of its gate outputs unused within this prefix.
The [count of later uses](../FormalProof4FHE/TFHE/PBSBandsUnused.lean)
gives $t_a+d_a\le m+u$ inside the prefix. Consequently
[$m+u\le b$ suffices](../FormalProof4FHE/TFHE/PBSBandsConsumers.lean)
before a linked continuation. When all but one result are used,
the first row permits **2,454** distinct gates before that continuation.

**Calculation.** For $b+4e\le2639$, use the
[two-neighbor estimate](#counting-the-difference-of-two-probes)
at each repeated endpoint. For the first $k$ pairs we may also
[move a vertex](../FormalProof4FHE/TFHE/PBSBandsPromote.lean)
to the front of the comparison order. Moving one vertex costs
a factor of 2,048, one term for each possible initial cell.
With $i$ vertices moved, the estimate uses $e+11i$.
[The finite test](../FormalProof4FHE/TFHE/PBSBandsEstimate.lean)
rules out the need for $m$ moves provided

$$
   2(m+1)k+45m^2 < m(2(b+1)+45).
$$

After the prefix, a group with just one pair can instead use the
[discounted list bound](../FormalProof4FHE/TFHE/PBSBandsLeaf.lean).
The [combined sum](../FormalProof4FHE/TFHE/PBSBandsRank.lean)
is at most the linked estimate below plus $(b-2)2^{-e}$.
The table uses $m=9$, $e=46$ for the first four rows and
$e=56,58,61$ respectively for the last three. The counts concern
the proof order. No ciphertext is generated a second time.

##### Counting cyclic rotations and signed digit records

For a switched word $u$ use the cyclic bin
$\lfloor(u+16)/32\rfloor\bmod 2048$. The implementation skips bin zero
before reduction and can execute bin 2,048. The latter rotates by a
full period. [The zero-product proof](../FormalProof4FHE/TFHE/PBSSeamZero.lean)
checks the idle step through the implemented transform and rounding.
Thus the [full output](../FormalProof4FHE/TFHE/PBSSeamTrace.lean)
depends on the cyclic bins, including at that boundary.

Fix the secret, the 16-bit phase $p$, the ring masks and every row
error. For a uniform vector of switched mask words, the probability
of **any specified** starting cell and cyclic bin vector is at most
$229/2048^{631}$. Indeed the signed representatives
$((u+16)\bmod 65536)-16$ are consecutive even in the wrapping bin.
For a given frame the rank of the 630 five-bit residues lies in a
[window of at most 65 values](../FormalProof4FHE/TFHE/PBSSeamCell.lean).
The proved largest coefficient sum for that window gives 229.
The bin vector alone is uniform. Consequently
[the comparison](../FormalProof4FHE/TFHE/PBSSeamOutput.lean)
charges at most $1/8$ times the **sum** of the 2,048 fixed-cell
probabilities, by $229/2048\le 1/8$.
[The trace version](../FormalProof4FHE/TFHE/PBSSeamExpose.lean)
uses the existing variation of the switch tape on the valid prefix
and keeps earlier outputs fixed. There is no independence premise
between the cell and the vector.

For one older neighbor $y$ and a variable suffix word $x$, put
$a=-x-y$. If the repeated pair is present then $b=-2x=2a+2y$.
The [carry calculation](../FormalProof4FHE/TFHE/PBSTritCarry.lean)
and [sign recovery](../FormalProof4FHE/TFHE/PBSTritSigns.lean)
allow the mixed tag to be decoded with a three-valued record for
digit 1 and the five signs at positions 2 through 6. This costs
$96\cdot328960$ choices including the offset and carry. In the
absence of the repeated pair all seven signs suffice with the
shorter offset range, costing $128\cdot284416$ choices.
[The larger count](../FormalProof4FHE/TFHE/PBSTritUniform.lean)
gives a uniform volume at most
$(128\cdot284416/2^{32})^{394}\le 2^{-2711}$ per fixed target.
This is a count on the comparison space. The
[one-neighbor bound](../FormalProof4FHE/TFHE/PBSTritPoint.lean)
then applies the proved second moment to the actual common ring tape.

##### Summing the charges for groups of requests

Let $G$ be the number of distinct NAND requests after sharing equal
operand pairs. The event includes every wrong decoded output and every
failure of the strict radius, across **all** outputs. All requests use
one evaluation key. Wiring, fan-out and repeated ciphertexts are
unrestricted within these size bounds.

| Maximum $G$ | Strict output radius | Joint failure |
|---:|---:|---:|
| 2,539 | $1/84$ turn | $G/2^{40}$ |
| 2,538 | $1/85$ turn | $G/2^{40}$ |
| 2,530 | $1/86$ turn | $G/2^{40}$ |
| 2,505 | $1/77$ turn | $2^{-40}$ |
| 2,503 | $1/78$ turn | $2^{-40}$ |

[The endpoint proofs](../FormalProof4FHE/TFHE/PBSFringeTable.lean)
use exact rational comparisons. [The range theorem](../FormalProof4FHE/TFHE/PBSFringeRange.lean)
includes all three targets $1/42$, $1/44$ and $1/48$ in the first
and fourth rows. The $G/2^{40}$ guarantee is a bound on a union under
the original key law. It does not require a $2^{-40}$ estimate after
conditioning on any particular observed prefix.

The [cyclic comparison](#counting-cyclic-rotations-and-signed-digit-records)
costs $2^8$ at the newest endpoint. On each of the two older neighbors,
raise the density cutoff by three bits. This cancels the factor $1/8$
in the comparison for regular histories and saves six bits on the
exceptional histories. [The second moment](../FormalProof4FHE/TFHE/PBSFringeSecond.lean)
keeps both neighbors on the same ring tape. [The resulting sum](../FormalProof4FHE/TFHE/PBSFringeBands.lean)
also accounts for histories first admitted at each cutoff.
When the guard has failed, [averaging over cells](../FormalProof4FHE/TFHE/PBSFringeFill.lean)
only completes the counting space. Every observed prefix agrees
with the original computation.

For a single output, write $b$ for the size of its dependency graph
plus one. In a remaining set of $s$ requests, take the $a$ requests
with the latest common endpoint. The ancestor count gives $a\le x=b-s$.
[Removing the group](../FormalProof4FHE/TFHE/PBSFringePeel.lean) costs at most
$$
  a\,2^{21-i}+2^{-k}
  \qquad (i\ge41,\quad s+a+i+2k\le2677).
$$
Fix $e\ge35$ with $b+3e\le2653$. For some $0\le j\le4$ use
$i=e+22+2j$ and $k=e+1+\lfloor(x-a)/2\rfloor-j$.
[The integer inequalities](../FormalProof4FHE/TFHE/PBSFringeSpend.lean)
and [the probability calculation](../FormalProof4FHE/TFHE/PBSFringeSplit.lean)
bound the charge by $a\,T(x+a)/(512\cdot 2^e)$ for the decreasing
[table $T$](../FormalProof4FHE/TFHE/PBSFringeTariff.lean).
The next group starts at $x+a$. Each charge therefore fits into the
sum of $T$ on its own interval $(x,x+a]$. Since $b\le2548$,
[the full sum](../FormalProof4FHE/TFHE/PBSFringeBalance.lean) from
2 to 2,548 is at most $68\cdot512$.
[Telescoping](../FormalProof4FHE/TFHE/PBSFringeTotal.lean) gives the
factor 68 even if the graph has many more requests. The separate
unit charge per request is still available for smaller graphs.

With $G\le2547$, put $e=\lfloor(2652-G)/3\rfloor$ and
$r=(2652-G)\bmod 3$. For the primitive one-gate charge $c$ at the
chosen radius, [the checker uses](../FormalProof4FHE/TFHE/PBSFringeQuote.lean)
$$
 G c+\min(G,68)(6-r)2^{-e}.
$$
The geometric sum accounts for the different exponents available
at earlier outputs. The proof covers the literal count and the
count after caching. [The checker](../FormalProof4FHE/TFHE/PBSFringeCheck.lean)
also retains the previous shape-specific tests. The size limits
above are sufficient conditions. A larger circuit can still pass.

##### Arbitrary-wiring 3,000-gate certification (`Circuit.FringeWide`)

[`Circuit.FringeWide`](../FormalProof4FHE/TFHE/PBSFringeWideCheck.lean)
extends the unrestricted arbitrary-wiring stock TFHEpp NAND DAG
certificate from 2,539 to **3,000 distinct gates** under the exact
unchanged `stockLaw` and one shared evaluation key, with arbitrary
fan-out, reconvergence, and repeated operands.

| Maximum $G$ | Strict output radius | Joint failure |
|---:|---:|---:|
| 3,000 | $1/82$ turn | $G/2^{40}$ |
| 3,000 | $1/84$ turn | $G/2^{40}$ |
| 2,997 | $1/85$ turn | $G/2^{40}$ |
| 2,985 | $1/86$ turn | $G/2^{40}$ |
| 2,941 | $1/77$ turn | $2^{-40}$ |
| 2,938 | $1/78$ turn | $2^{-40}$ |

[The endpoint proofs](../FormalProof4FHE/TFHE/PBSFringeWideTable.lean)
(`per82`, `per84`, `per85`, `per86`, `joint77`, `joint78`) use exact
rational comparisons, and `arbitrary` (`42 ≤ d ≤ 84`, `G ≤ 3000`) and
`joint` (`42 ≤ d ≤ 77`, `G ≤ 2941`) cover the full radius ranges.
[The verifier module](../FormalProof4FHE/TFHE/PBSFringeWideCheck.lean)
provides `verify`, `certified`, `preserved` (strictly extending
`Fringe.checkProgram`), and a standalone multi-cone covering corollary
`cone_cover_per77`: any arbitrary-size DAG `os` fails with probability
at most `os.length / 2^40` for `42 ≤ d ≤ 77` whenever every gate's
covered ancestor cone has at most 2,941 distinct gates.

Three structural refinements produce the +461-gate expansion:

1. **Seven-category Legendre-Fenchel low-weight bounds**
   ([`PBSFringeWideBranchLF`](../FormalProof4FHE/TFHE/PBSFringeWideBranchLF.lean),
   [`PBSFringeWideBranchLF2`](../FormalProof4FHE/TFHE/PBSFringeWideBranchLF2.lean),
   [`PBSFringeWideACLoop`](../FormalProof4FHE/TFHE/PBSFringeWideACLoop.lean)):
   every nonempty subset $u \subseteq \mathrm{high}(s, a)$ with
   $|u \setminus \{(a,a)\}| \le 3$ is bounded directly in the Walsh-Fourier
   domain (`loop0`, `r1`, `case3`, `case4`, `r3`, `case5`, `r3_loop`) with
   total telescoping LF potential capped at $8 \cdot 2^{-e}$
   (`lfWidePotential_le_eight`).
2. **Higher-order $r$-fold autocorrelation truncation ($r = 4, 5, \ge 6$)**
   ([`PBSFringeWideACSym`](../FormalProof4FHE/TFHE/PBSFringeWideACSym.lean),
   [`PBSFringeWideBranchAC`](../FormalProof4FHE/TFHE/PBSFringeWideBranchAC.lean)):
   remaining subsets with $|u \setminus \{(a,a)\}| \ge 4$ use $r$-fold
   exposure and truncation with $2^{-3311}$, $2^{-3407}$, and $2^{-3504}$
   per-subset volumes (`Fine4G_sample`, `Fine5_sample`, `Fine6G_sample`),
   a tighter density cutoff constant `1117/1600`, and the binomial cap
   $\binom{n}{4} \le \frac{35}{128} 2^n$ (`card_erase_loop_eq_four`).
3. **Dual-slope `8`/`5` tariff and geometric series**
   ([`PBSFringeWideTariff`](../FormalProof4FHE/TFHE/PBSFringeWideTariff.lean),
   [`PBSFringeWidePeel`](../FormalProof4FHE/TFHE/PBSFringeWidePeel.lean),
   [`PBSFringeWideTable`](../FormalProof4FHE/TFHE/PBSFringeWideTable.lean)):
   telescoping the tariff balance ($\le 245 \cdot 2^{-e}$) plus LF
   potential ($\le 8 \cdot 2^{-e}$) yields the global $253 \cdot 2^{-e}$
   cap for $b + 5e \le 3201$ and $b + 8e \le 3368$, feeding a piecewise
   slope-8 ($m \le 2921$) / slope-5 ($2921 < m \le 3025$) geometric
   surcharge `surchargeWide`.

##### Charging rare histories at each cutoff

The [arbitrary wiring bounds](../FormalProof4FHE/TFHE/PBSStrataTable.lean)
and [eight-prefix refinement](../FormalProof4FHE/TFHE/PBSStrataPrefix.lean)
hold for the same word model, with one shared key and no further
randomness. Let $G$ count distinct NAND requests after caching.
The event covers a wrong bit or a failure of the strict radius at
**any** output. Arbitrary fan-out, repeated operands and reconvergence
are allowed.

| Maximum $G$ | Strict radius | Joint failure |
|---:|---:|---:|
| 2,506 | $1/79$ | $G/2^{40}$ |
| 2,505 | $1/84$ | $G/2^{40}$ |
| 2,504 | $1/85$ | $G/2^{40}$ |
| 2,496 | $1/86$ | $G/2^{40}$ |
| 2,472 | $1/76$ | $2^{-40}$ |
| 2,471 | $1/77$ | $2^{-40}$ |
| 2,470 | $1/78$ | $2^{-40}$ |

Fix the ring tape and earlier history. Let $X_t$ be the fraction
of probes hitting the target set at the newest endpoint, counted
only on a live history where both selected earlier neighbors pass
density cutoff $t$. There are at most $2^w$ targets for $w$ earlier
edges. Keep the square **inside** the expectation over histories in
the [two-probe argument](#counting-the-difference-of-two-probes).
This gives the [second moment](../FormalProof4FHE/TFHE/PBSStrataSecond.lean)

$$
 \mathbb E X_t^2\le 2^w 2^{2t+2}2^{-2721}.
$$

For a live history missing either cutoff at $t$, call the event
$A_t$. The [marginal tail and union bound](../FormalProof4FHE/TFHE/PBSStrataTail.lean)
give $\Pr(A_t)\le 2^{28-t}$. Pointwise,
$X_{t+2}\le X_t+\mathbf1_{A_t}X_{t+2}$. Cauchy–Schwarz bounds the
last expectation by $\sqrt{\Pr(A_t)\mathbb E X_{t+2}^2}$.
No condition on the joint law of the neighbors is needed.
[Induction](../FormalProof4FHE/TFHE/PBSStrataBands.lean) gives
$\mathbb E X_t\le2^{-h}$ for $w+t+2h\le2687$. Use the original
bound through $t=32$, then split the budget equally between the
old cutoff and the additional histories. For one earlier neighbor,
the [separate count](../FormalProof4FHE/TFHE/PBSStrataDiagonal.lean)
uses the proved density second moment $2^4$.

For $g$ remaining edges with $d$ incident to the newest endpoint
the [group charge](../FormalProof4FHE/TFHE/PBSStrataPeel.lean)
$d\,2^{27-i}+2^{-k}$ now suffices for $i\ge63$ and
$g+d+i+2k\le2665$. With $i=e+28$, $k=e+1$, a rooted list of
length $m$ costs at most $m/2^e$ for $m+3e\le2634$, $e\ge35$.
The [geometric sum](../FormalProof4FHE/TFHE/PBSStrataQuote.lean)
is $G(c+(6-j)2^{-e})$ for $e=\lfloor(2634-G)/3\rfloor$ and
$j=(2634-G)\bmod3$, where $c$ is the local charge. Summing the
last eight prefixes separately proves the first row. Exceeding
a cutoff only rules out that particular calculation. The argument
still pays for the possibility of losing a switch translation.

##### Counting the difference of two probes

[The arbitrary wiring theorem](../FormalProof4FHE/TFHE/PBSNarrowPrefix.lean)
and [its other radii](../FormalProof4FHE/TFHE/PBSNarrowTable.lean)
use $G$ distinct NAND pairs after caching. The graph may contain
fan-out, reconvergence and repeated operands. A single bound covers
all decoded results and their strict phase radii.

| Maximum $G$ | Strict radius | Joint failure |
|---:|---:|---:|
| 2,466 | $1/80$ | $G/2^{40}$ |
| 2,465 | $1/83$ | $G/2^{40}$ |
| 2,464 | $1/84$ | $G/2^{40}$ |
| 2,463 | $1/85$ | $G/2^{40}$ |
| 2,452 | $1/86$ | $G/2^{40}$ |
| 2,420 | $1/77$ | $2^{-40}$ |
| 2,418 | $1/78$ | $2^{-40}$ |

In the [two-neighbor calculation](../FormalProof4FHE/TFHE/PBSNarrowPair.lean),
let $x,x'$ be two probes at the latest wire and $y,y'$ two
comparison masks for an earlier neighbor. Both probes use the same
ring tape. The four signed switching fingerprints in the rectangle
must have zero alternating sum. Translate the two smoothed neighbors
by $x$. Now only the difference $x'-x$ of the probes matters.
Apply the [last unequal row count](#counting-the-last-unequal-gadget-row)
to this difference with the translated neighbors held fixed.

The [permutation argument](../FormalProof4FHE/TFHE/PBSNarrowScatter.lean)
rounds a uniform target word to the nearest multiple of 128 and
uses the simultaneous mask translations on an unequal row. The
result differs from the target plus a fixed shift by at most
$64+34=98$ word units. The discrepancy occurs twice with opposite
signs in the rectangle. The [four low residuals](../FormalProof4FHE/TFHE/PBSNarrowCover.lean)
still balance, so the width needed for the count is
$w=262144+22272+2\cdot98=284612$. The finite [count](../FormalProof4FHE/TFHE/PBSNarrowUniform.lean)
for the three uniform quantities is at most

$$
  \left(\frac{32^6\cdot40}{2^{96}}
   \frac{w(w+1)(2w+1)}{3}\right)^{394}\le 7/2^{2724}.
$$

Including coincidences of entire rows gives at most $2^{-2721}$
for the [averaged rectangle](../FormalProof4FHE/TFHE/PBSNarrowBoot.lean).
The two auxiliary neighbors use the same ring tape throughout.
No averaging step adds a draw to the ciphertext algorithm.

For $g$ remaining pairs of which $d$ use the latest wire, the
[bound for that group](../FormalProof4FHE/TFHE/PBSNarrowPeel.lean)
is $d\,2^{27-i}+2^{-k}$ for $i\ge54$ and
$g+d+2i+2k\le2697$. The first term bounds the mass above the density
cutoff using the [second moment](../FormalProof4FHE/TFHE/PBSNarrowMoment.lean).
For $e\ge26$, take $i=e+28$ and $k=e+1$. A rooted ancestor list
of length $m$ has $g+d\le m+1$, so the full list costs at most
$m/2^e$ for $m+4e\le2638$. Summing over prefixes with
$e=\lfloor(2638-G)/4\rfloor$ and $j=(2638-G)\bmod4$ gives the
[total bound](../FormalProof4FHE/TFHE/PBSNarrowQuote.lean)
$G(c+(8-j)/2^e)$ where $c$ is the local charge at the stated
radius. For 2,466 gates the proof sums the final eight prefixes
separately. The same calculation at 2,467 exceeds the budget.
This only limits the estimate.

##### Counting the last unequal gadget row

[AngleCount](../FormalProof4FHE/TFHE/PBSAngleCountTable.lean)
gives the following bounds for **linked lists**. The first gate
uses the given primary ciphertexts. Each later NAND uses the
preceding output at least once and may read any other wire. This
includes self-NAND and the use of earlier ciphertexts many times.
The bounds cover every output, the decoded bits and the strict
radius together.

| Maximum $G$ | Strict radius | Joint failure |
|---:|---:|---:|
| 5,196 | $1/82$ | $G/2^{40}$ |
| 5,195 | $1/84$ | $G/2^{40}$ |
| 5,193 | $1/85$ | $G/2^{40}$ |
| 5,180 | $1/86$ | $G/2^{40}$ |
| 5,136 | $1/76$ | $2^{-40}$ |
| 5,135 | $1/77$ | $2^{-40}$ |
| 5,127 | $1/78$ | $2^{-40}$ |

**Where the improvement comes from.** Compare a reference trial
with fixed initial cell and uniform mask vector $u$ to a fixed
trial using the same setup, errors and arithmetic on the same ring
tape $R$. For a test of the mask difference, let $H_k$ be the mass
of successes after $k$ rows averaged over $u,R$. The [test interface](../FormalProof4FHE/TFHE/PBSAngleCountTest.lean)
requires invariance under equality modulo $2^{32}$ and a bound $c$
for the test after a single row whose two sets of digit polynomials
differ. Then the [recurrence](../FormalProof4FHE/TFHE/PBSAngleCountRecurrence.lean)
and [summation](../FormalProof4FHE/TFHE/PBSAngleCountDecay.lean) give

$$
 H_{k+1}\le c+2^{-8169}+H_k/2048,\qquad
 H_{630}\le 2^{-6930}+\frac{2048}{2047}(c+2^{-8169}).
$$

* If any mask or body digits differ in row $k$, translating the
  common ring block gives the one-row bound.
* Otherwise the same computed FFT contribution cancels. A hit
  requires a hit in the previous state. The [periodic exception](../FormalProof4FHE/TFHE/PBSCoincidePeriod.lean)
  costs at most $2^{-8169}$.
* Outside this exception [varying $u_k$ by multiples of 32](../FormalProof4FHE/TFHE/PBSAngleCountShift.lean)
  leaves the whole earlier accumulator unchanged. At most one
  of the 2,048 shifts matches the fixed digits. Before the first
  active row this follows from the initial lookup table. Afterwards
  a second match would force the periodic exception.
  [Averaging these permutations](../FormalProof4FHE/TFHE/PBSAngleCountAverage.lean)
  gives the factor $1/2048$ with the previous hit test still present.
  Only the auxiliary finite sum is reindexed. The actual gate inputs
  and intermediate noise coefficients have no new independence law.

For the [folded interval](#counting-after-doubling) take
$c=(170/33554432)^{394}$. The [exact arithmetic](../FormalProof4FHE/TFHE/PBSAngleCountBoxes.lean)
and the [second moment comparison](../FormalProof4FHE/TFHE/PBSAngleCountList.lean)
allow a multiplier $63/1000$ on the old loss bound for each
additional request. For the 22,272-wide interval the mean squared
density relative to uniform is now at most $2^4$.
The [new sum](../FormalProof4FHE/TFHE/PBSAngleCountLoss.lean)
bounds a first interruption of the stride-four test by

$$
  2^{-80}+\frac{63}{1000}\frac{209}{28}\,2^{40}
   (181/209)^{5516-(G-1)}
$$

for $1\le G\le5517$. [Adding the actual local charge](../FormalProof4FHE/TFHE/PBSAngleCountBill.lean)
gives the table. The 5,197-gate test at $1/69$ exceeds this
calculation's budget. No lower bound on the true error follows.

**Longer runs.** At $1/42,1/44,1/48$ the
[prefix bounds](../FormalProof4FHE/TFHE/PBSAngleCountJoint.lean)
and [long-run tests](../FormalProof4FHE/TFHE/PBSAngleCountExtend.lean)
give three alternatives. For $G>5196$, choose any row with
$L=G-m$. It suffices to bound the sum of the remaining phase
excesses at $r=41$, or the corresponding collision charges, by
the final column. For each remaining gate use the minimum from the
three schedules described below.

| First $m$ gates | Joint prefix bound | Permitted sum over the next $L$ gates |
|---:|---:|---:|
| 5,150 | $7/2^{40}$ | $(L+10286)/2^{41}$ |
| 5,176 | $284/2^{40}$ | $(L+9784)/2^{41}$ |
| 5,196 | $5042/2^{40}$ | $(L+308)/2^{41}$ |

[Self-NAND](../FormalProof4FHE/TFHE/PBSAngleCountSelf.lean)
is a special case. The numerical prefix bounds are unconditional
in the word model. A proof of the remaining sum for all lengths
is still needed.

##### Removing certified gates from the remaining sum

[Frontier.per80](../FormalProof4FHE/TFHE/PBSFrontierPrefix.lean)
proves the strict $1/80$ turn contract for **2,299 distinct NANDs**
with arbitrary wiring and joint failure at most $G/2^{40}$ for $G$
distinct gates. It uses the actual prices of the last eight prefix lengths
after a geometric estimate through 2,291.

The [profile test](../FormalProof4FHE/TFHE/PBSFrontierProfile.lean)
uses chronological wire numbers. Group each distinct pair by its
larger endpoint $v$. Let $d_v$ count pairs in this group and $t_v$
count all pairs with larger endpoint at most $v$. For each $d_v\ge 2$,
require $t_v\le k$ or $t_v+d_v\le b$. The following bounds apply
to lists of distinct pairs, with reversed pairs also treated as duplicates.

| Maximum gates | $k$ | $b$ | Strict radius | Joint failure |
|---:|---:|---:|---:|---:|
| 5,176 | 1,912 | 2,304 | $1/69$ | $G/2^{40}$ |
| 5,117 | 1,865 | 2,252 | $1/55$ | $2^{-40}$ |

In particular, [any prefix of up to $k$ gates](../FormalProof4FHE/TFHE/PBSFrontierSequence.lean)
can be followed by gates that each read the preceding result on at
least one side. The other operand may be any earlier wire, including
the same result again.

[Each individual instruction](../FormalProof4FHE/TFHE/PBSFrontierShape.lean)
may instead use its own ancestors, ordered chronologically or by
the structure of the expression, with optional reordering of the
primary wires. If one such schedule for each gate passes with
$k=1858$, $b=2244$, the [strict radii](../FormalProof4FHE/TFHE/PBSFrontierTight.lean)
$1/83,1/84,1/85,1/86$ require at most 5,117, 5,116, 5,114, 5,100
pairs respectively **in that gate's schedule**. These tests are Lean
theorems. The list of tests exposed by the command line is separate.

**Which gates still need a concentration argument?** Consider
$1/d$ with $42\le d\le69$ and a local budget with $p\ge50$, including
$d=42,44,48,55$. [Sieve](../FormalProof4FHE/TFHE/PBSSieveBase.lean)
starts after the last prefix already covered by the 2,299-gate
or 5,176-gate tests. A bound of one also suffices once $G\ge2^{40}$.
Skip every further gate with an individual certificate. In particular,
[all the following tests](../FormalProof4FHE/TFHE/PBSFrontierChoices.lean)
suffice separately.

* At most 2,263 instructions in the deduplicated ancestor schedule.
* At most 4,138 internal nodes in the unfolded expression, including
  every gate of depth at most twelve.
* A schedule of size at most 5,117 passing $(k,b)=(1865,2252)$,
  including a linked ancestor schedule, or at most 5,111 passing
  $(1876,2264)$.

Let $N$ be the number still to check. For each of these gates take
the smallest phase excess from the next section on the actual prefix,
the ancestor schedule and the expression schedule. The [sum $S$](../FormalProof4FHE/TFHE/PBSSieveInterval.lean)
of these minima satisfies

$$
  0\le S\le P_{\rm fail}\le G\,2^{-40}+S-N(2^{-40}-2^{-r}),\qquad r\le p.
$$

It suffices to prove $S\le N(2^{-40}-2^{-r})$. With $r=41$, a
[sufficient alternative](../FormalProof4FHE/TFHE/PBSSieveConditional.lean)
is to bound the sum of minimum collision charges $H/(4c)$ by $N/2^{41}$.
It also suffices to bound **only the last gate** of each still uncovered
[ancestor schedule](../FormalProof4FHE/TFHE/PBSSieveCore.lean)
or each [normalized expression](../FormalProof4FHE/TFHE/PBSSieveForm.lean)
satisfying the listed structural restrictions. All of these tests
retain the same underlying key.

For a [linked run](../FormalProof4FHE/TFHE/PBSSieveReserve.lean),
including repeated self-NANDs, the first 5,176 instructions cost at most
$4508/2^{40}$ at $1/42$, $1/44$ or $1/48$. Thus for a further $L$ gates
one can allow $(L+1336)/2^{41}$ in total collision charges on those
gates. Establishing such a bound uniformly in $L$ remains open.

##### Counting only the current rotation frame

For **every** fixed NAND list with $G$ instructions, the
[phase interval](../FormalProof4FHE/TFHE/PBSOccupancyCertificate.lean)
bounds the probability of a wrong bit or a strict radius violation
at any output by

$$
  0 \le D_r \le P_{\rm fail} \le D_r + G\,2^{-r}.
$$

Choose any $r\le p$ from the [local table](#one-switch-response-in-arbitrary-nand-circuits).
This applies to the actual shared-key run even after all available
linear pivots have been exhausted. At $1/42$ choose $r=41$ to reserve
half of the error budget for $D_r$. Choosing $r=62$ reduces the gap to
$G\,2^{-62}$ and makes the comparison below more demanding. **Bounding
$D_r$ in general is open.** The interval is unconditional. The desired
budget follows if $D_r \le G(2^{-40}-2^{-r})$, and requires
$D_r \le G\,2^{-40}$.

**The two counts.** For each gate, fix the secrets, the ring tape, all
row errors and the primary encryptions, denoted collectively by $x$.
The remaining table $W$ contains the switch masks.

* Run the actual prefix, with the same $W$ at every gate. Select the
  draws where all earlier outputs meet their contracts, the secret is
  active and any primary reads at this gate pass the
  [input test](../FormalProof4FHE/TFHE/PBSHybridGuard.lean).
  Record the current frame, comprising the initial cell and 630 mask
  angles including the carry bin.
* For the [reference count](../FormalProof4FHE/TFHE/PBSOccupancyFrame.lean),
  range over $W$ and two frame indices. A primary read uses its original
  ciphertext. A computed read uses the corresponding frame result with
  the original ring tape and errors. Repeated reads use the same frame.
  Check the active secret and both operand contracts, then compute the
  current frame.

In both counts, divide by the size of the **entire** index set,
including draws that failed the selection. There is no division by
the probability of past success. Average the two counts over the
primitive distribution of $x$. Record the masses $a_i,b_i$ respectively
for each label $i$ sufficient to test the current failure. The
[one-gate interval](../FormalProof4FHE/TFHE/PBSOccupancyCollision.lean)
charges

$$
 \sum_{i\ \mathrm{failing}} (a_i-c b_i)_+,\qquad
 c=\begin{cases}
    2786^2\,2^{p-r} & \text{two distinct computed wires},\\
    2786\,2^{q-r} & \text{otherwise}.
 \end{cases}
$$

The omitted reference contribution and the input and secret exclusions
together cost at most $2^{-r}$. The
[original computation](../FormalProof4FHE/TFHE/PBSOccupancyFrame.lean)
keeps all correlations of the prior run. The auxiliary frame indices
are counting variables only. A gate with two primary reads has
[zero surplus](../FormalProof4FHE/TFHE/PBSOccupancyCertificate.lean).

**Reducing the information retained.** The sum defining $D_r$ uses the
32-bit output phase for each gate. The correct bit is fixed by the list
and the inputs. One may also retain the rotation frame, secrets, ring
tape and blind-rotation errors. The
[erasure proof](../FormalProof4FHE/TFHE/PBSOccupancyForget.lean)
shows that primary inputs and switch errors can be omitted from this
label. They still determine which frame is selected.
[Pooling labels](../FormalProof4FHE/TFHE/PBSOccupancyForget.lean)
can only reduce the positive excess if the failure predicate can
still be read from the new label.

**An alternative sufficient count independent of the current error test.**
For the rotation label above, use

$$
  H=\sum_{i:b_i>0} a_i^2/b_i.
$$

[Every selected actual label has reference support](../FormalProof4FHE/TFHE/PBSOccupancySupport.lean).
For fixed $x$ the actual mass is at most the reference mass multiplied
by the number of frames raised to the number of distinct computed
operands. This follows by inserting the actual operand frames in the
reference count, leaving unused indices free. This factor alone is
far too large for the desired estimate.
[Two copies of the sum](../FormalProof4FHE/TFHE/PBSOccupancyCollision.lean)
express $H$ as a weighted coincidence count, keeping all reuse within
each copy. The [quadratic inequality](../FormalProof4FHE/TFHE/PBSOccupancyCollision.lean)
$(a_i-cb_i)_+ \le a_i^2/(4cb_i)$ for $b_i>0$ avoids testing which
current outputs would fail. At $r=41$ the following
[allowances](../FormalProof4FHE/TFHE/PBSOccupancyCertificate.lean)
suffice at each gate.

| Radius | Two distinct computed wires | All other gates |
|---:|---:|---:|
| $1/42$ | $2786^2\,2^{110}$ | $2786\,2^{113}$ |
| $1/44$ | $2786^2\,2^{104}$ | $2786\,2^{115}$ |
| $1/48$ | $2786^2\,2^{68}$ | $2786\,2^{79}$ |

The [pooled certificate](../FormalProof4FHE/TFHE/PBSOccupancyCertificate.lean)
only requires $\sum_{\rm gates} H/(4c)\le G\,2^{-41}$. An excessive
coincidence count would invalidate that sufficient test. It gives no
lower bound on the failure probability.

##### A tighter radius for shared-key circuits

[**Estimate.twelve86**](../FormalProof4FHE/TFHE/PBSEstimateTable.lean)
bounds the joint probability of a wrong bit or a radius violation
at any gate by $G/2^{40}$ at **$1/86$ turn** through depth twelve.
Here $G$ counts distinct NANDs, and depth counts NANDs from the inputs.
There is no bound on width or fan-out. The same theorem family gives
$G/2^{41}$ at $1/85$, $G/2^{42}$ at $1/84$, $G/2^{44}$ at $1/83$
and $G/2^{45}$ at $1/81$.

For arbitrary depth [**Estimate.ancestors86**](../FormalProof4FHE/TFHE/PBSEstimateTable.lean)
gives $L/2^{40}$ at $1/86$ for $L$ instructions if the requested
ancestor slice at every output, including that gate, has at most
2,251 instructions. At $1/85$ the limit is 2,263. There is no test
requiring that the ciphertexts be unique, have independent noise
coefficients or come from different keys.

**Combining the estimates.** On a first failure, each prior NAND
operand already satisfies its output contract. A primary input read
by this gate may instead fail its own $1/256$ test. Cover the two
read positions [even when they coincide](../FormalProof4FHE/TFHE/PBSChargeReads.lean).
The [new step inequality](../FormalProof4FHE/TFHE/PBSChargeFee.lean)
for $d\ge55$ uses the proved rotation price $Q_d$ with

$$
 c_d=2^{-79}+2^{-896}+2^{-630}+2^{-66}+Q_d.
$$

For a prefix ending in a new gate, its failure probability is bounded
by the previous probability plus $c_d$ plus the probability of a
lost comparison on that prefix. This follows from a union bound on
the first failure and the [guarded rotation estimate](../FormalProof4FHE/TFHE/PBSMarginLocal.lean).
This step never divides by the chance that earlier gates succeeded.
The [ancestor argument](#charging-only-the-requested-outputs) and
[expression argument](#depth-twelve-without-a-width-restriction)
can both use this step. The bounds using the smaller local cost from
the uniform-frame calculation remain available at the looser radii.

For $G\le2471$ the [whole-program formula](../FormalProof4FHE/TFHE/PBSEstimatePrefix.lean)
is $G(c_d+(8-i)2^{-e})$ where $2471-G=4e+i$ and $0\le i<4$.
The [expression test](../FormalProof4FHE/TFHE/PBSEstimateShape.lean)
uses $G(c_d+K2^{-e}+2^{-192})$. It can also bound deeper programs.
The residual $2^{-192}$ is a common upper bound on the numerical
long-branch term through 4,130 gates.

| Maximum unfolded NAND count at each wire | $K$ | $e$ |
|---:|---:|---:|
| 4,130 | 2,066 | 53 |
| 4,100 | 2,051 | 57 |
| 3,674 | 1,838 | 113 |

**Executable check.** [**Inspect.verify**](../FormalProof4FHE/TFHE/PBSInspectCheck.lean)
connects acceptance to the actual numbered-wire failure event. For
each program the checker tries its length and its distinct count as
upper bounds on $G$. In each case it tests the whole-program formula
and the three expression rows. It can round a requested denominator
up to a proved one and use radius inclusion. The
[forward wire check](../FormalProof4FHE/TFHE/PBSInspectValid.lean)
is equivalent to the existing reverse-list evaluator.
[**Inspect.reflects** and **complete**](../FormalProof4FHE/TFHE/PBSInspectTree.lean)
prove that the arithmetic count agrees with the unfolded expressions.
Store zero for a primary and $1+x+y$ for each gate on counts $x,y$.
Repeated operands contribute twice. Stop the test at the first
overflow. This avoids constructing expanded trees.

[**Inspect.gate86**](../FormalProof4FHE/TFHE/PBSInspectMonotone.lean)
and [**Inspect.twelve86**](../FormalProof4FHE/TFHE/PBSInspectScopes.lean)
prove that every valid list of length at most 2,285 **or** of depth
at most twelve passes the $1/86$ per-gate check.
The inherited checks in [**Compensated.sound**](../FormalProof4FHE/TFHE/PBSCompensatedCheck.lean)
remain available if the new estimates exceed the budget.

##### Depth twelve without a width restriction

[**Balanced.twelve72** and **Balanced.twelve69**](../FormalProof4FHE/TFHE/PBSBalancedTable.lean)
cover every fixed NAND circuit with maximum depth twelve, with
inputs at depth zero. If $G$ is the number of distinct NANDs, the
probability that any gate fails is at most $G/2^{41}$ at radius
$1/72$, or $G/2^{45}$ at $1/69$. Success requires the right bit
and a strict noise radius at every gate. Only the primitive law and
arithmetic hypotheses are used. Arbitrary fan-out, repeated operands,
reconvergence and a shared evaluation key are all allowed. This
is a joint bound for each fixed circuit. It does not condition on
survival of other gates.

A finer criterion uses the maximum number $N$ of internal occurrences
in **any one** unfolded gate expression, counting repeated subtrees
with multiplicity. All depth-twelve circuits have $N\le4095$. Each
row gives a sufficient condition, including for deeper circuits.

| Strict radius | Maximum $N$ | Joint failure at most |
|---|---:|---:|
| $1/42$ | 3,009 | $G/2^{189}$ |
| $1/44$ | 3,054 | $G/2^{183}$ |
| $1/46$ | 3,198 | $G/2^{164}$ |
| $1/48$ | 3,326 | $G/2^{147}$ |
| $1/55$ | 3,674 | $G/2^{101}$ |
| $1/69$ | 4,077 | $G/2^{48}$ |
| $1/69$ | 4,100 | $G/2^{45}$ |
| $1/72$ | 4,123 | $G/2^{41}$ |
| $1/72$ | 4,130 | $G/2^{40}$ |

**Why a large fan-out is allowed.** Use the expression schedule
below. In the counting proof only, order the primaries by decreasing
number of operand positions in the distinct graph. The
[reindexed trace](../FormalProof4FHE/TFHE/PBSRelabelTrace.lean)
reads the original values at inverse indices. All generated numbers
stay fixed. Label sums, first-loss witnesses and the
[availability of primary masks](../FormalProof4FHE/TFHE/PBSRelabelPrimary.lean)
transfer on the same sample.

In any remaining subgraph with $u$ edges, let $d$ be the number of
edges with largest endpoint equal to the last vertex. If that vertex
is primary, the $d$ smaller endpoints (including a possible loop)
are distinct primaries. Each has at least $d$ operand positions in
the original graph. Hence [**Relabel.square**](../FormalProof4FHE/TFHE/PBSRelabelMass.lean)
gives $d^2\le2g$ where $g$ counts distinct internal expressions.
If the last vertex is generated and $d\ge2$, its expression occurs
at least $d$ times. Counting occurrences beyond the first two in the
[capacity bound](../FormalProof4FHE/TFHE/PBSBalancedCapacity.lean)
gives [**Balanced.tied**](../FormalProof4FHE/TFHE/PBSBalancedTied.lean),
$2u+d\le N+3$. In either case $d\ge2$ implies $2u\le N+1$.

**Numerical test.** For $N\le4100$ take $K=2051$, $k=1858$ and
$e=57$. A group with $d\ge2$ has $u\le K$. If $u>k$ the bounds
above give $u+d\le2244$, so [the two-neighbor estimate](#comparing-two-earlier-neighbors-on-one-ring-tape)
costs at most $d\,2^{-57}$. Once $u\le k$ its whole-graph test
applies with $m=9$. Singletons can always use the long-branch
bound. The [induction](../FormalProof4FHE/TFHE/PBSBalancedTotal.lean)
charges at most $\min(K,u)2^{-57}$ plus the branch bound at $u$.
The [exact rational check](../FormalProof4FHE/TFHE/PBSBalancedCheck.lean)
adds the local failure allowance once per distinct gate.

##### Reordering a shared expression before counting

For each gate, expand its two operands back to their primary wires.
Use one representative of each unordered pair, so reversing two
operands creates the same expression. Count internal NAND occurrences
in this tree as $T$, distinct internal expressions as $g$, and
expressions appearing at least twice as $r$. Mark an input **early**
if it is primary or occurs at least twice. Let $k$ count distinct gates
whose two operands are early. These counts are taken separately for
each requested gate.

[**Expansion.through42** through **through72**](../FormalProof4FHE/TFHE/PBSExpansionTable.lean)
give the following unconditional bounds on **any** failure in the
circuit. $G$ counts distinct NANDs in the full program. Each row
requires the two size limits at every gate.

| Strict radius | Maximum $k$ | Maximum $g$ | Joint failure at most |
|---|---:|---:|---:|
| $1/42$ | 1,242 | 4,388 | $G/2^{189}$ |
| $1/44$ | 1,259 | 4,416 | $G/2^{183}$ |
| $1/46$ | 1,310 | 4,508 | $G/2^{164}$ |
| $1/48$ | 1,356 | 4,589 | $G/2^{147}$ |
| $1/55$ | 1,480 | 4,809 | $G/2^{101}$ |
| $1/69$ | 1,624 | 5,063 | $G/2^{48}$ |
| $1/72$ | 1,646 | 5,110 | $G/2^{40}$ |

All seven rows hold at **depth at most eleven** with no width or
fan-out restriction. Indeed $g+r\le T$, and every unique non-root
expression feeds a gate outside the $k$. There are at most $2(g-k)$
such operand positions. Thus $g\le1+r+2(g-k)$ and
[**Expansion.half**](../FormalProof4FHE/TFHE/PBSExpansionFront.lean)
gives $2k\le g+r+1\le T+1\le2^{\rm depth}$. At depth eleven
$k\le1024$ and $g\le2047$. Larger depths also qualify. For example
$T\le3291$ at each output suffices at $1/72$.

**Why reordering is valid.** An internal operand's occurrence count
is at least its parent's count. The
[sorted schedule](../FormalProof4FHE/TFHE/PBSExpansionOrder.lean)
therefore computes repeated expressions first, sorting by increasing
depth within each part. Only one instruction is generated for each
distinct expression. The choice of representatives and this schedule
are proof devices. [The evaluation identity](../FormalProof4FHE/TFHE/PBSExpansionEval.lean)
uses commutativity for both logic and ciphertext evaluation. It holds
pointwise for the same ciphertexts, twiddles, masks and errors. Each
earlier instruction in the new schedule [matches a previous gate](../FormalProof4FHE/TFHE/PBSExpansionSource.lean)
in the original execution, including when some of these gates fail.
[**Expansion.increment**](../FormalProof4FHE/TFHE/PBSExpansionPrice.lean)
can therefore charge one new failure as in the slice argument below.

When two pairs have the same larger operand number, their common
operand is early. Every pair with no larger number then has two
early operands. This [proves the hypothesis](../FormalProof4FHE/TFHE/PBSExpansionTaper.lean)
of the [long-branch bound](#long-branches-and-joins) at $k$.
For any $e,m$ satisfying the whole-graph test at $k$, the
[rate before rounding](../FormalProof4FHE/TFHE/PBSExpansionCheck.lean)
is

$$
  2^{-p}+k2^{-e}
  +\frac{209}{28}\,2^{40}(181/209)^{5516-(g-1)}
$$

for $1\le g\le5517$. The first term pays once for the new gate.
The others cover pivot loss in its whole reordered program.
[Removing duplicates](../FormalProof4FHE/TFHE/PBSExpansionCache.lean)
preserves these size tests. The bound does not impose a distribution
on any intermediate coefficient.

##### Comparing two earlier neighbors on one ring tape

Let $G$ count distinct NANDs after caching identical and swapped
pairs. The [numerical bounds](../FormalProof4FHE/TFHE/PBSDoubleViewTable.lean)
cover **any failure** anywhere in a fixed circuit. The wiring, input
count, fan-out and depth are unrestricted subject to the stated size
limit.

| Strict radius | Maximum $G$ | Joint upper bound |
|---|---:|---:|
| $1/72$ | 2,297 | $G/2^{40}$ |
| $1/69$ | 2,298 | $G/2^{40}$ |
| $1/55$ | 2,254 | $2^{-40}$ |
| $1/55$ | 2,186 | $2^{-57}$ |
| $1/42$ | 1,699 | $G/2^{189}$ |
| $1/44$ | 1,723 | $G/2^{183}$ |
| $1/46$ | 1,799 | $G/2^{164}$ |
| $1/48$ | 1,867 | $G/2^{147}$ |
| $1/55$ | 2,051 | $G/2^{101}$ |
| $1/69$ | 2,263 | $G/2^{48}$ |
| $1/72$ | 2,291 | $G/2^{41}$ |

The separate [ancestor test](#charging-only-the-requested-outputs)
also improves. For $L$ instructions, if each requested output and its
ancestors use at most 2,263 instructions, the bound is $L/2^{40}$ at
$1/72$ turn. At most 1,835 instructions per such slice suffice for
$L/2^{147}$ at $1/48$ turn.

**At least two distinct earlier neighbors.** Consider a nonempty
subset of the $d$ pairs at the latest vertex. Probe the value there
twice, at $x,x'$. For a neighbor $y$, write
$D(y)=\operatorname{label}(x,y)-\operatorname{label}(x',y)$.
Choose the two most recent distinct earlier neighbors $y,z$. In a
collision the target cancels. The remaining equation is
$D(y)+D(z)+B=0$, where $B$ depends on the probes and registers
strictly earlier than both neighbors. It can include a self-pair.
[**DoubleView.neighbors**](../FormalProof4FHE/TFHE/PBSDoubleViewPair.lean)
uses the two guarded comparisons in order. Both keep **the same ring
tape**. Outside the heavy values, lifting these two comparisons costs
at most $2^{2(i+1)}$ for cutoff $i$.

The [finite dot product](../FormalProof4FHE/TFHE/PBSDoubleViewCompare.lean)
of the two count tables is at most the mean of their squared norms,
by $2ab\le a^2+b^2$. Each squared norm counts collisions on one
source, which satisfy the smoothed rectangle test. Translating both
probes by the same amount and the other two corners by its negative
preserves that test. Consequently [both row and column averages](../FormalProof4FHE/TFHE/PBSDoubleViewShift.lean)
are at most $2^{-2594}$. The [weighted sum](../FormalProof4FHE/TFHE/PBSDoubleViewSchur.lean)
loses only the factor $2^{16}$ from the second moment of the probe
density. These changes of counting variables do not add randomness
to encryption or evaluation.

**One earlier neighbor, possibly with a self-pair.** The
[direct count](../FormalProof4FHE/TFHE/PBSDiagonalEdge.lean) fixes
the label sum at $x,y$ and optionally $x,x$. Coordinatewise write
$a=-x-y$ and $b=-2x=2a+2y$. For the rounding residual $u$ of $a$,
the relative carry
$J(u)=\lfloor(2y+2u+131072)/262144\rfloor$ takes at most three
consecutive values. For $0\le d'<22272$, the [packed integer](../FormalProof4FHE/TFHE/PBSDiagonalPack.lean)

$$
 u+131072+22272-d'+22272(J(u)-J(-131072))
$$

lies in $[0,328960)$ and recovers the carry and $u-d'$. Seven
positivity bits suffice to [recover the digits](../FormalProof4FHE/TFHE/PBSDiagonalRecovery.lean).
Working from low to high, the doubled digit's parity is known from
the carry and lower digits. The label sum then gives the first
digit's parity. The high mark distinguishes $-2$ from $0$, and the
positivity bit distinguishes $-1$ from $1$. This encoding determines
the smoothed word $x+d'$, giving the uniform bound
$(2^7\cdot328960/2^{32})^{394}\le2^{-2628}$. A self-pair alone
uses the preceding one-vertex calculation.

**Accounting.** For $g$ remaining edges, the [combined charge](../FormalProof4FHE/TFHE/PBSDoubleViewPeel.lean)
for removing the $d$ pairs is at most $d\,2^{39-i}+2^{-h}$ if
$g+d+2i+2h\le2554$. The first term includes all heavy-value
exceptions for this group. The second includes the union over subsets
and the 2,048 addresses. Substituting into the
[ancestor calculation](../FormalProof4FHE/TFHE/PBSDoubleViewPlan.lean)
gives $G(2^{-p}+(8-j)2^{-e})$ when $0\le j<4$ and
$G+j+4e\le2471$. The whole-graph test for $g$ edges uses
$4e\le2472$ and
$2(m+1)g+45m^2<m(2(2473-4e)+45)$.

##### Charging only the requested outputs

Fix arbitrary bits and wiring before sampling. The failure event includes
**every** gate, including gates whose output is never read again. Let $G$
count distinct NANDs after the same-operand and swapped-operand cache.
[**Rooted.per72**, **joint55** and the other numerical results](../FormalProof4FHE/TFHE/PBSRootedStock.lean)
give the following bounds using the primitive law and stock arithmetic.

| Strict radius | Maximum $G$ | Joint upper bound |
|---|---:|---:|
| $1/72$ | 1,989 | $G/2^{40}$ |
| $1/55$ | 1,957 | $2^{-40}$ |
| $1/55$ | 1,906 | $2^{-57}$ |
| $1/42$ | 1,540 | $G/2^{189}$ |
| $1/44$ | 1,558 | $G/2^{183}$ |
| $1/46$ | 1,615 | $G/2^{164}$ |
| $1/48$ | 1,666 | $G/2^{147}$ |
| $1/55$ | 1,804 | $G/2^{101}$ |
| $1/69$ | 1,963 | $G/2^{48}$ |
| $1/72$ | 1,984 | $G/2^{41}$ |

There is also a test with **no bound on total length** $L$.
[**Rooted.fits**](../FormalProof4FHE/TFHE/PBSRootedCost.lean)
checks the size of each gate's ancestor program, including the gate
itself. Sizes up to 1,962 give $L/2^{40}$ at $1/72$, up to 1,965 give
$L/2^{40}$ at $1/69$, and up to 1,641 give $L/2^{147}$ at $1/48$.
These bounds permit arbitrary fan-out, shared ancestors and repeated
operands. A path of unbounded length still needs a separate argument.

**One local charge per gate.** Write $B$ and $A$ for the events
of some failure before and through a particular gate. Keeping just
its two inputs and their ancestors gives the event $C$ of any earlier
failure there. Including the gate gives $D$. These are events on the
*same* sampled key and primary inputs. A cached duplicate need not
add a gate to $D$. The [two directions of the slice comparison](../FormalProof4FHE/TFHE/PBSRootedOrigin.lean)
give $A\subseteq B\cup D$ and $C\subseteq B\cap D$. Hence

$$
 \Pr(A)-\Pr(B)\le\Pr(D)-\Pr(C)
     \le 2^{-p}+\Pr(\text{pivot loss in the slice}).
$$

The second inequality follows from the [increment of the paid part](../FormalProof4FHE/TFHE/PBSRootedStep.lean)
of the earlier [first-failure decomposition](#bounding-the-first-failure-on-the-whole-graph).
In particular the local cost $2^{-p}$ is incurred once even when
the same ancestors occur in many slices. This calculation never
conditions on the success of the earlier gates.

**How the graph bound improves.** Give each gate its two operand
numbers, larger first. For a slice with $g$ gates and $m$ requested
outputs, fix a number $a$. Let $d$ count pairs with first number $a$
and $r$ those whose first number exceeds $a$. The $d+r$ results must
be produced after $a$. Every result after $a$ is requested or is an
input to one of the $r$ gates. Thus $d+r\le m+2r$, including when $a$
is a primary wire. The [slice invariant](../FormalProof4FHE/TFHE/PBSRootedSlice.lean)
and [two cardinality bounds](../FormalProof4FHE/TFHE/PBSRootedRanges.lean)
give $(g-r)+d\le g+m$. When $m=1$, the [group estimate](#counting-overlapping-digit-intervals)
therefore applies at every vertex if $g+3e\le2118$. It pays at most
$g2^{-e}$ for a pivot loss anywhere in the slice.

**Summing over all prefixes.** If $G+i+3e\le2118$ with $0\le i<3$,
use the extra room at shorter prefixes to increase $e$ by one for
every three gates removed. [**Rooted.geometric**](../FormalProof4FHE/TFHE/PBSRootedGeometric.lean)
proves the joint bound $G(2^{-p}+(6-i)2^{-e})$. At $G=1989$ take
$p=42,e=43,i=0$. The resulting rate is exactly $2^{-40}$.

##### Counting overlapping digit intervals

For the seven signed base-four switch digits, write $H_n(j)$ for the
height bound on a difference $j$ at $n+1$ digits. Adjacent heights are
equal or differ by a factor of two. If $M_n$ sums the heights and
$E_n$ sums just those matching the next height cyclically, the
[exact recurrence](../FormalProof4FHE/TFHE/PBSTentSeries.lean) is

$$
 3M_{n+1}+E_n=28M_n,\qquad 3E_{n+1}+4E_n=4M_n .
$$

Starting at $(10,4)$ gives $(6378880,800512)$ at $n=6$.
For two probes of the last vertex, all values at the selected older
neighbor satisfying one fixed label difference have the same digit
difference $j$ per coordinate. Let $B=262144$, $W=22272$, and
$T_l(z)=\max(l-|z|,0)$. At offset $z$ from $jB$ the
[smoothed interval count](../FormalProof4FHE/TFHE/PBSTentRegion.lean)
is at most $H_6(j)T_{B+W}(z)$.

To account for the overlap of adjacent intervals and smoothing of
both probes, use

$$
 f(z)=4T_{182187}(z)-2T_{79957}(z)+T_W(z).
$$

Summing $H_6(j)f(z)$ over shifts $jB$, with offsets centered modulo
$2^{32}$, [covers twice the interval count](../FormalProof4FHE/TFHE/PBSTentPrice.lean)
with an extra $H_6(j)T_W(z)$ near the center. The
[averaging inequality](../FormalProof4FHE/TFHE/PBSTentAverage.lean)
uses this extra amount to pay for the difference of the two counting
offsets. All offsets are auxiliary sums in the proof. No new mask,
error or encryption enters the implementation.

The [total fee](../FormalProof4FHE/TFHE/PBSTentFee.lean) per period
is 120478210162. Both row and column means of the resulting
nonnegative kernel on 394 words are at most

$$
 \left(\frac{6378880\cdot120478210162}{2(2^{32})^2}\right)^{394}
 \le 2^{-2200}.
$$

[**Tent.area_bound**](../FormalProof4FHE/TFHE/PBSTentNorm.lean)
uses the squared density estimate $2^{16}$ for a bound of $2^{-2184}$.
This calculation retains the common ring tape. Only the counting
measure factors over the 394 coordinates.

For a latest group of size $d$ among $g$ remaining edges,
[**Tent.peel**](../FormalProof4FHE/TFHE/PBSTentPeel.lean) gives a
charge $d2^{39-i}+2^{-k}$ if $g+d+i+2k\le2161$.
After moving $j$ vertices to the front, take $i=40+e+11j$ and
$k=e+11j+1$. This permits removal when $g+d+33j+3e\le2119$.
Moving a vertex instead costs a factor of 2,048. The
[whole-graph test](../FormalProof4FHE/TFHE/PBSFanInEstimate.lean)
excludes $m$ moves from an initial graph of size at most $G$ when
$3e\le2119$ and

$$
 2(m+1)G+34m^2<m(2(2120-3e)+34).
$$

For example [**FanIn.per72**](../FormalProof4FHE/TFHE/PBSFanInTable.lean)
uses $G=1676,e=41,m=10$. The larger limits in the preceding section
follow by bounding each new error on a slice, avoiding these moves.

##### Bounding the first failure on the whole graph

The bits and all connections are fixed before sampling one shared key
and the primary encryptions. Each bound covers the event of **any**
wrong output or violation of a strict radius. Here $G$ counts NANDs
after eliminating repeated requests with the same operands, including
swapped operands. No limit is imposed on the number of times an output
is used, or on how the branches reconverge.

| Strict radius | Maximum $G$ | Joint upper bound |
|---|---:|---:|
| $1/72$ | 1,404 | $G/2^{40}$ |
| $1/55$ | 1,385 | $2^{-40}$ |
| $1/55$ | 1,356 | $2^{-57}$ |
| $1/42$ | 1,020 | $G/2^{189}$ |
| $1/44$ | 1,040 | $G/2^{183}$ |
| $1/46$ | 1,094 | $G/2^{164}$ |
| $1/48$ | 1,134 | $G/2^{147}$ |
| $1/55$ | 1,255 | $G/2^{101}$ |
| $1/69$ | 1,390 | $G/2^{48}$ |
| $1/72$ | 1,403 | $G/2^{41}$ |

See [**Padded.per72** and **Padded.joint55**](../FormalProof4FHE/TFHE/PBSPaddedRates.lean),
[**Padded.circuit55**](../FormalProof4FHE/TFHE/PBSPaddedRank.lean)
and the [other radii](../FormalProof4FHE/TFHE/PBSPaddedTable.lean).

**Arbitrary width.** Each individual gate has exactly the same output
in its [ancestor schedule](../FormalProof4FHE/TFHE/PBSPaddedCones.lean).
The $1/55$ bounds above therefore give $L/2^{40}$ for any length $L$
when each gate including its ancestors has at most 1,385 distinct
NANDs, or $L/2^{57}$ at most 1,356. At depth $h$ the number of
[distinct ancestors including the gate](../FormalProof4FHE/TFHE/PBSPaddedDepth.lean)
is at most $2^h-1$. For [depth at most ten](../FormalProof4FHE/TFHE/PBSPaddedTen.lean)
the bounds are $L/2^{178},L/2^{173},L/2^{137},L/2^{91}$ at
$1/42,1/44,1/48,1/55$ respectively. These follow by adding the
individual ancestor bounds. They do not require independence between
the events or accurate outputs on other branches.

**Remaining event at unrestricted depth.** Let $F$ be the probability
of failure. Read switch requests in execution order and stop at the
first failure. A request has a unit pivot if there is a translation of
the switch table taking coefficient one on this request and zero on all
earlier ones. Write $E$ for the probability of a failure with a lost
unit pivot somewhere *up to and including* that first failure. A loss
without failure contributes zero, as does a loss strictly after the
first failure.

For the signed correction $C$ and local term $L_0$ in the
[one-response identity](#one-switch-response-in-arbitrary-nand-circuits),
the [forward calculation](../FormalProof4FHE/TFHE/PBSForwardBounds.lean)
gives, with the same $p,q,J$ as in that identity,

$$
 C\le E\le F,\qquad
 0\le F-E\le L_0\le J2^{-p}+(G-J)2^{-q}.
$$

This holds for any schedule, counting its own instructions. To use $G$
distinct gates, apply it to the compact schedule, which suffices to
bound all original outputs. The two expressions $C$ and $E$ retain
different information about the same unresolved cases. In particular
the nonnegative event $E$ and the signed sum $C$ differ by at most
$L_0$. No small bound on $E$ or on $C$ for every schedule is proved.

* [**Forward.exchange**](../FormalProof4FHE/TFHE/PBSForwardMotion.lean)
  preserves every previously stored register while averaging a movable
  response. It fixes the ring tape, all errors and the initial
  registers. The direction depends on the observed requests.
* [**Forward.equal**](../FormalProof4FHE/TFHE/PBSForwardRetained.lean)
  gives equality for every real test of the entire file on a prefix
  with accurate outputs and unit pivots. The comparison weights
  are restricted to the same test of pivot availability. No
  conditional distribution is posited.
* [**Forward.cost**](../FormalProof4FHE/TFHE/PBSForwardHit.lean)
  charges the first error with all pivots available to the corresponding
  part of the local payment. [**Forward.partition**](../FormalProof4FHE/TFHE/PBSForwardEvents.lean)
  and **Forward.formula** sum these disjoint events exactly.

**One count for every prefix.** A loss on an otherwise movable history
gives a nonempty subset of the program edges with zero sum of their
binary switch-slot labels. Each endpoint of this subset already has
its value before that loss. To apply a single graph estimate, the
[completed trace](../FormalProof4FHE/TFHE/PBSPaddedFill.lean)
keeps each vertex up to loss unchanged. For later vertices use an
auxiliary finite sum with one coordinate per vertex. These coordinates
never enter a ciphertext. The
[comparison inequality](../FormalProof4FHE/TFHE/PBSPaddedSupply.lean)
survives completion at the same cost. Before loss it uses the original
inequality, restricting a test by agreement on earlier vertices.
After loss, permuting the unused coordinate gives the reference term
for cell zero. This term is needed only on the part excluded by the
original guard. [**Padded.transfer**](../FormalProof4FHE/TFHE/PBSPaddedGraph.lean)
and [**Padded.detect**](../FormalProof4FHE/TFHE/PBSPaddedDetect.lean)
therefore pay for the whole graph once. For up to 1,356 distinct
NAND instructions this replaces a bound of $G2^{-57}$ for pivot loss
by $G2^{-68}$.

**Choosing thresholds.** For $G\le g$, let $2^{-e}$ be the desired
per-edge loss allowance. With $i$ vertices already moved to the
front of the summation, use density threshold $2^{108+11(a+i)}$.
An edge group of size $d$ from the current last vertex can be removed
when the current edge count plus $d+33i+2e+11a$ is at most 1,778.
Otherwise moving the vertex removes at least
$1779-g-2e-11a-34i$ edges between unmoved vertices. The
[integer test](../FormalProof4FHE/TFHE/PBSPaddedRoom.lean) checks
$e\le68+11a$, $e+11m\le889$ and

$$
 (m+1)g+m(2e+11a)+17m^2<1796m .
$$

This precludes $m$ moves. The [induction](../FormalProof4FHE/TFHE/PBSPaddedEstimate.lean)
pays 2,048 cells per move from the next factor $2^{-11}$.
For example $g=1404,e=41,a=0,m=9$ meets the test. At radius $1/72$
the local payment is at most $G2^{-42}$.

##### Long branches and joins

Number the primary wires first, then each gate output in evaluation
order. Represent each NAND by the pair of input wire numbers $(a,b)$,
larger first. For this test the pairs must be distinct. Sort them by
$a$. If two distinct pairs have the same $a$, **all** pairs with that
$a$ must lie within the first $k$ positions. Later pairs can use an
older wire any number of times, including across branches. Pairs of
the form $(a,a)$ are allowed. The order for this test does not change
the evaluation. See [**Leaf.tapered**](../FormalProof4FHE/TFHE/PBSLeafTaper.lean)
and [**Leaf.accepts**](../FormalProof4FHE/TFHE/PBSLeafBranches.lean).

| $k$ | Maximum gates $G$ | Strict radius | Joint upper bound |
|---:|---:|---:|---:|
| 1,356 | 5,176 | $1/55$ | $G/2^{40}$ |
| 1,356 | 5,117 | $1/55$ | $2^{-40}$ |
| 1,356 | 5,000 | $1/55$ | $2^{-57}$ |
| 1,002 | 4,804 | $1/55$ | $2^{-89}$ |
| 1,002 | 4,583 | $1/48$ | $2^{-135}$ |
| 1,002 | 4,409 | $1/44$ | $2^{-171}$ |
| 1,002 | 4,379 | $1/42$ | $2^{-177}$ |

See [**Leaf.through55** and **Leaf.once55**](../FormalProof4FHE/TFHE/PBSLeafLimits.lean)
and the [other bounds](../FormalProof4FHE/TFHE/PBSLeafTable.lean).

The proof removes one edge with the largest $a$ at a time until at
most $k$ remain. If the removed edge participates in a zero binary
sum, its signed digit pattern belongs to the
[finite list](../FormalProof4FHE/TFHE/PBSLeafSpan.lean) determined by
the remaining $m$ edges. There is no restriction on dependencies
among those $m$ edges. For a primary wire, [shifting 394 mask words](../FormalProof4FHE/TFHE/PBSLeafSource.lean)
by multiples of $2^{18}$, or $2^{17}$ for $(a,a)$, gives probability
at most $2^{-5516}$ for any one pattern. For generated wires the
[comparison](../FormalProof4FHE/TFHE/PBSLeafTrace.lean) uses the
same ring tape in the digit list and the output. The completed trace
preserves both bounds. [Removing the edge](../FormalProof4FHE/TFHE/PBSLeafPeel.lean)
costs at most $2^{40}(181/209)^{5516-m}$. For $1\le G\le5517$,
summing these costs and applying the arbitrary-graph test to the
remaining edges gives the joint upper bound

$$
 k2^{-e}+\frac{209}{28}\,2^{40}(181/209)^{5517-G}+G2^{-p}.
$$

**Explicit example.** Given $x,y$, compute $u=\mathrm{NAND}(x,y)$,
then $\mathrm{NAND}(u,x)$ and $\mathrm{NAND}(u,y)$. Apply 2,556
self-NANDs to each branch, alternating the two branches. The final
NAND of their outputs decodes to XOR.
[**Leaf.xor5116**](../FormalProof4FHE/TFHE/PBSLeafXor.lean) covers
both that result and all 5,116 gates at $1/55$ within one $2^{-40}$
budget. **Leaf.xor5176** gives $5176/2^{40}$ for 2,586 self-NANDs on
each arm. Both proofs use one key throughout.

##### Counting only until the first failure

The [stopped log](../FormalProof4FHE/TFHE/PBSStoppedTrace.lean)
records every later switch request and rotation frame through the first
failed output, or the end of the program if no failure occurs. A frame
consists of the body cell and the mask angles. For any fixed present
frame $y$, the later evaluation starts with its ciphertext already
in the register file. [Replaying just the observed frames](../FormalProof4FHE/TFHE/PBSStoppedReplay.lean)
then reproduces the stopped log and its success or failure.

Fix the key apart from the switch-mask table $W$, and fix the present
registers. For an accepted frame $y$, let $N_y$ be the tables that
produce $y$ at this gate. A direction is a choice of one coefficient
for each switch slot over the ring of 16-bit words. It acts on a
request by the signed digit sum used in key switching. If a direction
gives one on the current request and zero on every request in a later
log, translation of $W$ leaves that log unchanged and averages the
current response over **all** masks. The
[contribution cancels exactly](../FormalProof4FHE/TFHE/PBSStoppedCancel.lean)
even if later requests are mutually dependent. Requests after the
first failure impose no constraint.

Let $B_y$ consist of tables whose continuation from $y$ fails and
whose stopped log admits no such direction. Put $M$ equal to the
number of switch-mask tables. At this file the exact contribution to
the signed correction $C$ defined below is the
[integer count](../FormalProof4FHE/TFHE/PBSStoppedScore.lean)

$$
 M^{-2}\sum_{y\ {\rm accepted}}
 \left(M\lvert N_y\cap B_y\rvert-\lvert N_y\rvert\lvert B_y\rvert\right).
$$

[**Stopped.exact_total**](../FormalProof4FHE/TFHE/PBSStoppedAccount.lean)
averages and sums these counts with the same comparison weights as
$C$. The counts can be negative. This is an exact finite expression
and there is no claim that enumerating the tables is practical.

##### Sharper bounds for linked suffixes

The following [joint bounds](../FormalProof4FHE/TFHE/PBSParityExamples.lean)
apply to the actual fixed program with one shared key. Linked means
that each gate after the first reads the latest output on at least
one socket. The other socket is unrestricted. In the last column
each gate reads the latest output twice, starting by reading the
first primary twice. All columns cover a wrong bit or violation of the
strict radius at any gate.

| Radius | Maximum $G$ for column 3 | Joint bound | Linked, $G\le4096$ | Self-NAND, $G\le4096$ |
|---|---:|---:|---:|---:|
| $1/42$ | 4,379 | $G/2^{190}$ | $2^{-178}$ | $2^{-180}$ |
| $1/44$ | 4,409 | $G/2^{184}$ | $2^{-172}$ | $2^{-182}$ |
| $1/46$ | 4,501 | $G/2^{165}$ | $2^{-153}$ | $2^{-163}$ |
| $1/48$ | 4,583 | $G/2^{148}$ | $2^{-136}$ | $2^{-146}$ |
| $1/55$ | 4,804 | $G/2^{102}$ | $2^{-90}$ | $2^{-101}$ |
| $1/69$ | 5,060 | $G/2^{49}$ | $2^{-37}$ | $2^{-48}$ |

See [**Parity.joint42** and related bounds](../FormalProof4FHE/TFHE/PBSParityJoint.lean)
and [**Parity.diagonal**](../FormalProof4FHE/TFHE/PBSParitySelf.lean).
The different exponents at $1/42$ and $1/44$ reflect which local
estimates are tightest in the proof. A certificate for a smaller
radius also applies to a larger one.

At $1/72$ the bound is $G/2^{42}$ through 5,093 gates. At $1/55$
one budget of $2^{-61}$ covers 5,000 gates.
The [terminal estimates](../FormalProof4FHE/TFHE/PBSParityTerminal.lean)
also apply to the corrections from a linked suffix of **any** program.
After an arbitrary earlier prefix, the last 4,096 linked corrections
change $C$ by at most $2^{-249}$ in absolute value, or at most
$2^{-61}$ for 5,000. Each earlier correction still evaluates its
entire continuation including this suffix. The suffix estimate
alone gives no bound on the earlier corrections.

**Counting unit pivots.** The earlier signed list count controlled
the loss of a stride-four shift. For exact cancellation we need a unit
shift. When that shift is unavailable, the
[doubled marks](../FormalProof4FHE/TFHE/PBSParityColumns.lean)
modulo four vanish on directions annihilating all earlier requests.
With $m$ earlier requests, at most $m$ chosen slots suffice to
recover all slot parities. For the digits $-2,-1,0,1$ the remaining
ambiguity is the sign at magnitude one. At each of 2,758 places
[encode](../FormalProof4FHE/TFHE/PBSParityDigit.lean) whether the
digit is $+1$, plus the selected parity information. This costs
at most two, three or four symbols when zero, one or two slots
are selected. Thus the
[list size](../FormalProof4FHE/TFHE/PBSParitySize.lean) is bounded
by $(9/4)^{2758}(4/3)^m=2^{5516}(3/4)^{5516-m}$. It fits the
same signed list estimate, now for unit shifts.

For a linked segment whose first request is active, the
[unconditional mass of losing a unit pivot](../FormalProof4FHE/TFHE/PBSParitySequence.lean)
during $m\le5516$ further gates is bounded by
$Q_m=(209/28)2^{40}(181/209)^{5516-m}$. This bounds the joint
event of activity and loss. The starting registers may depend on
the entire ring tape and all primitive errors, and are held fixed
as the switch table varies. Maximizing over these registers bounds
the [absolute correction](../FormalProof4FHE/TFHE/PBSParityTwoSides.lean)
even when averaging over a comparison prefix. For any test valued in
$[0,1]$ the [variation estimate](../FormalProof4FHE/TFHE/PBSParityVariation.lean)
uses the test and its complement. Summing gives a
[total allowance](../FormalProof4FHE/TFHE/PBSParityCut.lean) of
$(181/28)Q_m$ for the last $m$ corrections.

**Limit of this proof method.** With probability at least
$1-2^{-40}$, a linked program of length at least 5,117 passes
the existing stride-four test at most 5,573 times in total.
[**Parity.ceiling5117**](../FormalProof4FHE/TFHE/PBSParityCapacity.lean)
combines the unit bound for the first 5,117 actual requests with
the deterministic inequality $14S+2U\le88256$ for stride-four
and unit counts. This restricts that test. It implies no lower
bound on failure of the actual circuit.

##### Comparing rounded records one column at a time

For this argument a record is the entire chronological list of
starting cells and cyclic mask bins. This gives a new reduction and a
proved limit on its use. The [circuit certificates](#summing-the-charges-for-groups-of-requests)
do not depend on satisfying this reduction.

Hold the input ciphertexts, secret, ring masks and every primitive
error fixed. One [column](../FormalProof4FHE/TFHE/PBSColumnLawAffine.lean)
of the switch table consists of 5,516 words of 16 bits. For a fixed
request $c$, output word $i$ is exactly $a_i(c)+q_c(w)$ modulo 65536,
where $a_i$ is the response with zero switch masks and $q_c$ is the
signed linear form on column $w$. There are 630 such columns.
The [frame representation](../FormalProof4FHE/TFHE/PBSLoggedFrame.lean)
reconstructs every ciphertext including the masks. The
[request rule](../FormalProof4FHE/TFHE/PBSLoggedPlan.lean) may read
any earlier output, including the same output twice.

At a fixed step fix all words except one. In the varying word, write
$u=32b+r-16\bmod65536$ with $0\le b<2048$, $0\le r<32$.
The possible starting cells for fixed $b$ depend on
$$
 \operatorname{nearest}_5
  (a+s_i r-\operatorname{trunc}((c+r)/2))
$$
for fixed signed integers $a,c$ and secret bit $s_i$.
[Signed truncation](../FormalProof4FHE/TFHE/PBSSliceCellMove.lean)
makes this a monotone function of $r$ in one of the two directions,
spanning at most two adjacent cells. Each observation therefore
specifies a [cyclic interval](../FormalProof4FHE/TFHE/PBSSliceCellInterval.lean)
of words. There are at most 4,096 observations. For a uniform word,
the [expected value](../FormalProof4FHE/TFHE/PBSSliceCellWidth.lean)
of 32 divided by its interval size is at most two.
[Adaptivity](../FormalProof4FHE/TFHE/PBSTranscriptRecord.lean) still
allows at most $4096^G$ records when varying this column for $G$ gates.

Consider a comparison sum over one uniform vector of 630 words per
request. Only the proof uses these independent coordinates.
The actual computation uses the same switch table at every step.
Given a candidate record $y$, compute the requests $c_j$ from it.
For one fixed column and fixed values of all other response words at
each step, let $I_j$ be the words yielding the prescribed frame.
The [test](../FormalProof4FHE/TFHE/PBSColumnLawCross.lean)
asks for the following inequality for every such choice,
$$
 \frac{\prod_j |I_j|}{65536^G}
 \le \Pr_{w}\big[\forall j,\ a_i(c_j)+q_{c_j}(w)\in I_j\big]+\delta .
$$
The right side is one count on a single column. There is
no adaptive evaluation inside that count. All requests are fixed
by the candidate record. Applying the same test across
[630 changes of column](../FormalProof4FHE/TFHE/PBSColumnLawCompare.lean)
costs at most $630\cdot4096^G\delta$.

After caching equal requests, let $R$ be the **comparison** probability
of an accurate run with all requests active that fails this test.
The probability averages the original primitives outside the comparison
sum. For $\delta=G/(2^{p+11}4096^G)$ the
[stock result](../FormalProof4FHE/TFHE/PBSLoggedStock.lean) is
$$
 \Pr_{\rm shared}[\text{any failure}]\le R + G2^{-p},
$$
with $p=189,183,147$ at denominators 42, 44 and 48.
The local primitive bound pays for errors and inactive requests
in the comparison. No independence of intermediate errors or
conditional distribution of a shared-key history is assumed.

**Where matching the whole record must fail.**
Fix all draws other than the switch masks. For any adaptive request
rule, each specified comparison record has probability at most
$2^{-6933G}$ by the [cyclic frame count](../FormalProof4FHE/TFHE/PBSLogLimitMass.lean).
There are at most $2^{16\cdot5516\cdot630}$ shared tapes. From
$G=8020$ onwards the [total comparison probability](../FormalProof4FHE/TFHE/PBSLogLimitTape.lean)
of records reachable with **any** such tape is at most $2^{-1380}$.
The [column comparison](../FormalProof4FHE/TFHE/PBSLogLimitGap.lean)
limits the mass of covered but unreachable records to
$630\cdot4096^G\delta$. Thus
$1\le G2^{-p}+R+2^{-1380}$.
[**LogLimit.incompatible**](../FormalProof4FHE/TFHE/PBSLogLimitStock.lean)
rules out the sufficient condition $R\le G(2^{-40}-2^{-p})$ for
$8020\le G<2^{40}$. This is an obstruction to the whole-record test.
It gives no lower bound on the probability of an incorrect output,
and it does not establish tightness of any earlier size limit.

##### Charging only first failures at uncovered gates

[**Offset.exact_risk**](../FormalProof4FHE/TFHE/PBSOffsetChain.lean)
uses the same [column representation](#comparing-rounded-records-one-column-at-a-time)
without a support comparison. Let $P_G$ be the probability of at
least one wrong output or miss of the strict radius in the original
experiment. In a comparison sum, replace the switched mask vector by
a uniform vector at each request, keeping the actual phase and the
original secret, ring tape, errors and primary draws. Write $B_G$ for
the probability of a miss in this sum. Inactive requests still run.
The [one-step budget](../FormalProof4FHE/TFHE/PBSHybridTable.lean)
gives $B_G\le G2^{-p}$ with $p=190,184,148$ for $d=42,44,48$,
respectively. This follows by including accurate inactive requests
among the comparison losses when bounding $B_G$.

For each prefix of length $j$ consider **only** the records whose
[first failure](../FormalProof4FHE/TFHE/PBSEndpointTest.lean)
occurs at $j$. At column $i$, columns below $i$ use the comparison
vectors and columns above $i$ use the shared table. Fix all these
other coordinates. For each selected record $y$ reconstruct the
requests and the cyclic intervals $I_r$ for this column, $1\le r\le j$.
With these requests fixed, form the [signed difference](../FormalProof4FHE/TFHE/PBSOffsetFixed.lean)
$$
 D_i(y)=
 \Pr_w[\forall r,\ a_i(c_r)+q_{c_r}(w)\in I_r]
 -\prod_{r=1}^j \frac{|I_r|}{65536}.
$$
Sum over those records, average over the other coordinates and
original draws, and [sum over the 630 columns](../FormalProof4FHE/TFHE/PBSOffsetTotal.lean)
to obtain $C_j$. The [disjoint first failures](../FormalProof4FHE/TFHE/PBSEndpointAppend.lean)
give the exact identity
$$
 P_G=B_G+\sum_{j=1}^G C_j.
$$
The terms retain both signs, even for linearly dependent requests.
In particular there is no penalty for unreachable records that
stay accurate. This identity alone provides no small upper bound
for the signed sum.

**Which gates can be dropped from the sum?** For $42\le d\le76$
inspect either the whole prefix ending at a gate or its own dependency
cone, with or without caching. Call a gate covered when any of these
lists has size at most 2,505 or is [linked](#branching-prefixes-and-linked-continuations)
with size at most 5,297. Also include lists with an arbitrary opening
of at most 1,994 gates and a linked continuation through 5,290 gates
in total. The [cone equality and charge](../FormalProof4FHE/TFHE/PBSScreenCover.lean)
give $P_j-P_{j-1}\le2^{-40}$ for such a gate, so $C_j\le2^{-40}$
as well. This uses the *joint* estimates for the selected list.
Entirely covered circuits have $P_G\le G2^{-40}$ without any width
limit. Repeated operands and overlapping cones use identical
ciphertexts, including at a join.

Let $U$ be the uncovered gates. When $U$ is nonempty the
[sufficient inequality](../FormalProof4FHE/TFHE/PBSScreenUnknown.lean)
is
$$
 \sum_{j\in U} C_j \le |U|2^{-40}-G2^{-p}.
$$
[**Screen.stock42**, **stock44** and **stock48**](../FormalProof4FHE/TFHE/PBSScreenProgram.lean)
require it only after caching, for the remaining graphs with
$2539<G<2^{40}$. For linked graphs the lower cutoff is 5,327.
For graphs linked after an opening of at most 2,048 gates it is
5,319. The [first 2,505 or 5,297 terms](../FormalProof4FHE/TFHE/PBSScreenPrefix.lean)
are always covered for general or linked graphs respectively.
The same file of stock results gives
an exact criterion via the full signed sum and $B_G$. Proving the
inequality on every remaining graph is open. The counting obstruction
at 8,020 concerns a stronger whole-record test.

##### How rounding suppresses exact linear dependencies

Let $Q=65536$, $Z=\mathbb Z/Q\mathbb Z$ and
$\chi(a)=\exp(2\pi i a/Q)$. For a candidate record with $G$ requests
set $Lw=(q_{c_j}(w))_j$. The nonzero relations are
$$
 \mathcal R(L)=\{k\in Z^G\setminus\{0\}\mid
       \forall w,\ \textstyle\sum_j k_j (Lw)_j=0\}.
$$
All equalities are in $Z$. In particular, coefficients need not be
invertible. [Finite Fourier inversion](../FormalProof4FHE/TFHE/PBSHarmonicInvert.lean)
and [character cancellation](../FormalProof4FHE/TFHE/PBSHarmonicAffine.lean)
give an [exact formula](../FormalProof4FHE/TFHE/PBSHarmonicSwitch.lean)
for the signed difference at column $i$,
$$
 D_i(y)=\sum_{k\in\mathcal R(L)}
       \prod_{j=1}^G \frac{1}{Q}\sum_{a\in I_j}
              \chi\big(k_j(a_i(c_j)-a)\big).
$$
The interval $I_j$ specifies the starting cell as well as the cyclic
mask bin. Its [variation in cyclic order](../FormalProof4FHE/TFHE/PBSHarmonicBoundary.lean)
is at most two. Multiplying the inner sum by $\chi(k_j)-1$ and
shifting by one word therefore bounds its magnitude by
$2/|\chi(k_j)-1|$ for $k_j\ne0$. Counting words also bounds it by
$|I_j|\le32$.

There are two useful bounds. In the formulas below the value of a
factor at zero is one.

* If all selected records have relations drawn from a **common**
  set $A$, [**Harmonic.compare**](../FormalProof4FHE/TFHE/PBSHarmonicPool.lean)
  bounds the absolute difference of the two event probabilities by
  $630\sum_{k\in A}\prod_j\min(1,1/(8|\chi(k_j)-1|))$.
  This uses the at most 4,096 observations per word and
  [sums recursively](../FormalProof4FHE/TFHE/PBSHarmonicTree.lean) over
  adaptive records. It can be used on a first-failure event alone.
* For a **record-specific** test, put
  $H(L)=\sum_{k\in\mathcal R(L)}\prod_j\min(1,1/(16|\chi(k_j)-1|))$.
  The [single-record bound](../FormalProof4FHE/TFHE/PBSChordPrice.lean)
  is $|D_i(y)|\le2048^{-G}H(L)$, uniformly in the other mask columns.
  Test $H(L)\le G/2^{G+52}$. One sufficient condition for $G>0$
  is [at most $2^b$ relations](../FormalProof4FHE/TFHE/PBSChordDense.lean)
  with each having at least $h$ entries satisfying $|\chi(k_j)-1|\ge1$,
  where $4h\ge G+52+b$.

For the second test take $G$ after caching. Let $r$ be the probability
of failing the test under the **comparison** law, including the
original secret, primary, ring and error draws. This probability uses
only the signed requests, without an accuracy or activity filter.
[**Chord.certified**](../FormalProof4FHE/TFHE/PBSChordStock.lean)
shows that $r\le G2^{-41}$ suffices for joint failure at most
$G2^{-40}$ at all $42\le d\le48$. This follows from a comparison
loss of at most $G2^{-41}$, including the primitive error costs.
The condition on $r$ remains open in general. For
$8020\le G<2^{40}$ the same file proves it **cannot** hold, by the
whole-record obstruction. The exact signed formula has no such
restriction.

**A singular example using the actual switch digits.** Take thirteen
[requests with 32-bit ciphertext words](../FormalProof4FHE/TFHE/PBSHalfWaveRows.lean)
as follows. In request zero set suffix words 0 through 11 to $2^{18}$.
For requests $j=1,\ldots,12$ set suffix word $j-1$ to $2^{18}$.
In requests 1 and 2 also set suffix word 12 to $2^{18}$. All other
words are zero. Each selected word supplies digit $+1$ in row zero.
[The signed system](../FormalProof4FHE/TFHE/PBSHalfWaveSystem.lean)
has $k_0+k_j=0$ for all $j>0$, and $k_1+k_2=0$.
[Its unique nonzero relation](../FormalProof4FHE/TFHE/PBSHalfWaveOnly.lean)
is the constant $32768$. Arbitrary raw responses are impossible.
Nevertheless $H(L)=32^{-13}$ passes the second test, and the
[absolute difference on every rounded event](../FormalProof4FHE/TFHE/PBSHalfWaveTest.lean)
is at most $630/16^{13}\le2^{-42}$ at **every** fixed setup and
error table. This example is about response distributions. Reachability
of these requests in a NAND circuit is not asserted.

##### Removing short relations from the comparison

For a **linked** list use its literal length $G$. Each request
after the first reads the latest output at least once. The other
socket may read it again or use an older wire. The same test can be
applied to a reduced list if that list itself is linked.
In the comparison experiment let $S_b$ be the event that some
$k\in\mathcal R(L)$ has at most $b$ nonzero coefficients.
This includes all orders of coefficients over the 16-bit ring.

| Maximum $G$ | $b$ | Proved upper bound on $\Pr[S_b]$ |
|---:|---:|---:|
| 5,517 | 550 | $G(2^{-190}+2^{-55})$ |
| 8,019 | 470 | $G(2^{-190}+2^{-55})$ |
| $2^{40}$ | 72 | $G(2^{-190}+2^{-88})$ |

The [general bound](../FormalProof4FHE/TFHE/PBSSparseLaw.lean)
uses the true shared ring masks, row errors and primary draws with
the comparison switch responses. It makes no independence claim
about the resulting requests.

* [Double the coefficients](../FormalProof4FHE/TFHE/PBSSparseReduce.lean)
  until the last nonzero multiple. Its support is a nonempty subset
  of the original support and every remaining coefficient is 32768.
  Hence the parity row of the [last participating request](../FormalProof4FHE/TFHE/PBSSparseSupport.lean)
  is a sum of fewer than $b$ earlier parity rows.
* For that request at index $j>0$, [vary only the comparison vector
  at $j-1$](../FormalProof4FHE/TFHE/PBSSparseLinked.lean). All earlier
  requests stay fixed. A menu of at most $2^m$ possible parity sums
  lifts to at most $2^{m+2758}$ signed records. The
  [window calculation](../FormalProof4FHE/TFHE/PBSSparseWindow.lean)
  includes the actual starting cell as a function of that vector.
  Squaring the chance at a fixed ring tape, taking the sum over
  65,536 phase words and two operand choices, and then averaging
  the tape costs [at most $2^{m-2690}$](../FormalProof4FHE/TFHE/PBSSparseRate.lean).
  For $m+2h\le2690$ this gives a charge of $2^{-h}$.
  Index zero requires an inactive first request, already covered
  by the comparison loss at $1/42$.
* For $0<x\le1$ the [count of earlier sets](../FormalProof4FHE/TFHE/PBSSparseCount.lean)
  is at most $(1+x)^G/x^{b-1}$. The [first two rows](../FormalProof4FHE/TFHE/PBSSparseTable.lean)
  take $x=1/9,1/15$ and $m=2580$. The
  [last row](../FormalProof4FHE/TFHE/PBSSparseHorizon.lean) takes
  $x=2^{-34}$ and $m=2514$ by grouping $2^{40}$ terms in 512 blocks.

Let $H_{>b}(L)$ use the same factors as $H(L)$ above but sum only
over supports larger than $b$. Let $r_{>b}$ be the comparison
probability that $H_{>b}(L)>G/2^{G+52}$.
[**Sparse.bound**](../FormalProof4FHE/TFHE/PBSSparseRange.lean)
bounds actual shared-key failure at $1/72$ by
$r_{>b}+G2^{-41}$, using the first applicable row.
This [includes](../FormalProof4FHE/TFHE/PBSSparseCharge.lean)
the primitive comparison loss $G2^{-42}$, the column tolerance
$630G/2^{52}$ and the short-relation charge.
Thus $r_{>b}\le G2^{-41}$ [suffices](../FormalProof4FHE/TFHE/PBSSparseStock.lean)
for $G2^{-40}$ at all $42\le d\le72$. The larger-support
probability remains unbounded in general. For $8020\le G<2^{40}$
[**Sparse.incompatible**](../FormalProof4FHE/TFHE/PBSSparseLimit.lean)
proves that even this reduced test cannot pass. The obstruction
concerns matching whole records. It leaves the signed first-failure
identity and the actual NAND guarantee open.

##### Counting equal parity pairs

The [signed collision estimate](../FormalProof4FHE/TFHE/PBSPairSigns.lean)
improves the short-relation calculation. Fix the full secret, error
table, phase word and choice of whether the latest ciphertext is
reused. The other operand may depend on the ring tape $R$. At fixed
$R$, let $p_R(z)$ be the chance of the signed digit record $z$ from
one comparison vector. Then
$$
 \mathbb E_R\sum_z p_R(z)^2 \ \le\ (867/1000)\,2^{-5465}.
$$
Both probes in this collision count use exactly the same ring tape.
To prove it, for a point $w$ in the smoothed count use the score
$\sum_z p_R(z)^2\mathbf1\{w\in I_z\}$, where $I_z$ is the
window for $z$. Its square root dominates the mass of any producing
record. [Cauchy–Schwarz](../FormalProof4FHE/TFHE/PBSPairEnergy.lean)
uses the volume of just one window, even if windows overlap.

Let $A$ be the menu of allowed parity rows, and $M$ the signed
records lifting some row of $A$. A digit belongs to one of three
classes, $\{-2\},\{0\},\{-1,1\}$. Thus two signed digits with
the same parity response have only
[$1+1+4=6$ ordered possibilities](../FormalProof4FHE/TFHE/PBSPairSix.lean).
Encoding a pair at each of the 2,758 positions and summing over
the classes gives the [second count](../FormalProof4FHE/TFHE/PBSPairSize.lean)
$$
 |M|^2 \le |A|\,6^{2758}\le |A|\,2^{7130}.
$$
In particular $|M|\le2^{l+2758}$ when
$|A|\le 2^{\max(l,2l-1614)}$, combining the two counts. This bound
keeps the same $l+2h\le2690$ test as before.

For the first request [counting inactive masks directly](../FormalProof4FHE/TFHE/PBSDistanceFirst.lean)
costs $2^{-5516}$, including a repeated primary operand.
For later requests the [comparison-law probability](../FormalProof4FHE/TFHE/PBSDistanceRates.lean)
of $S_b$, including that first term, is at most
$2^{-5516}+G2^{-h}$ with the following choices.

| Maximum $G$ | $b$ | $h$ | Larger $b$ at $h=44$ |
|---:|---:|---:|---:|
| 5,517 | 550 | 296 | 922 |
| 8,019 | 470 | 296 | 749 |
| $2^{40}$ | 72 | 313 | 104 |

For the last column the [three counts](../FormalProof4FHE/TFHE/PBSDistanceTable.lean)
use $x=1/5,1/10,2^{-33}$ and $l=2602$. Taking the first applicable
row, [**Distance.transfer**](../FormalProof4FHE/TFHE/PBSDistanceCharge.lean)
gives the same actual failure bound $r_{>b}+G2^{-41}$ at $1/72$
with these **larger** cutoffs. It uses the comparison loss at
$1/42$ to avoid a constant term when $G=0$.
The [sufficiency and obstruction](../FormalProof4FHE/TFHE/PBSDistanceStock.lean)
are unchanged. The comparison probabilities of short relations
alone give no upper bound on the remaining large-support sum.

##### Removing all quarter-turn relations

For a linked NAND list of length $G\le5517$, including a chain
that reads each output twice, the
[shared-key bound](../FormalProof4FHE/TFHE/PBSQuarterProbability.lean)
at $1/72$ is now
$$
 P_G\ \le\ G2^{-41}+r.
$$
Here $r$ is a comparison probability using only the signed switch
requests. In particular there is **no contribution to $r$** from
any relation all of whose coefficients lie in
$\{0,16384,32768,49152\}$. Relations involving many requests and
other coefficients can still contribute.

**Prefix and distance.** Call a record good if the first
$\min(G,5145)$ requests admit successive unit shifts and no relation
has support at most 922. In the comparison sum, failure of a shift in
this prefix after the first request costs
[at most $G2^{-43}$](../FormalProof4FHE/TFHE/PBSPrefixStock.lean).
This uses the parity list of size at most
$2^{5516}(3/4)^{372}\le2^{5362}$ and the signed energy calculation.
At the first request inactivity is already a comparison loss.
The short-relation charge is at most $G(2^{-190}+2^{-44})$.
Neither requirement is imposed on the actual shared-key draws.

On a good record, two relations agreeing on positions after 5,145
[are identical](../FormalProof4FHE/TFHE/PBSPrefixLast.lean).
Otherwise a unit shift at their last difference contradicts their
equations. Put $m=\max(0,G-5145)$. On the grid of multiples of
$2^{16-d}$ there are [at most $2^{dm}$ relations](../FormalProof4FHE/TFHE/PBSQuarterGrid.lean)
for $0\le d\le16$. The quarter-turn grid has at most $2^{744}$
relations. This argument allows every remaining request to be
linearly dependent.

**Rounding.** For one interval $I$ of words put
$$
 C(I)=\tfrac78 |I|/65536+
      \tfrac18\mathbf1_{I\ne\varnothing}/2048,\qquad
 g(a)=\max(1,\tfrac78+2|\chi(a)-1|).
$$
The two interval estimates give a
[bound of $C(I)/g(a)$](../FormalProof4FHE/TFHE/PBSQuarterGain.lean)
on the normalized character sum. The sum of $C(I)$ across the
possible observations is at most $9/8$ per request, including the
starting-cell correction. Set $D(k)=\prod_j g(k_j)$. For any
selected records, let $A(y)$ be a subset of their relations. If
$\sum_{k\in A(y)} D(k)^{-1}\le a$ for each such record, the
[absolute contribution](../FormalProof4FHE/TFHE/PBSQuarterSigned.lean)
of these relations after all column changes is at most
$630a(9/8)^G$. The [sum over records](../FormalProof4FHE/TFHE/PBSQuarterTree.lean)
uses only that each request is determined by earlier observations.

For a nonzero quarter-turn multiple $g(a)\ge37/10$.
The [quarter-turn charge before column changes](../FormalProof4FHE/TFHE/PBSQuarterNumbers.lean)
is therefore
$2^{744}(10/37)^{923}(9/8)^{5517}\le2^{-60}$.
Also remove any relation on grid $d$ with $D(k)\ge2^{dm+1000}$.
All removed relations [together](../FormalProof4FHE/TFHE/PBSQuarterUnion.lean)
cost at most $2^{-47}$ after the 630 column changes.

**Remaining test.** At a good record let $U$ be the
[relations left after these removals](../FormalProof4FHE/TFHE/PBSQuarterRemaining.lean).
Then $r$ is the comparison probability of a good record with
$\sum_{k\in U}D(k)^{-1}>2^{-1000}$. Including the local comparison
cost $G2^{-42}$ and the above charges proves the displayed bound.
There is also a [signed version](../FormalProof4FHE/TFHE/PBSQuarterTotal.lean)
for nonempty lists. Replace $r$ by the negative of the summed
real parts of the remaining Fourier terms on good, active,
accurate records, averaged over the primitive draws. Cancellation
is retained in this version.

Either [the probability test](../FormalProof4FHE/TFHE/PBSQuarterCheck.lean)
or [the signed test](../FormalProof4FHE/TFHE/PBSQuarterStock.lean)
with remaining term at most $G2^{-41}$ suffices at
$42\le d_{\rm radius}\le72$. The tests are unproved in general.
They do not increase the unconditional 5,327-gate linked limit.

##### Self-NAND chains and eighth-turn relations

For $G\le5517$ self-NANDs in sequence, each reading the most recent
ciphertext twice, [the bound](../FormalProof4FHE/TFHE/PBSEighthRisk.lean)
at radius $1/72$ is
$$
 P_G\le G2^{-41}+r_8 .
$$
Compute $r_8$ as for $r$ above, deleting **all** relations with
coordinates divisible by 8192 before testing the sum against
$2^{-1000}$. Thus $r_8\le r$ pointwise at the event level. Proving
$r_8\le G2^{-41}$ would [certify the target](../FormalProof4FHE/TFHE/PBSEighthStock.lean)
for every radius from $1/72$ through $1/42$. Finer grids still
contribute to this test. The unconditional gate limit is unchanged.

**A sum with phase feedback.** The comparison experiment on a
self-NAND chain [is a walk](../FormalProof4FHE/TFHE/PBSLettersTrack.lean)
after fixing the primitive data outside the comparison vectors.
The first request is fixed. At each later request a vector is drawn,
the ciphertext determines the signed digits and the next state is its
16-bit low phase. A state can depend on the same vector as the digits.
A single ring tape is used everywhere.

Suppose the sum of squared probabilities of the **entire** digit
array conditional on any starting state is at most $e$. In a walk
with $q$ states, select $2r$ steps having the same additive increment
function $v$ of the digit array. Write $D$ for the largest number
of ordered $r$-tuples of arrays with one given sum of $v$-values.
Then every point probability of the sum of increments is at most
[$(eq)^rD$](../FormalProof4FHE/TFHE/PBSPhaseSumBlocks.lean).
The proof bounds a squared expectation by Cauchy–Schwarz on the
joint digit and outgoing state at selected steps. Intervening steps
retain their increments and transitions. Splitting after $r$
selected steps and applying the [dual estimate](../FormalProof4FHE/TFHE/PBSPhaseSumDual.lean)
uses the bound on both blocks.

**Counting sums.** At one digit site the four signed contributions
before multiplication by a coefficient are $(0,1),(1,0),(0,0),(-1,0)$.
For a coefficient outside the quarter-turn grid, equality of weighted
sums implies equality of the unweighted sums modulo eight. Among four
ordered digits per site there are
[at most 28 ways](../FormalProof4FHE/TFHE/PBSLettersOct.lean) to attain
any pair modulo eight. Thus $D\le 28^{2758}$ by [counting arrays](../FormalProof4FHE/TFHE/PBSPhaseSumProduct.lean).
No product law for the sites is used.

Outside an event of probability at most $2^{-69}$, the common
tape gives $e\le2^{-5380}$ for every phase. This follows from summing
the signed energy majorant over the 65,536 phases and applying
Markov's inequality once. Consequently for a fixed coefficient tuple
of **any length** having nine copies of one coefficient outside
the quarter-turn grid, [the relation probability on such a tape](../FormalProof4FHE/TFHE/PBSLettersFixed.lean)
is at most $(2^{-5380}2^{16})^4\,28^{2758}\le2^{-8192}$.
One occurrence is reserved for the initial request.

**Using the estimate.** On a good record, multiplying a remaining
relation by four gives a nonzero relation. Hence at least 923
coordinates lie outside the quarter-turn grid. On the eighth-turn
grid one of these coefficients occurs at least nine times.
Also $D(k)<2^{2116}$ by the previous removal rule, where $D(k)$
is the product of gains defined above. The sum of $g(a)^{-3}$
over the eight choices is at most $31/25$. The fixed set of
candidates therefore has
[cardinality at most](../FormalProof4FHE/TFHE/PBSEighthSize.lean)
$2^{6348}(31/25)^{5517}\le2^{8061}$.
[Their total charge](../FormalProof4FHE/TFHE/PBSEighthTotal.lean)
is at most $2^{-69}+2^{-131}$, within the displayed budget.
The comparison vectors occur only in the proof. The actual circuit
still uses one evaluation key and no refresh masks.

##### Continuing after a dependent request

A [greedy list](../FormalProof4FHE/TFHE/PBSGreedyPick.lean) scans all
switch requests on the comparison record. It keeps request $j$ if
some direction is zero on the preceding **kept** requests and one
on $j$. The full circuit still uses every request. Write $b$ for the
number kept and $m=G-b$. These are counts on a record, with no
assumption that the program admits unit shifts at every step.
[Two relations agreeing on the omitted positions agree everywhere](../FormalProof4FHE/TFHE/PBSGreedyPivots.lean).
In particular, for each grid $d$ the [number of relations](../FormalProof4FHE/TFHE/PBSGreedyCount.lean)
is at most $2^{dm}$. This is a bound using a particular list of
directions. The list need not have maximal possible length.

**Probability of a short list.** For *each* linked program with
$G\ge5325$, with no upper limit on $G$, the comparison probability of
$b<5268$ is [at most $230/2^{40}$](../FormalProof4FHE/TFHE/PBSGreedyStock.lean).
This is a single charge for the whole list. The same bound controls
failure of any of the grid counts with $m$ replaced by $G-5268$,
simultaneously over all grids. For example at $G=5517$ the exponent
for 16-bit words drops from $16\cdot372$ to $16\cdot249$.

The proof fixes the ring tape, secret and evaluation errors.
Sum the signed energy bounds over both choices of operand reuse
and all low phases, multiplying by $2^{5413}$. The common ring tape
makes this sum greater than $(3/8)^2$ with probability at most
[$228/2^{40}$](../FormalProof4FHE/TFHE/PBSGreedyTape.lean). On the
other tapes, at zero-based index $j>0$, the chance of missing a
shift while below 5,268 kept requests is at most
$$
  \tfrac38(7/8)^{\max(0,5267-j)} .
$$
Indeed, the signed menu with $h<5268$ kept requests has size at
most $2^{5516}(3/4)^{5516-h}$. Apply Cauchy–Schwarz and use $h\le j$.
[Only the previous comparison vector varies](../FormalProof4FHE/TFHE/PBSGreedyFed.lean)
at this step. The proof keeps the dependence of the list and the
other operand on the entire earlier history.

Multiply a running product by five on each such miss. Its expectation
is bounded by
[$\exp(12)(5/2)^{G-5268}$](../FormalProof4FHE/TFHE/PBSGreedyMoment.lean).
If $b<5268$ the product is at least $5^{G-5268}$, allowing even the
first request to be missed. Hence the remaining cost is at most
$2^{18-(G-5268)}\le2^{-39}$. This argument uses no independence
between misses.

**A test for arbitrary programs.** Let
$L=\lceil17G/100\rceil+61$. Use the gain product $D(k)$ of the
quarter-turn calculation. Remove a nonzero relation if on some grid
$d\in\{0,\ldots,16\}$ it has $D(k)\ge2^{dm+L}$.
Let $r_{\rm all}$ be the probability on comparison records that the
sum of $D(k)^{-1}$ over the remaining relations exceeds $2^{-L}$.
Each of the 17 grids contributes at most $2^{-L}$ before the column
changes. For the records passing the test, the
[total cost](../FormalProof4FHE/TFHE/PBSRelationBandsCompare.lean)
is at most $630\cdot18\cdot2^{-L}(9/8)^G\le2^{-47}$.
For any fixed NAND wiring and any length the
[shared-key estimate](../FormalProof4FHE/TFHE/PBSRelationBandsArbitrary.lean)
is
$$
 P_G \le G 2^{-p}+r_{\rm all}+2^{-47}.
$$
For denominators $42,44,48,69,72$ the respective values of $p$ are
$190,184,148,49,42$. The test concerns the same requests at all these
radii. It also applies after caching equal operand pairs, with $G$
the number of distinct requests.

**Linked programs.** For $5325\le G\le5517$ define $r_{\rm link}$
by including only records with $b\ge5268$ and no relation on at most
922 coordinates. Then
[the estimate becomes](../FormalProof4FHE/TFHE/PBSRelationBandsLinked.lean)
$$
 P_G \le r_{\rm link}+G(2^{-p}+2^{-44})+231/2^{40}.
$$
On those records, $L\le999$, and a remaining relation on grid $d$
must have $D(k)<2^{249d+999}$. No quarter-turn relation survives.
In particular [it suffices](../FormalProof4FHE/TFHE/PBSRelationBandsStock.lean)
that $r_{\rm link}\le7G/2^{43}$ for denominators 42 through 69,
or $5G/2^{43}$ for denominators 70 through 72.
At shorter lengths the unconditional linked certificate applies.
Neither probability test is proved for all programs. A large absolute
sum in such a test need not imply any actual decryption failure.

##### Self-NAND chains and sixteenth-turn relations

For a self-NAND chain with $5325\le G\le5517$ the
[shared-key estimate](../FormalProof4FHE/TFHE/PBSSixteenthProgram.lean) is
$$
 P_G\le r_{16}+G(2^{-p}+2^{-44})+232/2^{40}.
$$
Compute $r_{16}$ exactly as for $r_{\rm link}$, first deleting every
remaining relation whose coefficients are all divisible by 4096.
The subscript 16 refers to fractions of a turn. The
[remaining relations](../FormalProof4FHE/TFHE/PBSSixteenthRemove.lean)
each have at least one coefficient of additive order at least 32.
The same [sufficient allowances](../FormalProof4FHE/TFHE/PBSSixteenthStock.lean)
as for $r_{\rm link}$ apply. The term $r_{16}$ remains open.

For this step, [15 layers of counts](../FormalProof4FHE/TFHE/PBSOctSumTable.lean)
replace the four-layer count for eighths. The table stores the counts
in base $2^{32}$, one entry per pair modulo eight. Lean's kernel
[checks the initial values, every recurrence and the final maximum](../FormalProof4FHE/TFHE/PBSOctSumProof.lean).
Thus there are at most 35,770,280 ways to realize any one-site sum
of 15 letters modulo eight. At a fixed tape passing the earlier energy
test the probability of a particular relation with 31 copies of a
coefficient outside the quarter-turn grid is at most
[$2^{-11250}$](../FormalProof4FHE/TFHE/PBSOctSumFixed.lean),
using $(2^{-5380}2^{16})^{15}35770280^{2758}$. This last estimate
has no length cutoff.

In the range above, a remaining relation has at least 923 coordinates
outside the quarter-turn grid. With 16 choices there are at least 31
copies of one such coefficient. The product of gains is below
$2^{4\cdot249+999}=2^{1995}$. Group the odd sixteenths in fours by
successive quarter turns. The [chord identities](../FormalProof4FHE/TFHE/PBSSixteenthFour.lean)
and the earlier eighth-turn sum give
$\sum_{a}g(a)^{-3}\le15/8$ over all 16 letters. This leaves
[at most $2^{5985}(15/8)^{5517}\le2^{10990}$ candidates](../FormalProof4FHE/TFHE/PBSSixteenthSize.lean).
Their total probability is [at most $2^{-69}+2^{-260}$](../FormalProof4FHE/TFHE/PBSSixteenthRisk.lean)
including the common tape charge.

##### Balanced parity relations for self-NANDs

The [comparison estimate](../FormalProof4FHE/TFHE/PBSParityWalkStock.lean)
for a chain with $5325\le G\le 2^{40}$ charges at most $231/2^{40}$
**once for the chain** for either fewer than 5,268 usable requests
or any nonempty parity relation supported on at most $b$ or at
least $G-b$ positions. The [cutoffs](../FormalProof4FHE/TFHE/PBSParityWalkNumbers.lean)
are $b=1490$ through 5,517 gates, 1,105 through 8,019 and 135
thereafter. Outside that event every nonzero scalar multiple
of every relation has more than $b$ nonzero coefficients.
[Repeated doubling](../FormalProof4FHE/TFHE/PBSParityWalkEdges.lean)
gives a nonempty parity support contained in its support. When the
multiple itself has order two its complement also has more than $b$
positions.

For $5325\le G\le5517$ let $r_{\rm bal}$ be the part of $r_{16}$
outside the charged event. The [result](../FormalProof4FHE/TFHE/PBSParityWalkRemove.lean)
for the original shared key is
$$
 P_G\le r_{\rm bal}+G2^{-p}+232/2^{40}.
$$
At $1/42$ turn $p=190$. The earlier $G2^{-44}$ cost is gone.
Every relation still considered has at least 1,491 coordinates
outside the quarter-turn grid. It
[suffices](../FormalProof4FHE/TFHE/PBSParityWalkCertificate.lean)
to show $r_{\rm bal}\le61G/2^{46}$ for radii from $1/42$ through
$1/69$ or $45G/2^{46}$ through $1/72$. This remains open.
For longer chains the [general estimate](../FormalProof4FHE/TFHE/PBSParityWalkHeavy.lean)
keeps the same balance and pivot conditions but includes the coarser
grids in the residual test.

The tape test used to count successful pivots already implies
[label energy at most $2^{-5415}$](../FormalProof4FHE/TFHE/PBSParityWalkEnergy.lean)
at every incoming phase. For a fixed parity pattern with at least
11 positions, at least ten follow the first request. The five-letter
count modulo two is at most 272 per site. This gives a
[point probability](../FormalProof4FHE/TFHE/PBSParityWalkFixed.lean)
at most $(2^{-5415}2^{16})^5 272^{2758}\le 2^{-4689}$.
There are at most $2^{4644}$ extreme patterns including complements.
Shorter patterns use the short-relation estimate at support 72.
[Charging the tape jointly](../FormalProof4FHE/TFHE/PBSParityWalkTape.lean)
with the pivot count avoids paying twice for exceptional tapes.

##### Counting mixed coefficients in the actual order

The [mixed-coefficient bound](../FormalProof4FHE/TFHE/PBSShuffleSumBound.lean)
applies to additive walks with a finite state. It permits two copies
of a selected list of coefficients **in any order**. Write $r$ for
the list length, $M$ for the largest number of label tuples giving
one selected sum, $s$ for the number of states and $e$ for the
upper bound on the sum of squared label probabilities at each state.
The probability of a particular final sum is at most $(es)^r M$.
All intervening steps still contribute their actual increments.

For the proof, translate the terminal test by the possible increments
at one selected step and sum against a signed vector of squared
norm at most one. These [translations commute](../FormalProof4FHE/TFHE/PBSShuffleSumMix.lean)
and [move through a suffix](../FormalProof4FHE/TFHE/PBSShuffleSumMove.lean)
because the additive total never controls a state transition.
[Cauchy–Schwarz at the incoming state](../FormalProof4FHE/TFHE/PBSShuffleSumState.lean)
costs at most $\sqrt{es}$ per selection. For a point test, fixing
either of two label tuples leaves at most $M$ possibilities for the
other. Thus $2xy\le x^2+y^2$ [bounds the double sum](../FormalProof4FHE/TFHE/PBSShuffleSumDouble.lean)
by $M$. Only the translations of the test are reordered. The
underlying state transitions run chronologically.

For self-NANDs the [specialization](../FormalProof4FHE/TFHE/PBSShuffleSumFixed.lean)
uses $s=65536$ and $e=2^{-5415}$ on the same tape event as the
balanced parity test. Bounding the number of tuples by a product
over 2,758 sites is a [counting inequality](../FormalProof4FHE/TFHE/PBSShuffleSumProduct.lean).
It requires no probabilistic independence between coefficients.

Use units of $1/32$ turn and let $a$ be odd. The
[following conditions](../FormalProof4FHE/TFHE/PBSRotorFixed.lean)
give probability at most $2^{-16291}$ for a specified relation
at any length on that tape event. Require 31 occurrences of $a$,
and one of the two rows below. The count includes one spare
occurrence because the initial request is fixed.

| Ratio $b$ modulo 32 | Required occurrences of $ab$ | Copies of $a,ab$ per list | One-site maximum at most |
|---|---:|---:|---:|
| 3 through 29 | 9 | 15, 4 | 2,620,000,000 |
| 2 or 30 | 25 | 6, 12 | 645,833,859 |

The [packed count](../FormalProof4FHE/TFHE/PBSRotorStep.lean)
stores a square array with 40-bit entries. For a coefficient $b$,
each new entry sums the old ones at $(x,y-b),(x-b,y),(x,y),(x+b,y)$
modulo 32. The [kernel checks](../FormalProof4FHE/TFHE/PBSRotorChecks.lean)
verify every proposed entry by the natural-number recurrence,
including all boundary cases. An odd multiplicative factor
[preserves equality of the sums](../FormalProof4FHE/TFHE/PBSRotorRotate.lean).
For a single non-quarter-turn coefficient occurring at least 31
times, the [same tape bound](../FormalProof4FHE/TFHE/PBSRotorSingle.lean)
strengthens $2^{-11250}$ to $2^{-11780}$.

##### Removing all thirty-second-turn relations

For $5325\le G\le5517$ self-NANDs, the
[shared-key bound](../FormalProof4FHE/TFHE/PBSArcStock.lean) is
$$
 P_G\le r_{32}+G2^{-p}+231/2^{40}.
$$
Here $r_{32}$ is the [comparison probability](../FormalProof4FHE/TFHE/PBSArcRisk.lean)
from the balanced parity test after deleting all residual relations
whose coefficients are all divisible by 2,048. Every remaining
relation has a coefficient of additive order at least 64.
Lean [proves monotonicity](../FormalProof4FHE/TFHE/PBSArcRefine.lean)
against $r_{\rm bal}$. The [sufficient allowances](../FormalProof4FHE/TFHE/PBSArcCertificate.lean)
for radii $1/42$ through $1/72$ still apply. In particular,
$p=190$ and $61G/2^{46}$ suffices at $1/42$. This last inequality
for $r_{32}$ is needed only from 5,328 through 5,517 gates
and remains open there. Shorter lengths use the
[weighted stall estimate](#a-single-weighted-count-of-stalls) directly.

Outside the parity and pivot exceptions, multiply a relation on the
32-point grid by 16. If it vanishes, the sixteenth-turn argument
already applies. Otherwise its support has at least 1,491 positions.
Thus [some odd letter $a$ occurs at least 31 times](../FormalProof4FHE/TFHE/PBSArcFrequent.lean).
Use the [two-coefficient estimate](#counting-mixed-coefficients-in-the-actual-order)
whenever one of its ratios is available. The product of gains is
below $2^{5\cdot249+999}=2^{2244}$. For each letter $u/32$ set
$x=3.14\min(u,32-u)/32$. The
[chord bound](../FormalProof4FHE/TFHE/PBSArcAngle.lean)
gives $g(u/32)\ge\max(1,7/8+4(x-x^3/6))$. The
[sum of inverse fourth powers](../FormalProof4FHE/TFHE/PBSArcFee.lean)
is at most $75/32$. This leaves
[at most $2^{8976}(75/32)^{5517}\le 2^{15756}$ candidates](../FormalProof4FHE/TFHE/PBSArcSize.lean).

If no ratio qualifies, divide all letters by $a$ modulo 32. Outside
$0,1,-1$ there are at most $27\cdot8+2\cdot24=264$ positions.
Give each other letter weight $1/160$. Counting the possible choices
of $a$ as well, this gives
[at most $32\cdot160^{264}(509/160)^{5517}\le2^{11150}$ candidates](../FormalProof4FHE/TFHE/PBSArcFewer.lean).
The [union bound on a good tape](../FormalProof4FHE/TFHE/PBSArcBatch.lean)
is $2^{10990-11780}+2^{15756-16291}+2^{11150-11780}\le2^{-534}$.
This includes the old sixteenth-turn candidates. The
[joint estimate](../FormalProof4FHE/TFHE/PBSArcBoth.lean)
charges the common tape exclusion once for all three classes and
the parity and pivot exceptions.

##### Removing all sixty-fourth-turn relations

For $5325\le G\le5517$ self-NANDs the
[stock theorem](../FormalProof4FHE/TFHE/PBSLevelSixStock.lean) gives
$$
 P_G\le r_{64}+G2^{-p}+231/2^{40},
 \qquad r_{64}\le r_{32}.
$$
The [remaining event](../FormalProof4FHE/TFHE/PBSLevelSixRisk.lean)
uses the same comparison, pivot count and parity conditions as before.
It drops every relation whose entries are all multiples of 1,024.
Each [surviving relation](../FormalProof4FHE/TFHE/PBSLevelSixCover.lean)
has a coefficient of order at least 128. The inequality
[between the two risks](../FormalProof4FHE/TFHE/PBSLevelSixRefine.lean)
holds for every list. At $1/42,1/44,1/48$ the respective values of $p$
are $190,184,148$. At all three radii the
[sufficient open test](../FormalProof4FHE/TFHE/PBSLevelSixCertificate.lean)
is $r_{64}\le61G/2^{46}$ from 5,328 through 5,517. This improves the
reduction and leaves the unconditional linked limit at 5,327.

**Two weights for any fixed wiring.** Replace $1/8$ in the
[original interpolation](#removing-all-quarter-turn-relations) by
$0\le w\le1$. For a word $a$ and a relation $q$ put
$$
 g_w(a)=\max(1,1-w+16w|\chi(a)-1|),\qquad D_w(q)=\prod_j g_w(q_j).
$$
The [charge on a cell](../FormalProof4FHE/TFHE/PBSTwoWeightsCharge.lean)
is $1-w$ times its mass plus $w/2048$ if nonempty. The total over
[adaptive records](../FormalProof4FHE/TFHE/PBSTwoWeightsTree.lean)
is at most $(1+w)^G$. For $m$ omitted pivots, also remove a relation
when $D_w(q)\ge 2^{dm+63}(1+w)^G$ on any containing grid $d$.
First pay for these relations with $w$. On what remains, apply the
previous $1/8$ estimate, including its threshold for the remaining sum.
The two charges together cost at most
[$630(17/2^{63}+18/2^{61})\le 2^{-47}$](../FormalProof4FHE/TFHE/PBSTwoWeightsCompare.lean).
The [general circuit bound](../FormalProof4FHE/TFHE/PBSTwoWeightsArbitrary.lean)
therefore has the same constants and a
[smaller or equal remainder](../FormalProof4FHE/TFHE/PBSTwoWeightsMono.lean).
This calculation does not require linked gates.

**Counting self-NANDs.** Choose $w=17/32$. Outside the pivot
exception, on grid six we need only $D_w(q)<2^{4950}$.
The [sum of inverse squares](../FormalProof4FHE/TFHE/PBSLevelSixFee.lean)
over this alphabet is at most $3541/1000$. Hence at most
[$2^{9900}(3541/1000)^{5517}\le 2^{19964}$ lists](../FormalProof4FHE/TFHE/PBSLevelSixSize.lean)
need checking. Outside grid five, the parity test gives an odd
residue $a$ occurring [at least 45 times](../FormalProof4FHE/TFHE/PBSLevelSixFrequent.lean).

Divide by $a$ in the 64-element ring. In each of two disjoint
groups select 16 copies of 1 and 16 ratios from 4 through 60,
excluding 21, 31, 32, 33 and 43. Each ratio needs twice its chosen
multiplicity plus one available position, allowing for the first
request. The 16 ratios can differ. [Successive Cauchy–Schwarz
inequalities](../FormalProof4FHE/TFHE/PBSMixedCountRoot.lean)
bound the largest one-site count by the worst count at zero for
eight each of $1,-1,b,-b$ over those ratios $b$. The
[checked recurrence](../FormalProof4FHE/TFHE/PBSMixedCountExact.lean)
and [integer bounds](../FormalProof4FHE/TFHE/PBSMixedCountApply.lean)
give at most 46,356,162,580,665,324. Two other choices use
8 copies of 1 with 22 copies of one of $\pm3$, or 22 copies of 1
with 8 copies of one of $\pm21$. Their bound is 3,101,131,736,356,392.
The resulting [fixed-relation bound](../FormalProof4FHE/TFHE/PBSMixedCountPoint.lean)
is $2^{-20038}$ on the common tape event.

If none of these choices works, [double the original relation](../FormalProof4FHE/TFHE/PBSLevelSixDrop.lean).
This gives a nonzero relation on grid five. After normalization at
most [250 positions](../FormalProof4FHE/TFHE/PBSLevelSixTail.lean)
fall outside $0,\pm1,\pm2$ modulo 32. When the earlier two-coefficient
bound applies there are at most
[$32\cdot112^{250}(587/112)^{5517}\le2^{14892}$ possibilities](../FormalProof4FHE/TFHE/PBSLevelSixWide.lean).
The other case belongs to the [previous rare set](../FormalProof4FHE/TFHE/PBSLevelSixRecover.lean).
The extra cost on a good tape is
[$2^{19964-20038}+2^{14892-16291}\le2^{-73}$](../FormalProof4FHE/TFHE/PBSLevelSixBatch.lean).
All counts use the same primitive draws and retain the chronological
phase dependence.

##### Counting distinct coefficient orders in a shared-key history

For $5325\le G\le5517$ self-NANDs the [new bound](../FormalProof4FHE/TFHE/PBSOrderBandStock.lean) is

$$
 P_G\le r_{\rm ord}+G2^{-p}+231/2^{40},
 \qquad r_{\rm ord}\le r_{64}.
$$

At $1/42$ turn, $p=190$. For $5328\le G\le5517$, proving
$r_{\rm ord}\le61G/2^{46}$ would [suffice](../FormalProof4FHE/TFHE/PBSOrderBandCertificate.lean)
for $G2^{-40}$ at $1/42$, $1/44$ or $1/48$. This inequality remains
open. The unconditional range stays at 5,327 linked gates.

**Testing one proposed relation.** After the first request, choose
two disjoint groups of $k$ entries in the relation $q$. Suppose
that in each group every one-site sum can be produced by at most
$M$ digit tuples. The [fixed-relation probability](../FormalProof4FHE/TFHE/PBSOrderMixFixed.lean)
on a good tape is at most $2^{-5399k}M^{2758}$. The two groups may
have different coefficients. Their selection preserves the order
of the actual phase transitions.

For each of $r$ distinct additive orders $2^{j+1}$ represented at
least ten times after the first request, select five occurrences
in each group. Multiplication by $2^j$ maps that order to 32,768
and [kills every smaller order](../FormalProof4FHE/TFHE/PBSOrderMixOrder.lean).
Start at the largest selected order. For a given projected sum,
each five-entry block admits at most 272 digit assignments. Thus $k=5r$ and
$M=272^r$ give [probability at most $2^{-4689r}$](../FormalProof4FHE/TFHE/PBSOrderMixPoint.lean).
This counts digit assignments without assuming independence of their
errors.

**Testing a history.** For each grid of $2^d$ points, $7\le d\le16$,
use $w=17/32$. The [inverse-square sum](../FormalProof4FHE/TFHE/PBSOrderBandSum.lean)
of $g_w$ on this grid is at most $(3/50)2^d$. Lean checks the two
smallest grids directly and uses [512 intervals](../FormalProof4FHE/TFHE/PBSOrderBandBins.lean)
on the others. Assign each possible $q$ on that grid the weight

$$
 b_d(q)=\frac{D_w(q)^{-2}}{2^{56}((3/50)2^d)^G}.
$$

If the fixed-relation bound is at most $b_d(q)$, charge the whole
event that $q$ is a relation. The [union bound](../FormalProof4FHE/TFHE/PBSOrderBandBatch.lean)
over all such tests and all ten grids is at most $10/2^{56}$ on the
same good tape. This amount fits inside the existing $231/2^{40}$.
Consequently on [every remaining history](../FormalProof4FHE/TFHE/PBSOrderBandEscape.lean)
**every** nonzero relation fails these tests, including combinations
of the relations in the remaining sum.

For a relation still contributing to that sum let $m$ be the number
of omitted pivots, at most $G-5268$. The following [rational test](../FormalProof4FHE/TFHE/PBSOrderBandTest.lean)
would exclude it on any containing grid with $r$ represented orders.

$$
 2^{2dm+182}\big((7203/51200)2^d\big)^G \le 2^{4689r}.
$$

The [checked thresholds](../FormalProof4FHE/TFHE/PBSOrderBandTable.lean)
below give the largest length used in each test with $r=d$.
Through that length at least one of the $d$ nontrivial orders
occurs fewer than ten times after the first request.

| Grid exponent $d$ | 7–11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|
| Length through | 5,517 | 5,502 | 5,466 | 5,436 | 5,411 | 5,388 |

For $d=7$, at most four orders can occur ten or more times through
5,339 gates, and at most five through 5,517. For $d=8$, at most six
orders can do so through 5,517. These are necessary conditions on
the remaining event. They give no lower bound on actual gate failure.

##### Removing all one-hundred-twenty-eighth-turn relations

For $5325\le G\le5517$ self-NANDs the
[order-128 theorem](../FormalProof4FHE/TFHE/PBSLevelSevenOrder.lean) gives

$$
 P_G\le r_{128}+G2^{-p}+231/2^{40},
 \qquad r_{128}\le r_{\text{band}}\le r_{64}.
$$

The [remaining event](../FormalProof4FHE/TFHE/PBSLevelSevenRisk.lean)
drops every unpaid relation whose entries are all multiples of 512
(`Quarter.grid 7`). Every relation still contributing to the remaining
price sum therefore has a coefficient of additive order at least 256,
and the [order-count tests](../FormalProof4FHE/TFHE/PBSLevelSevenOrder.lean)
for $8\le d\le16$ carry over to $r_{128}$. The sufficient open bound
for $G/2^{40}$ certification from 5,328 through 5,517 remains
$r_{128}\le61G/2^{46}$ at $42\le d\le69$ and $r_{128}\le45G/2^{46}$ at
$70\le d\le72$.

**Two-threshold pair matching on 128 residues.** Let $q$ lie on grid
seven outside grid six. The [parity condition](../FormalProof4FHE/TFHE/PBSLevelSevenMenu.lean)
gives at least 1,491 odd residues modulo 128, so some odd unit $a$
occurs at least 24 times ($\ge23$ after the initial request). Normalize
$q_j=512(a v_j\bmod128)$. Using [three-block collisions](../FormalProof4FHE/TFHE/PBSLevelSevenPairs.lean)
on $\text{row}(4,1)+\text{row}(8,b)+\text{row}(8,c)$ ($r=40$), Lean
checks all 65 folded rows on the $128\times128$ board via
[base-$2^{48}$ row packing](../FormalProof4FHE/TFHE/PBSLevelSevenBoard.lean)
and [eight parallel row certificates](../FormalProof4FHE/TFHE/PBSLevelSevenNumbers.lean)
against two thresholds:

1. $M_1=456{,}928{,}196{,}201{,}753{,}990{,}583$ ($M_1^{2758}\le2^{5399\cdot40-26677}$).
   Since $\text{chargeBound}(5517,7,249)\le2^{26677}$, any 32 disjoint
   $M_1$-good pairs in the tail (with 16 reserved copies of $1$)
   [pass the existing grid-seven test](../FormalProof4FHE/TFHE/PBSLevelSevenCover.lean)
   at zero new probability cost. Otherwise [greedy matching](../FormalProof4FHE/TFHE/PBSLevelSevenMatch.lean)
   and a [221-node cover tree](../FormalProof4FHE/TFHE/PBSLevelSevenTree.lean)
   place all but at most 63 positions of $v$ inside one of 81 folded
   independent sets of size at most 16, leaving at most
   $81\cdot128\cdot512^{63}(519/32)^{5517}\le2^{22757}$ candidates.
2. $M_2=1{,}198{,}529{,}070{,}519{,}565{,}139{,}538$ ($M_2^{2758}\le2^{5399\cdot40-22840}$).
   Candidates with 32 disjoint $M_2$-good pairs cost at most
   $2^{22757-22840}=2^{-83}$ in all. Any remaining tuple has at most 63
   positions outside one of 56 folded independent sets of size at most
   9 (certified by a 121-node tree), while its double $2q$ lies on
   grid six outside grid five and is already `MixedCount.useful` on
   remaining histories, costing at most $2^{18234-20038}=2^{-1804}$.

The [combined new batch charge](../FormalProof4FHE/TFHE/PBSLevelSevenBatch.lean)
is at most $2^{-82}$ and fits inside the existing $231/2^{40}$ slack.
Separately, for fixed-key deterministic self-NAND orbits,
[`SelfNandCycle.no_failure_of_repeat`](../FormalProof4FHE/TFHE/PBSSelfNandCycle.lean)
proves that if a non-failing prefix repeats a `(Cipher × Bool)` state
at steps $i<j$, then no failure occurs at any step $m\in\mathbb N$.

##### Coupled quarter-wave order mixing and post-rank chains

[Coupled quarter-wave blocks](../FormalProof4FHE/TFHE/PBSQuarterMixWalk.lean)
pair adjacent dyadic orders $(j, j+1)$ on the $4\times4$ grid before
applying the existing [`OrderBand.passes`](../FormalProof4FHE/TFHE/PBSOrderBandWitness.lean)
certificate, so no additional union-bound charge is incurred. Four
occurrences per half at order $2^{j+1}$ and five at order $2^{j+2}$
($\ge10$ total per order, matching `OrderBand.orders`) give path cap
$18{,}016$ and $9{,}601$ bits per pair ($4{,}800.5$ bits per order);
three occurrences per half at order $2^{j+1}$ and five sign-agreed
quarter-turn steps at order $2^{j+2}$ ($\ge19$ occurrences, `orders19`)
give path cap $4{,}416$ and $9{,}796$ bits per pair ($4{,}898$ bits per
order). [Disjoint block plans](../FormalProof4FHE/TFHE/PBSQuarterMixPlan.lean)
mix single orders ($4{,}689$ bits) with either paired block, raising the
[order-scarcity gate limits](../FormalProof4FHE/TFHE/PBSQuarterMixTable.lean)
across $7\le d\le16$ on both `LevelSeven.remains` and post-rank
histories:

| Grid $d$ | Previous `limit d` | `limit10 d` ($\ge10$/order) | `limit19 d` ($\ge19$/order) |
|---:|---:|---:|---:|
| 7 | 5,517 | 5,892 | 5,924 |
| 8 | 5,517 | 5,786 | 5,823 |
| 9 | 5,517 | 5,698 | 5,730 |
| 10 | 5,517 | 5,637 | 5,673 |
| 11 | 5,517 | 5,581 | 5,614 |
| 12 | 5,502 | 5,542 | 5,578 |
| 13 | 5,466 | 5,503 | 5,536 |
| 14 | 5,436 | 5,476 | 5,511 |
| 15 | 5,411 | 5,448 | 5,480 |
| 16 | 5,388 | 5,428 | 5,462 |

To cross the $5{,}516$-column key-switching rank ceiling,
[`PostRank.probability`](../FormalProof4FHE/TFHE/PBSPostRank.lean)
decouples the order-band accounting from `LevelSix`'s $G\le5{,}517$
restriction. For all $5{,}325\le G\le 2^{40}$ self-NANDs (and linked
histories on `((0,0) : Op)`),

$$
 P_G\le r_{\text{post}}+G2^{-p}+231/2^{40},
 \qquad r_{\text{post}}\le r_{\text{open}},
$$

strictly tightening `ParityWalk.openRisk` and its additive constant
while retaining $\ge1{,}106$ top-order positions through $8{,}019$
gates ($\ge136$ at arbitrary length) and certifying `< d` represented
orders beyond $5{,}517$ gates on grids $7\le d\le12$ (`limit10`) and
$7\le d\le13$ (`limit19`).

#### Post-rank low-order elimination

[`PostLow.probability`](../FormalProof4FHE/TFHE/PBSPostLowOrder.lean)
extends full low-order relation elimination past the $5{,}517$
keyswitch rank ceiling across all grids $d=1,2,3,4,5$ while keeping
the $5{,}325\le G\le 2^{40}$ reduction

$$
 P_G\le r_{\text{postLow}}+G2^{-p}+231/2^{40},
 \qquad r_{\text{postLow}}\le r_{\text{post}}\le r_{\text{open}},
$$

with an additional batch charge of at most $5/2^{56}$
([`PostLow.batch`](../FormalProof4FHE/TFHE/PBSPostLowBatch.lean)).
Using a generic base-$2^{72}$ packed-row DP engine over
$\mathbb Z/2^d\mathbb Z$
([`PBSPostLowDP.lean`](../FormalProof4FHE/TFHE/PBSPostLowDP.lean)),
integer Chernoff weights (`scale⁻¹` for $d=2,3,4$ and `scale⁻²` for
$d=5$), and MGF outlier pools for low-diversity vectors
([`PBSPostLowWeights.lean`](../FormalProof4FHE/TFHE/PBSPostLowWeights.lean)):

| Grid / class | Excluded unpaid relations | Certified self-NAND range |
|---|---|---:|
| `Quarter.grid 5` (order $\le 32$, `2048 ∣ q_j`) | All unpaid relations (`strictly_finer5`) | $n \le 5{,}837$ (`+320` past 5,517) |
| `Quarter.grid 4` (order $\le 16$, `4096 ∣ q_j`) | All unpaid relations (`strictly_finer4`) | $n \le 5{,}975$ (`+458` past 5,517) |
| `Quarter.grid 1` (order 2, half-turn) | All unpaid relations (zero batch cost) | $n \le 5{,}975$ |
| `Quarter.grid 4 \ Quarter.grid 1` | Non-half-turn order $\le 16$ | $n \le 6{,}100$ |
| `Quarter.grid 3 \ Quarter.grid 1` | Non-half-turn order $\le 8$ | $n \le 6{,}422$ |
| `Quarter.grid 2 \ Quarter.grid 1` | Non-half-turn order $\le 4$ | $n \le 6{,}780$ |

Every surviving unpaid relation through $5{,}837$ self-NANDs must now
carry a coefficient of order at least $64$ (`¬ 2048 ∣ (q j).val`), and
every surviving unpaid relation through $5{,}975$ self-NANDs must carry
a coefficient of order at least $32$ (`¬ 4096 ∣ (q j).val`).

##### One switch response in arbitrary NAND circuits

Fix any input bits and any list of NAND gates before sampling. The
event is a wrong bit or a violation of the strict radius $1/d$ at
**any** output. The [exact identity](../FormalProof4FHE/TFHE/PBSHybridTotal.lean)
and [interval](../FormalProof4FHE/TFHE/PBSHybridBounds.lean) give

$$
 C\le P_{\rm fail}=C+L
 \le C+J\,2^{-p}+(G-J)\,2^{-q}.
$$

Here $G$ is the instruction count, and $J$ counts gates reading two
*different* previously computed wires. Reading the same result twice,
reading a primary input again, and reconverging paths are allowed.
The [local budgets](../FormalProof4FHE/TFHE/PBSHybridTable.lean) are
unconditional for this decomposition.

| $d$ | $p$ | $q$ |
|---:|---:|---:|
| 42 | 190 | 193 |
| 44 | 184 | 195 |
| 46 | 165 | 176 |
| 48 | 148 | 159 |
| 55 | 102 | 114 |
| 69 | 49 | 61 |
| 72 | 42 | 53 |
| 78 | 29 | 41 |
| 86 | 17 | 28 |

**What remains.** $C$ is the signed effect of retaining the switch
response in each continuation. It can be negative. At $d=42$ it
suffices to prove $C\le G(2^{-40}-2^{-190})$ and it is necessary that
$C\le G2^{-40}$. This leaves a relative gap of at most $2^{-150}$.
Neither estimate for $C$ is known in general. The small bound on $L$
alone does not bound the actual failure probability. The
[reduction](../FormalProof4FHE/TFHE/PBSHybridReduce.lean) only needs the
sufficient inequality on the [remaining schedules](../FormalProof4FHE/TFHE/PBSHybridKnown.lean).
These have valid wire indices and no duplicate requests, from 1,357 to
$2^{40}-1$ gates, with at least one gate having over 1,356 distinct
ancestors including itself. Linked schedules up to 5,176 gates are
also excluded. At $d=42,44,48$ the resulting
[conditional theorems](../FormalProof4FHE/TFHE/PBSHybridStock.lean)
apply to the original circuit with $G$ in the final failure bound
replaced by its distinct gate count.

**The signed term.** Hold fixed the primary encryptions and all of the
key except its switch-mask table $W$, including every error row.
A register file $f$ stores the preceding outputs and all the original
inputs. For the next instruction let $y(W)$ be its output frame,
and let $A(W)$ require a nonzero switch request and an accurate
result. Let $D(W,y)$ indicate a failure in the remaining gates after
pushing the result of frame $y$ onto $f$. In each continuation,
all later gates use the same table and can refer to any earlier
register. At this file the correction is

$$
 \mathbb E_W\big[\mathbf1_{A(W)}
   (D(W,y(W))-\mathbb E_V D(V,y(W)))\big].
$$

The [projection](../FormalProof4FHE/TFHE/PBSHybridProject.lean)
expresses it by conditioning on just the present 630-word switch
response. The contribution to $L$ is the probability of both
$\neg A(W)$ and an actual failure at the current or a later gate.
That distinction preserves equality even on an all-zero request.

To sum the contributions, start at the actual primary inputs.
For each prefix, [average the retained transitions](../FormalProof4FHE/TFHE/PBSHybridSum.lean)
as finite sums, advancing a register file by a frame with its
retained mass. Average the resulting sums over the original fixed
draws. These weights need not be the conditional distribution of
actual registers. The second table in the difference occurs only
inside the proof. There is no extra encryption or evaluation-key draw
in the circuit.

**Paying the local term.** Only the two read registers affect the
local upper bound. [Projecting to those registers](../FormalProof4FHE/TFHE/PBSHybridFactor.lean)
costs at most $2786^2$ for distinct computed wires, and at most $2786$
otherwise. A repeated wire is integrated on the diagonal. No factor
is paid for the other prefix gates. The proof uses the
[paired estimate](../FormalProof4FHE/TFHE/PBSHybridBoth.lean) if both
registers are computed. For a primary input, its original sampled
error exceeds or meets $2^{-18}$ turn with probability at most
[$2^{-512}$](../FormalProof4FHE/TFHE/PBSHybridInput.lean). The
[asymmetric margin](../FormalProof4FHE/TFHE/PBSHybridMargin.lean) uses
$1/d+2^{-18}\le 2/(2d-1)$. For fixed comparison frames, the
[all-zero request](../FormalProof4FHE/TFHE/PBSHybridSilent.lean)
costs at most $2^{-5516}$ by varying each of 394 suffix mask
coordinates over $2^{14}$ shifts. If both sockets name the same
primary input, each shift is halved before NAND doubles it. This is
a count over the existing primary distribution. The
[address](../FormalProof4FHE/TFHE/PBSHybridAddress.lean) and
[rotation](../FormalProof4FHE/TFHE/PBSHybridRotation.lean) proofs
use the original primitive row laws.

##### Conditioning on one switch response

The following identity isolates how key reuse changes the probability
of a first failure. It applies to the actual self-NAND evaluation. Only
one switch response is conditioned on at a time. All continuations
use a single shared key.

Separate the key into $K$ (secret, ring tape and **every** row error)
and the uniform switch-mask table $W$. Write $T_W(z)$ for the next
frame. Three exact facts matter here.

* [**Response.initial**](../FormalProof4FHE/TFHE/PBSResponseEntry.lean)
  proves that integrating the original primary draw makes the entire
  first frame law independent of $W$ at each fixed $K$. A shift of
  a table column is cancelled by a permutation of the primary mask
  prefix. The shift can depend on the suffix and the input error.
  This also preserves whether the first result is accurate. The proof
  does not extend this symmetry to later ciphertexts.
* For a fixed frame $z$, the switch query $c_z$ depends only on $K,z$.
  Its 630-word switched mask $u$ determines the full switched address,
  including the body, by [phase invariance](../FormalProof4FHE/TFHE/PBSResponsePhase.lean).
  When a switch digit is nonzero, the [conditional identity](../FormalProof4FHE/TFHE/PBSResponseFiber.lean)
  expresses an average over $W$ as an average over $u$ followed by
  tables with this response. For a direction $a$ of unit coefficient,
  the table in this inner count is $V+a(u-\mathrm{mask}(V))$ as $V$
  ranges over all tables. Every row error stays fixed.
* For such a query, an [individual output frame](../FormalProof4FHE/TFHE/PBSResponsePoint.lean)
  has probability at most $2786/N$, with $N=2048\cdot2049^{630}$.
  The initial cell may depend on all the angles.

At fixed $K$, retain a transition when the incoming frame is allowed,
the switch query is nonzero and the next output is accurate. Let
$P(z,y)$ be the fraction of tables retaining a transition from $z$ to
$y$. Start with the true first-frame mass $q_0$ restricted to active
keys and accurate first outputs. The [weights](../FormalProof4FHE/TFHE/PBSResponseWeight.lean)
$q_{i+1}=q_iP$ have total mass at most one and every entry at most
$2786/N$ for **all** $i$. These are coefficients of a finite sum.
They are not asserted to be the actual state distribution at depth $i$.

Let $U_j(W,y)$ denote the indicator of reaching the first failure
in the next $j$ steps from $y$, and $\bar U_j(y)$ its mean over $W$.
Define the signed [one-response difference](../FormalProof4FHE/TFHE/PBSResponseProject.lean)

$$
 b_j(K,z)=\mathbb E_W\left[
 \mathbf1_{\rm retained}\big(U_j(W,T_Wz)-\bar U_j(T_Wz)\big)\right].
$$

Equivalently, first average over $u$. For its target $y$, use
$\mathbb E[U_j(W,y)\mid\mathrm{mask}(W)=u]-\bar U_j(y)$ when the
transition is retained, and zero otherwise. Neither the conditioning
identity nor the probability estimate assumes this difference vanishes.

For $g+1$ outputs set

$$
 C_g=\sum_{i<g}\mathbb E_K\sum_z q_i(z)b_{g-1-i}(K,z).
$$

[**Response.sandwich**](../FormalProof4FHE/TFHE/PBSResponseUpper.lean)
gives two unconditional bounds on the true joint failure probability
$P_{\rm fail}$ at the requested radius,

$$
 C_g\le P_{\rm fail}\le C_g+2^{-630}+2^{-63}
 +g\cdot2786(2\cdot 2^{-e}+2^{-2075}).
$$

Here $e=213,207,188,171$ respectively for denominators 42, 44, 46,
48. The two terms in parentheses pay for the two possible incoming
bits and for a zero switch query. At $1/42$ their combined charge
including the factor 2,786 is at most $2^{-200}$ per transition.
The [telescoping proof](../FormalProof4FHE/TFHE/PBSResponseDiagonal.lean)
moves one step from the true continuation into the deterministic
weights, retaining the signed correction exactly at each step.

**A sufficient test with 28 endpoints.** Set
$B_j=\mathbb E_K\mathbb E_{z\ {\rm uniform}}\max(b_j(K,z),0)$.
The [positive part](../FormalProof4FHE/TFHE/PBSResponsePositive.lean)
is taken **after** averaging over the current response. If

$$
 \sum_{j<m} B_j \le m\cdot47/2^{58},
 \qquad m=2^{13},2^{14},\ldots,2^{40},
$$

then [**Response.by_response**](../FormalProof4FHE/TFHE/PBSResponseGrid.lean)
gives $G/2^{40}$ for every length and either starting bit at each of
the four radii. There is no starting-bit or primary distribution
in this test. The prefix certificate handles short chains.
[**Response.via42, via44 and via48**](../FormalProof4FHE/TFHE/PBSResponseTrim.lean)
already pay for the first three summands at $1/42,1/44$ and the first
two at $1/48$, from the primitive laws. The remaining bounds are open.
This positive-part test is stronger than necessary. A large absolute
change of a particular trajectory need not produce a positive signed
correction.

##### Removing a block of 5,272 continuations

For the [backward sets](#working-backward-from-the-first-failure)
the following bounds hold at **every** denominator $42\le d\le55$.

| Maximum transitions $g$ | $\rho(U_g)$ at most |
|---:|---:|
| 5,188 | $2^{-84}$ |
| 5,227 | $2^{-68}$ |
| 5,246 | $2^{-60}$ |
| 5,256 | $2^{-56}$ |
| 5,272 | $2^{-49}$ |
| 5,294 | $2^{-40}$ |
| 5,323 | $2^{-28}$ |

Each entry is a uniform count over starting frames averaged over
stock keys. This table alone gives no such probability for a frame
selected by a prior shared-key evaluation.

[At fixed ring tape](../FormalProof4FHE/TFHE/PBSRippleTape.lean)
the factorial moment bound works with any starting ciphertext
computed from that same tape. Its upper bound depends only on the
table and the fixed program. The [averaged loss](../FormalProof4FHE/TFHE/PBSRippleRisk.lean)
therefore applies to a starting ciphertext reconstructed from the
counted frame, including the actual error words. Through 4,800
transitions we use the [first part of the backward calculation](#starting-the-backward-search-from-the-shared-ring-table).
Afterward we [track binary eliminations](../FormalProof4FHE/TFHE/PBSRippleTrack.lean)
and charge the first loss of a stride-four shift with $v=101/100$.
The [rational comparison](../FormalProof4FHE/TFHE/PBSRippleBudget.lean)
uses one squared inequality with a nonnegative right side.
[Shorter](../FormalProof4FHE/TFHE/PBSRippleLow.lean) and
[longer](../FormalProof4FHE/TFHE/PBSRippleHigh.lean) endpoints
are checked by kernel reduction.

**Two applications to unbounded length.** First,
[Ripple.every](../FormalProof4FHE/TFHE/PBSRippleSigned.lean) gives
the joint $G/2^{40}$ theorem if

$$
 R_{5226}\le\frac{1}{311\cdot2^{40}}-\frac{29}{2^{68}}.
$$

This is the same allowance as the earlier signed test, now omitting
226 more layers.

Second, start a block of $m$ shared transitions after **any** number
of [comparison steps](#reducing-the-comparison-to-a-phase-word-and-a-bit).
The whole signed contribution of the block is its first-failure
probability with the comparison weights, less nonnegative local
charges. It is therefore [at most](../FormalProof4FHE/TFHE/PBSRippleCharge.lean)
$311\rho(U_m)$. This spends the density factor only once. The block
of 5,272 transitions costs at most $311/2^{49}$, including all
cancellations between terms. Thus an alternative
[sufficient test](../FormalProof4FHE/TFHE/PBSRippleBlock.lean) is

$$
 \sum_{5272\le j<m} A_j \le
 m(2^{-41}-2^{-52}) - 311/2^{49},
 \qquad m=2^{13},2^{14},\ldots,2^{40}.
$$

The [stock specializations](../FormalProof4FHE/TFHE/PBSRipplePhase.lean)
cover $d=42,44,46,48,55$. The late signed count and the late phase
bounds are both open. Either would suffice for self-NAND chains.

##### Reducing the comparison to a phase word and a bit

Fix $K$ as in the [one-response calculation](#conditioning-on-one-switch-response),
including the ring masks and all primitive error draws in the key.
For this calculation, the number of possible **nonzero rows** of the
comparison kernel is at most $2\cdot65536$. The state space of the
actual evaluation still has $N=2048\cdot2049^{630}$ frames.

Let $F_K(p,u)$ form the frame from a 16-bit phase $p$ and the 630
switched mask words $u$. The body before the signed half correction
is $p+\langle s,u\rangle$ modulo 65536. For a signed function $f$ on
frames put

$$
 H_K f(p,i)=\mathbb E_u
 [\mathbf1_{\mathrm{fits}(F_K(p,u),i)} f(F_K(p,u))].
$$

Here $\mathrm{fits}$ tests the strict radius with the full ring
calculation. The average counts all 16-bit mask vectors. The
[phase identity](../FormalProof4FHE/TFHE/PBSScalarPhase.lean)
and [row factorization](../FormalProof4FHE/TFHE/PBSScalarRow.lean)
give the following exact formula. At frame $z$ discard the row if
the query is zero or $z$ is outside the allowed set. Otherwise
read the phase of the switch query on $z$ with the switch masks set
to zero **in the phase calculation only**. Use that phase and the
NAND of the uniquely determined bit with itself as the label.
Write $J_K g(z)$ for $g$ at this label, with zero on discarded rows.
Then the comparison kernel applied to $f$ is $J_K H_K f$.

For the very first frame, [permuting the primary prefix](../FormalProof4FHE/TFHE/PBSScalarInput.lean)
leaves its phase unchanged. Write $s_0(g)$ for the average of $g$ at
the initial phase and first intended bit, counted only on active keys.
For every $i\ge0$ and every signed $f$ the
[full comparison identity](../FormalProof4FHE/TFHE/PBSScalarExact.lean)
is

$$
 \sum_y q_i(y) f(y)=s_0\big((H_K J_K)^i H_K f\big).
$$

In particular one may take $f(y)=b_j(K,y)$ with no absolute values.
All dependence of the **actual continuation** on the switch masks
is still present in $b_j$. The reduction changes the dimension of the
comparison recurrence. Computing even one entry can require a sum
over all mask vectors and evaluations at many keys.

**A sufficient test.** Let

$$
 A_j=\mathbb E_K\max\{0,\max_{p,i} H_K b_j(p,i)\}.
$$

The maximum comes after averaging over the whole row, allowing
cancellation. [A single row](../FormalProof4FHE/TFHE/PBSScalarPoint.lean)
gives each frame weight at most $311/N$, even when the phase is
picked at fixed $K$. Hence [the new bound](../FormalProof4FHE/TFHE/PBSScalarClip.lean)
obeys both $A_j\le311 B_j$ and $A_j\le\mathbb E_K\max_y |b_j(K,y)|$,
where $B_j$ is the earlier positive-part average. The
[probability bound](../FormalProof4FHE/TFHE/PBSApertureWeight.lean)
also holds pointwise for $q_i$ for all $i$.

The [initial charge](../FormalProof4FHE/TFHE/PBSApertureGrid.lean)
through $j=5126$ is at most $2^{-35}$ in total. For any one of
$d=42,44,46,48,55$, the [stock theorems](../FormalProof4FHE/TFHE/PBSScalarStock.lean)
give the joint bound $G/2^{40}$ at all self-NAND chain lengths
if the following 28 inequalities hold for that $d$,

$$
 \sum_{5127\le j<m} A_j \le
 m(2^{-41}-2^{-52}) - 2^{-35},
 \qquad m=2^{13},2^{14},\ldots,2^{40}.
$$

These inequalities are **open**. They do not involve the input bit
or a bound conditional on an observed ciphertext history.

##### Removing the first 5,000 steps from the long-chain tests

For a fixed secret, ring tape and all row errors $K$, let $W$ be
the remaining switch-mask table. Use the actual repeated-operand
transition and define $b_j(K,z)$ as in the
[one-response identity](#conditioning-on-one-switch-response).
Write $U_j$ for the frames that reach failure within $j$ steps as
in the [backward calculation](#working-backward-from-the-first-failure).

**A uniform bound over starting frames.** For $d\ge42$ and $j\le5516$,

$$
 \mathbb E_K\max_z|b_j(K,z)|
 \le Q_j=\frac{209}{28}\,2^{40}(181/209)^{5516-j}.
$$

The absolute value is taken after the mean over $W$. The maximizing
frame can depend on all of $K$ and on $j$. This does not allow
selecting the frame based on $W$. The proof [identifies the first-hit
test with failure of a register program](../FormalProof4FHE/TFHE/PBSCountdownVisit.lean)
starting from any accurate frame. The bit determined by that frame
is unique. On allowed frames this [identifies the signed differences](../FormalProof4FHE/TFHE/PBSCountdownMatch.lean).
On other frames $b_j$ vanishes. The
[choice of the initial frame](../FormalProof4FHE/TFHE/PBSCountdownSelect.lean)
is then covered by the earlier stopped-trace estimate.

For $g\le5516$ the [sum over $j<g$](../FormalProof4FHE/TFHE/PBSCountdownWorst.lean)
is at most $181Q_g/28$, in particular $2^{-61}$ at $g=5000$
and $2^{-40}$ at $g=5103$. Hence the 28 tests of
[**Countdown.via42** through **via55**](../FormalProof4FHE/TFHE/PBSCountdownLater.lean)
only require

$$
 \sum_{5103\le j<m}B_j \le m\,47/2^{58}-2^{-40},
 \qquad m=2^{13},\ldots,2^{40}\ \text{in powers of two}.
$$

**Average fraction of frames leading to failure.** Now keep one
table throughout each trajectory and average over the entire stock
key. For $g\le5516$,

$$
 \rho(U_g)\le g\cdot2786(2\cdot2^{-e}+2^{-2075})+181Q_g/28.
$$

The same inequality holds with any nonnegative
[weights depending on $K$](../FormalProof4FHE/TFHE/PBSCountdownWeight.lean)
that sum to at most one at each $K$ and have each entry at most
$2786/N$. Advancing the weights by the retained one-response
operator preserves both bounds. [Iterating the identity](../FormalProof4FHE/TFHE/PBSCountdownCount.lean)
pays the maximum signed error at each step. The maximum needs only
the total mass bound, so there is no extra factor of 2,786 on $Q_g$.

| Strict radius | $e$ | $\rho(U_{4096})$ at most |
|---|---:|---:|
| $1/42$ | 213 | $2^{-188}$ |
| $1/44$ | 207 | $2^{-182}$ |
| $1/46$ | 188 | $2^{-163}$ |
| $1/48$ | 171 | $2^{-146}$ |
| $1/55$ | 125 | $2^{-100}$ |

[**Countdown.uniform_first**](../FormalProof4FHE/TFHE/PBSCountdownPay.lean)
also proves $\rho(U_{5001})\le2^{-61}$ at all five radii.
These are fractions of all frames. They are distinct from the
failure probability with an actual primary encryption.

**One remaining signed count.** Let $D_k(z)$ count allowed safe
predecessors at the same full key $k=(K,W)$. For $h=5000$ and
$M=2^{40}$ put

$$
 R_h=\mathbb E_k\frac1N\sum_z (D_k(z)-1)
      \sum_{i<M}\frac{\mathbf1\{z\in U_i(k)\setminus U_h(k)\}}{i+1}.
$$

Only states reaching a first failure in more than 5,000 and fewer
than $M$ steps enter $R_h$. Safe cycles give zero. The
[first-hit identity](../FormalProof4FHE/TFHE/PBSCountdownTrim.lean)
expresses each layer mass as the mass of layer $\min(i,h)$ plus
the drift on $U_i\setminus U_h$. For the earlier discounted cost $C$,
[**Countdown.bracket**](../FormalProof4FHE/TFHE/PBSCountdownDiscount.lean)
therefore gives $R_h\le C\le R_h+41/2^{61}$ using the uniform bound.
If $R_h\le711/2^{61}$ at one of the five radii,
[**Countdown.all42** through **all55**](../FormalProof4FHE/TFHE/PBSCountdownStock.lean)
give $G/2^{40}$ for actual encryptions at that radius at every length
$G$. The 28 tests and this single test are separate sufficient
conditions. Both remain open. Neither is assumed in the numerical
bounds on the shorter runs.

##### Comparing two actual prefixes under one key

The [window test](../FormalProof4FHE/TFHE/PBSWindowTests.lean)
uses the real primary law and makes no rank check on the long
continuation. It applies at every denominator $42\le d\le69$.
At a fixed key $k$, let $p_i(k,z)$ be the primary probability that
the key is active, gates 1 through $i+1$ are accurate and the last
rotation frame is $z$. Keep that mass unnormalized. For the same
transition and danger sets $U_j$ as above put

$$
 R_m(k,z)=\sum_{j<m}\mathbf 1\{z\in U_j(k)\},\qquad
 D_h(m)=\mathbb E_k\sum_z (p_h(k,z)-p_0(k,z))R_m(k,z).
$$

A frame in the first-hit layer $L_i$ contributes $(m-1-i)_+$ to
$R_m$. Safe cycles contribute zero. The signed difference compares
just two **short** prefixes. The long continuation still uses
exactly the key and errors that produced those prefixes.

Let $F(i)$ be the probability of an active key and a failure among
the first $i+1$ gates. The [disjoint first-hit split](../FormalProof4FHE/TFHE/PBSWindowSplit.lean)
and [finite sum identity](../FormalProof4FHE/TFHE/PBSWindowBalance.lean) give

$$
 \sum_{i<h}\big(F(m+i)-F(i)\big)
 =m\big(F(h)-F(0)\big)+D_h(m).
$$

The left side is at least $h(F(g)-F(h))$ whenever $g\le m$.
The [prefix estimates](../FormalProof4FHE/TFHE/PBSWindowEarly.lean)
give $F(5116)\le15/2^{44}$ and $F(4096)\le2^{-53}$. The
inactive-key charge is at most $2^{-630}$. The factor 2,786
from comparison with uniform frames is absent.

For each row of the table take $m=r(4096/p)2^k$ with $p<r\le2p$
and $0\le k<28$. These [endpoints](../FormalProof4FHE/TFHE/PBSWindowGrid.lean)
round any remaining $g$ up by at most a factor $(p+1)/p$.
Compare $D_h(m)$ to $mv/2^{40}$ at each listed point.

| Prefix shift $h$ | $p$ | Points | Sufficient $v$ | Necessary $v$ |
|---:|---:|---:|---:|---:|
| 5,116 | 16 | 448 | 4,814 | 8,124 |
| 256 | 16 | 448 | 240 | 264 |
| 64 | 64 | 1,792 | 63 | 64.5 |

If **any one row** passes with its sufficient value, the joint risk is at most
$G/2^{40}$ for **every** length $G$ of the self-NAND chain. Conversely,
that all-length guarantee implies all [three necessary tests](../FormalProof4FHE/TFHE/PBSWindowClose.lean),
by $D_h(m)\le h(m+(h+1)/2)2^{-40}$. The last row leaves a factor
$43/42$ between thresholds. A violation of a necessary test would
contradict the requested guarantee. Failure of a sufficient test
alone would be inconclusive.

**Open.** Lean proves the reduction and both directions of the
threshold comparison. The long-future values of the signed sums
are unknown. The small number of endpoints does not make the sums
over the key and frame spaces computationally small.

##### Why exact uniform marginals and one-step collision bounds do not suffice

This is a **counterexample to an inference about finite maps**.
Its transition and key law are artificial. It makes no claim that
TFHEpp can realize them.

Take $N=2048\cdot 2049^{630}$ points, the [same cardinality](../FormalProof4FHE/TFHE/PBSCollapseSize.lean)
as the rotation frames. Use a uniform permutation $s$ of these points
as one common key. Put $h(x)=\lfloor x/2\rfloor$,
$T_s=s^{-1}\circ h\circ s$, and $B_s=\{x\mid s(x)=0\}$. Every
predecessor is allowed. Even the following estimates together
would leave a gap in a proof of long-time correctness.

* For every fixed $x$, $\Pr_s[x\in B_s]=1/N\le2^{-6941}$.
  Every output has [at most two predecessors](../FormalProof4FHE/TFHE/PBSCollapseBound.lean)
  at every key.
* For fixed distinct $x,y$, the chance that $T_s x=T_s y$ is at
  most $1/(N-1)$. Moreover for any fixed $x$, every positive iterate
  $T_s^j x$ has the **exact uniform distribution** over $s$.
  [**Collapse.marginal**](../FormalProof4FHE/TFHE/PBSCollapsePaths.lean)
  uses the fact that $h^j$ has precisely one fixed point and counts
  the off-diagonal pairs by relabeling.
* [**Collapse.early**](../FormalProof4FHE/TFHE/PBSCollapseSize.lean)
  gives probability at most $2^{-1765}$ of any visit to $B_s$ from
  time 0 through 5,176. This holds for every fixed starting state.
* By step 6,942 every start at **every** key has reached $B_s$.
  Indeed $s(T_s^j x)=\lfloor s(x)/2^j\rfloor$.
  [**Collapse.incompatible**](../FormalProof4FHE/TFHE/PBSCollapseSize.lean)
  compares the resulting risk to $6944/2^{40}$.

A proof must use more information about the interaction of the
transition with its key-dependent failure set, or stronger control
of long trajectories. Uniformity of the state after averaging out
the key can coexist with certain failure.

##### Charging excess state mass once in a self-NAND chain

Fix the input bit. Keep all primary draws, at every key, including
any that would have failed a radius or stopping test. Let $m_j(k,z)$
be the primary probability of $F_j(k,x)=z$. The unfiltered mass
depends on the key. With $N=2048\cdot2049^{630}$ define

$$
 E_j(a) = \mathbb E_k \sum_z \max(m_j(k,z)-a/N,0).
$$

[**Overflow.iff_le**](../FormalProof4FHE/TFHE/PBSOverflowMass.lean)
identifies the least additive charge over all state tests at a given
key and multiplier $a$. For the same-key coincidence probability $p_j$,
[**Overflow.previous_test**](../FormalProof4FHE/TFHE/PBSOverflowChain.lean)
gives $E_j(a)\le Np_j/(4a)$ for $a>0$. This allows a small total
amount of mass in very large classes. In particular,
$E_1(a)\le8357/(4a)$ has already been derived from the primitive laws.

For $G=g+1$ self-NANDs, pick any observation time $j\ge g-1$.
For each transition $i<g$, project its possible failing input states
through the next $j-i$ transitions at that same key. Images under a
function never have a larger count than the original set. If an
actual transition fails on an accurate operand, the terminal state
must lie in the union of these images. This argument needs no
independence or invertibility of the transitions, even **after**
an earlier failure. [**Overflow.family**](../FormalProof4FHE/TFHE/PBSOverflowKeys.lean)
therefore pays the excess just once for the entire union.

[**Overflow.joint**](../FormalProof4FHE/TFHE/PBSOverflowRisk.lean)
bounds the probability of any wrong output or radius miss by

$$
  2^{-630}+2^{-63}+ag\,2^{-e}+E_j(a).
$$

Here $2^{-e}$ is the reference cost including the all-zero switch
case. The first two terms cover an inactive key and the first gate.
There is no weight cutoff. The following [tests](../FormalProof4FHE/TFHE/PBSOverflowNumbers.lean)
suffice for $G/2^{40}$ at every length with $j=2^{40}-3$.

| Radius | $e$ | $a$ | Sufficient $E_j(a)$ | Alternatively $p_j$ at most |
|---|---:|---:|---:|---:|
| $1/42$ | 197 | $2^{156}$ | $4934/2^{41}$ | $2^{-6813}$ |
| $1/44$ | 177 | $2^{136}$ | $4934/2^{41}$ | $2^{-6833}$ |
| $1/46$ | 159 | $2^{118}$ | $4934/2^{41}$ | $2^{-6851}$ |
| $1/48$ | 143 | $2^{102}$ | $4934/2^{41}$ | $2^{-6867}$ |

[**Overflow.universal**](../FormalProof4FHE/TFHE/PBSOverflowBudget.lean)
uses the known certificate through 4,933 gates. From 4,934 gates
upwards the stated excess fits the remaining budget. For $G\ge2^{40}$
the joint target is trivial. For just one chain of known length
$G\ge2$ it suffices to prove $E_{G-2}(a)\le G/2^{41}$.

**Local event at an arbitrary index.** At fixed key, successive images
of the finite state space nest until the transition is a permutation
of the remaining image. [**Overflow.upper**](../FormalProof4FHE/TFHE/PBSOverflowStable.lean)
therefore proves $E_i(a)\le E_N(a)$ at **every** index.
[**Overflow.any_index**](../FormalProof4FHE/TFHE/PBSOverflowArbitrary.lean)
shows that $E_N(a)\le2^{-42}$ suffices for a local joint probability
at most $2^{-40}$, even for gates beyond $2^{40}$. The event is
an input within $1/42$ followed by a miss at the selected radius.
No conditioning on success is involved.

**Open.** The long-time values of $E_j(a)$ and $p_j$ are unproved.
The local test uses a much longer time and a smaller allowance than
the whole-chain test. In particular a transition concentrating on a
small set of safe cycles could give large excess without any errors.
An obstruction to this comparison does not by itself obstruct
correctness.

##### A one-step count for arbitrary prior states

Let $T_k$ be the deterministic self-NAND transition on frames.
Count two starting frames $u,v$ uniformly at fixed key. The
[collision theorem](../FormalProof4FHE/TFHE/PBSBasinMoment.lean)
bounds

$$
 N\,\mathbb E_k\Pr_{u,v}[T_k(u)=T_k(v)]\le6964.
$$

There are no conditions on which frames the real NAND chain has
visited. The two uniform frames are indices in a finite count.
All primitive tables and row errors are common to the two transitions.

Each mask angle ranges from 0 to 2048, inclusive. Even though the
two endpoints agree modulo 2048, keeping them separate matters
for the skip condition. The [coordinate count](../FormalProof4FHE/TFHE/PBSBasinProduct.lean)
gives weight $2/2049$ to a fixed endpoint and $1/2049$ to other bins.
Using the [last differing gadget row](../FormalProof4FHE/TFHE/PBSBasinVolume.lean)
for separated rotations and this count for identical decompositions,
[**Basin.pair**](../FormalProof4FHE/TFHE/PBSBasinPair.lean)
bounds the probability of the same next angle vector by
$2^{-6930}+2^{-7217}+3\cdot 2^{-6931}$. The estimate holds at each
pair of initial cells. Coincidence of the entire next frame implies
this event.

[**Basin.arbitrary**](../FormalProof4FHE/TFHE/PBSBasinStep.lean)
allows an arbitrary selected input subdistribution at each key.
In particular for all $a\ge0,c>0$,

$$
 E_{j+1}(ac)\le E_j(a)+a\,6964/(4c).
$$

The [composition rule](../FormalProof4FHE/TFHE/PBSBasinTransfer.lean)
pulls the test back through the deterministic transition before
applying the input estimate. This avoids conditioning on the past.
At $j=1,a=2^{51},c=2^{103}$ the new bound is
$E_2(2^{154})\le 3/2^{41}$. [**Basin.four**](../FormalProof4FHE/TFHE/PBSBasinFour.lean)
certifies four self-NANDs jointly at $1/42$ and $2^{-39}$ from
primitive sampling with no test of linear independence.
The existing translation proof covers longer chains at tighter radii.
For long runs the multiplier $ac$ here grows too quickly. The
one-step estimate does not provide the long-time excess bound.

##### Joining two arms under one key

For two previously bootstrapped operands, define a local failure as
both inputs within $1/42$ of their intended encodings and the new
output missing its requested radius. Charge the inactive-secret event
separately. [**Paired.pair**](../FormalProof4FHE/TFHE/PBSPairedLocal.lean)
bounds the average of this event over two uniform reference states
and the stock key by
$B_2=2^{-2075}+1081/2^{200}+B_R(d,t,n)$.
The same bound holds with a common state and a common intended bit.
The uniform states only enter the comparison. For a general pair of
states obtained from an actual run,
[**Paired.compare_pair**](../FormalProof4FHE/TFHE/PBSPairedComparison.lean)
uses the second moment of the pair. For a repeated operand,
**compare_self** uses just a single-state moment.

[**Paired.apply_join**](../FormalProof4FHE/TFHE/PBSPairedApply.lean)
allows another comparison. Group the key, all common inputs and
any other shared primitive draws into $K$. Suppose the two arms are
functions of $(K,x)$ and $(K,y)$, where the two private sets of
primitive draws have a product law with $K$ and each other. Allow
arbitrary selections $P(K,x)$ and $Q(K,y)$. Let $a,b$ bound the two
arm moments, each computed by redrawing **only** its own private
inputs, with the same $K$ on both sides of the comparison. Each
moment includes the factor $N$ and the two copies of that arm's
selection. Then the selected join failure has probability at most
$(ab B_2)^{1/3}$.

Indeed, at fixed $K$, the square of the selected probability is
bounded by the product of the two conditional moments and the
conditional reference probability. Since probabilities are at most
one, the same holds for the cube. A rescaled arithmetic-geometric
mean inequality then permits averaging the three factors separately.
[**Paired.fork**](../FormalProof4FHE/TFHE/PBSPairedFork.lean)
uses no independence between these three quantities, including their
dependence on the common evaluation-key errors.

For example, take one encrypted input per arm and $m+1,n+1$
self-NANDs followed by a NAND of their outputs. Count failures on
**all** $m+n+3$ gates, including the strict word-radius checks.
[**Paired.terminal**](../FormalProof4FHE/TFHE/PBSPairedTerminal.lean)
gives a sufficient test for a joint probability of at most
$(m+n+3)/2^{40}$. It suffices for each arm to bound $N$ times the
unfiltered probability of coincidence at its last state
(index $m$ or $n$) as follows.

| Strict radius | Sufficient bound for each arm | Join cost before inactive secret |
|---|---:|---:|
| $1/42$ | $2^{30}$ | $3/2^{42}$ |
| $1/44$ | $2^{20}$ | $3/2^{42}$ |
| $1/46$ | $2^{12}$ | $3/2^{42}$ |
| $1/48$ | $2^5$ | $3/2^{42}$ |

[**Paired.five42** and **five44**](../FormalProof4FHE/TFHE/PBSPairedFive.lean)
apply the proved value 8,357 at $m=n=1$. The resulting five-gate
joint bounds are $2^{-51}$ at $1/42$ and $2^{-44}$ at $1/44$,
with no coincidence hypothesis. The bounded-circuit results also
cover this size at tighter radii. For long arms these coincidence
bounds remain open. A reconvergence with no private inputs on one
side can have a very large conditional moment on that side. The
two-arm comparison alone gives no general reconvergence proof.

##### Sharing the excess budget across both branches and the join

[**Clipped.joint**](../FormalProof4FHE/TFHE/PBSClippedJoint.lean)
treats $m+1$ and $n+1$ self-NAND gates followed by a NAND of both
outputs. Each arm starts at a separate encrypted primary. The bits
may coincide and every gate uses the very same key. Put
$S=2^{-630}+2\cdot2^{-63}$ and use the reference exponent $e$
from the preceding excess estimate. For nonnegative $a,b$, the
joint probability of a failure anywhere in this circuit is at most

$$
 S + E_m(a) + E_n(b) + (am+bn+ab)2^{-e}.
$$

Here each $E$ uses its own primary bit. The terminal class includes
the complete effect of that input on its arm.
[**Clipped.table**](../FormalProof4FHE/TFHE/PBSClippedTable.lean)
bounds the product of the two masses at a fixed key by charging
each excess against the full probability on the other side. For
the remainder, a failure confined to one arm pays only its own
multiplier. The join pays both multipliers. The proof integrates
over the common key **after** this bound. It never multiplies the
averages of two key-dependent probabilities.

[**Clipped.arms42** through **arms48**](../FormalProof4FHE/TFHE/PBSClippedNumbers.lean)
suffice for $(m+n+3)/2^{40}$ if each arm of length $L$ obeys
$E_{L-1}(a)\le L/2^{40}$ with the indicated common $a$. An alternative
is the bound on $N p_{L-1}$ in the third column.

| Radius | $a$ | Alternative scaled coincidence bound per arm | Proved joint risk for $m=n=1$ |
|---|---:|---:|---:|
| $1/42$ | $2^{78}$ | $L2^{40}$ | $2^{-56}$ |
| $1/44$ | $2^{68}$ | $L2^{30}$ | $2^{-49}$ |
| $1/46$ | $2^{59}$ | $L2^{21}$ | $2^{-43}$ |
| $1/48$ | $2^{51}$ | $L2^{13}$ | $3/2^{40}$ |

The [five-gate estimates](../FormalProof4FHE/TFHE/PBSClippedFive.lean)
use the proved second-state bound directly and optimize the
multiplier separately. They need no excess hypothesis. For longer
arms the terminal cost remains open. Reusing the same primary on
both arms can destroy the product law at fixed key. Such a case
needs a joint comparison or a reduction to a repeated operand.

#### Pooling first visits at arbitrary depth

[**Profile.joint**](../FormalProof4FHE/TFHE/PBSProfileRisk.lean)
gives an alternative shared-key bound for **any fixed NAND program**.
It covers arbitrary fan-out, reconvergence and repeated operands.
Let $G$ be its length, and let failure mean that some gate returns
the wrong bit or a phase outside $1/d$ turn, with $42\le d\le256$.

Use the pair of the intended output bit and the rotation code
(initial cell and all 630 rounded angles, including carries) as a label.
[**Profile.remembered**](../FormalProof4FHE/TFHE/PBSProfileFirst.lean)
shows that a label already evaluated successfully returns exactly
the same ciphertext and retains its radius. Hence only the first
occurrence of a label can give the first failure.
[**Profile.witness**](../FormalProof4FHE/TFHE/PBSProfileSplit.lean)
uses this fact without assuming any earlier gate is correct.

For each of the two observations described below, form a table $M(y)$
by adding, over all gates, the probability of a first visit with
observation $y$. The reference $Q(y)$ adds the corresponding unrestricted
reference probabilities over the same gates. Both tables are
**unnormalized**. For the rotation table the two intended input bits
are included in the observation. Neither table keeps a gate number,
the path by which it was reached or the result of a correctness test.
The two tables use different observations and different reference laws.

Define $E(M,Q,k)=\sum_y\max(M(y)-kQ(y),0)$ and
$C(M,Q)=\sum_{Q(y)>0}M(y)^2/Q(y)$.
[**Profile.pooled** and **optimal**](../FormalProof4FHE/TFHE/PBSProfilePool.lean)
show that pooling never costs more than adding the separate excesses,
and that $E$ is the least additive charge valid for **every** event
on the given observation at multiplier $k$.

Let $A$ denote the address calculation, $R$ the rotation, and $B_A,B_R$
their verified reference bounds for the chosen radius. For any
nonnegative $k,l$ the theorem gives

$$
  \Pr[\text{failure}]\le S(G) + G(kB_A+lB_R) + E_A(k) + E_R(l),
  \qquad S(G)=2^{-44}+2^{-630}+G2^{-79}.
$$

The first two terms in $S$ cover the shared secret and the third
covers primary inputs. All gates in the actual experiment still use
one key. There is no independence assumption on the sequence of
observations, the two error sources, or the polynomial coefficients.

| Strict radius | $\log_2 k$ | $\log_2 l$ | Sufficient $C_A$ | Sufficient $C_R$ |
|---|---:|---:|---:|---:|
| $1/42$ | 76 | 81 | $G2^{34}$ | $G2^{39}$ |
| $1/44$ | 84 | 71 | $G2^{42}$ | $G2^{29}$ |
| $1/46$ | 91 | 61 | $G2^{49}$ | $G2^{19}$ |
| $1/48$ | 98 | 53 | $G2^{56}$ | $G2^{11}$ |

There are two ways to complete the $G/2^{40}$ proof for a program.

* With the listed multipliers, it suffices that $E_A(k)+E_R(l)$
  is at most $G/2^{41}-S(G)$.
  [**Profile.loss42**](../FormalProof4FHE/TFHE/PBSProfileLoss.lean)
  includes the full $1/42$ specialization.
* The two bounds on $C$ in the same row suffice on their own.
  [**Profile.certified**](../FormalProof4FHE/TFHE/PBSProfileCert.lean)
  uses a separate quadratic estimate for each table.
  [**Profile.self42**](../FormalProof4FHE/TFHE/PBSProfileLoss.lean)
  specializes this to a self-NAND chain of any length.

**Open step.** The tables are defined entirely by the primitive draws
and arithmetic. Their large-depth costs have not been bounded in
general. In particular, failing one comparison would refute that
sufficient test only. It would give no lower bound on decryption
failure. The bounded-program guarantees below need neither comparison.

#### Joint signed address check

[**Address.detect**](../FormalProof4FHE/TFHE/PBSAddressObserve.lean)
projects the actual gate onto two integers. They suffice to flag every
window exit when both incoming phases are within $1/d$ turn.

* The first is the phase just after key switching minus the combined
  input phase, in 32-bit units modulo $2^{32}$. It includes narrowing
  the copied prefix and body, the switch-digit residuals, and the
  errors of the actual selected rows.
* The second is $Z$, the sum of the 630 signed five-bit residuals. It
  fits in the range $[-10080,10080]$. The sign comes from the same
  binary key used in the prefix. [The exact identity](../FormalProof4FHE/TFHE/PBSAddressWindow.lean)
  gives its contribution as $Z/131072$ turns. Body rounding and integer
  division together cost at most $16.5/65536$ more.

Writing $D$ for the first integer, an alert requires

$$
  |D/2^{32} + Z/131072 + j|
  \ge 1/8 - 16.5/65536 - 2/d \qquad\text{for every integer }j.
$$

The [reference calculation](../FormalProof4FHE/TFHE/PBSAddressReference.lean)
starts with **the actual combined ciphertext**, selected by any earlier
computation. For this one calculation it averages over the primitive
switch-row law and uniform five-bit fields separately from the request.
It changes no word of the evaluated circuit. If the binary and ternary
weights are $L$ and $T$, the absolute deterministic switching residual
is at most $(L+1)/131072+T/32768$.
[**Address.price_eq**](../FormalProof4FHE/TFHE/PBSAddressRate.lean)
uses the signed mean $315-L$ of $Z$ under this reference. For one
sign the $L$ term cancels. For the other, the centered binary weight
enters twice. Lean bounds both exponential moments at tilt 2560
and averages over the two primitive key parts. This allows
arbitrary dependence of the mask and body words in the original
request.

| Input radius $1/d$ | 42 | 44 | 46 | 48 | 50 | 52 | 55 | 64 | 65 | 66 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Verified $b$ for reference alert probability $\le 2^{-b}$ | 118 | 126 | 133 | 140 | 146 | 152 | 159 | 178 | 180 | 182 |

For any selection event $P$, [**Address.local42** and **local48**](../FormalProof4FHE/TFHE/PBSAddressBudget.lean)
bound the joint probability of $P$, accurate operands and a window
exit by $2^{-42}+\sum_y\max\{m(y)-Kq(y),0\}$. Here $y=(D,Z)$,
$m$ is the actual mass restricted to $P$, and $q$ is the unrestricted
reference mass. The respective $K$ values are $2^{76}$ and $2^{98}$.
[Support](../FormalProof4FHE/TFHE/PBSAddressSupport.lean) follows from
the primitive product measure, even if some error words have zero mass.
Alternatively, $\sum_{q(y)>0}m(y)^2/q(y)$ at most $2^{34}$ or $2^{56}$
respectively suffices for a total of $2^{-42}$. Controlling these
quantities for arbitrary shared-key histories is an open obligation.

#### Comparing the last rotation request

[**Transport.local42** and **local48**](../FormalProof4FHE/TFHE/PBSTransportBudget.lean)
are reductions for a single gate following any fixed program. Take any
event $P$ on the original draws. Count a miss when both operands are
inside $1/42$, the output leaves the requested strict radius, the secret
passes the existing test, and the actual address stays in the NAND
window. The bound on the probability of $P$ **and** this miss is

$$
  K B_d + \sum_y \max\{m(y)-Kq(y),0\}.
$$

* [The observation](../FormalProof4FHE/TFHE/PBSTransportAngles.lean)
  $y$ keeps the secret, rotation mask table, row words and the 630
  rounded mask angles of this gate. The final carry has its own bin.
  Earlier angles, primary inputs and the switch mask table are omitted.
* $m(y)$ is the actual joint probability of $P$ and observation $y$.
  The reference mass $q(y)$ averages the same primitive experiment with
  a uniform 16-bit vector in the last angle calculation and without $P$.
  This average is used only in the proof. The evaluated circuit still
  uses the original shared key and both original operands.
* $B_d$ bounds [the reference event](../FormalProof4FHE/TFHE/PBSTransportUniform.lean)
  for radius $1/d$. For each fixed vector, sum over 511 possible
  rotation cells, retain the signed joint moment for the gadget residual
  and row errors, then average over the **same** secret in both terms.

| $d$ | 42 | 44 | 46 | 48 | 50 | 52 | 55 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Verified $b$ with $B_d\le 2^{-b}$ | 123 | 113 | 103 | 95 | 87 | 79 | 69 |

[**Dense.flat**](../FormalProof4FHE/TFHE/PBSDenseFlat.lean) tests one
bit at each of 1024 coefficients via permutations of the original mask
draw. It allows the existing 34-unit perturbation. A union over at most
$630^2$ tests charges $2^{-1005}$ for an omitted step. For each of
the six mask and body digit polynomials,
[**Dense.tail**](../FormalProof4FHE/TFHE/PBSDenseEnergy.lean) bounds
the chance of squared energy above $630\cdot358000$ by $2^{-151}$.
The combined discard cost is at most $2^{-148}$ per cell.
[**Dense.checked**](../FormalProof4FHE/TFHE/PBSDenseNumeric.lean)
uses total energy at most 1,353,240,000 on the retained paths. No
independence of intermediate polynomial coefficients is used.

For $d=42$ choose $K=2^{81}$, and for $d=48$ choose $K=2^{53}$.
The first term is at most $2^{-42}$ in each case.
[**Transport.compare_rank**](../FormalProof4FHE/TFHE/PBSTransportShift.lean)
bounds the second term by the probability of $P$ and failure of the
existing stride-four translation. It may be smaller. A second test
uses $C=\sum_{q(y)>0}m(y)^2/q(y)$. The [pair identity](../FormalProof4FHE/TFHE/PBSTransportPairs.lean)
expresses this sum through coincidences of two mathematical copies of
the experiment. The bound on the whole intersection is $2^{-42}$ if
$C\le 2^{39}$ at $d=42$, or $C\le 2^{11}$ at $d=48$.

**Open for arbitrary histories.** The table alone gives no such estimate
on $C$ or on the excess mass. The reference calculation also excludes
out-of-window addresses and exceptional secrets. The verified size
limits below are unconditional under the stated primitive model.

#### Arbitrary wiring through 604 distinct gates

[**Program.all66** and **accepts66**](../FormalProof4FHE/TFHE/PBSNetworkSize.lean)
cover every well-formed, fixed program with at most 604 NAND instructions.
The two operands may be the same, both may be old outputs, and any wire
may be read arbitrarily often. All calls use the original evaluation key.
The probability of **any** decoded error or phase error exceeding
65,075,262 word units is at most $G/2^{40}$. The size-only check succeeds
for every nonempty such program in `66 per-gate` mode. The empty program
has no failing outputs.

With repeated gates, $G$ can be the length after caching equal unordered
operand pairs. [**Chronology.distinct**](../FormalProof4FHE/TFHE/PBSChronologyCache.lean)
proves the resulting graph has no duplicate edges. This includes duplicates
created by earlier cache hits. The [**joint theorem**](../FormalProof4FHE/TFHE/PBSChronologyStock.lean)
checks even the outputs whose wires are never used again.

| Strict radius | Bound for any failure among all outputs | Sufficient $G$ |
|---|---|---:|
| $1/66$ | $G/2^{40}$ | 604 |
| $1/65$ | $G/2^{42}$ | 602 |
| $1/64$ | $G/2^{43}$ | 602 |
| $1/65$ | $2^{-40}$ | 5 |
| $1/64$ | $2^{-40}$ | 19 |
| $1/61$ | $2^{-40}$ | 45 |

There is a separate [**local renewal guarantee**](../FormalProof4FHE/TFHE/PBSChronologyLocal.lean).
For any gate, keep that gate and the instructions needed by its two
operands. If this reduced program has at most 594 distinct gates,
the probability that **both inputs are within $1/42$ turn and the output
misses $1/66$ turn** is at most $2^{-40}$. This is a joint event in
the original experiment. It makes no claim about the conditional law
after observing an earlier execution. [**Chronology.each**](../FormalProof4FHE/TFHE/PBSChronologyPaths.lean)
applies to unrestricted circuit width when each gate meets that ancestor
limit. The other wiring tests can still certify larger programs.

For instance, the following circuit adds two two-bit numbers with a carry-in.

```sh
scripts/pbs-check stock-circuit 74 joint 5 0,1 0,5 1,5 6,7 8,2 8,9 2,9 10,11 5,9 3,4 3,14 4,14 15,16 17,13 17,18 13,18 19,20 14,18
```

For all 32 input patterns, [**RMS.adder74**](../FormalProof4FHE/TFHE/PBSRMSExamples.lean)
bounds the probability of an incorrect integer result or **any** violation
of the 18 gate contracts at $1/74$ turn by $2^{-40}$. The two addends use wires 0 and 3,
and 1 and 4 respectively, with the low bit first. Wire 2 supplies the
carry-in. Wires 12, 21 and 22 give the result from least to most significant.
The checker certifies the specified NAND program and radius.
[**Program.addition**](../FormalProof4FHE/TFHE/PBSNetworkAdder.lean)
separately proves its arithmetic interpretation.

##### How the arbitrary wiring bound works

For a fixed nonempty subset of distinct edges, consider the event that
the two switch-slot parities at every signed digit add to zero modulo
two. There are 394 suffix words and seven digits per word. The event
also requires that the earlier mask translations work up to the most
recent operand in the subset. [**Exposure.relation**](../FormalProof4FHE/TFHE/PBSExposureRelation.lean)
bounds this intersection by $2^{-637}$. In particular, the choice of
operands need not expose a new leaf.

* [**Chronology.available**](../FormalProof4FHE/TFHE/PBSChronologyAvailable.lean)
  reindexes the existing random masks for one operand at a time.
  For an original input, vary that input's mask. For a gate output,
  translate the switched mask by permuting the switch table. This fixes
  all earlier wires and pays for up to 2,048 initial rotation cells.
  Both comparisons leave the ring table and the primitive errors intact.
  The bound is on an expectation with an indicator for the prefix.
* Choose the most recent vertex $a$ used by the subset. If its only
  incident edge is a loop, a single count suffices. Otherwise choose
  its most recent distinct neighbor $b$. Compare two values of $a$.
  Subtracting the two parity equations cancels every edge avoiding $a$,
  including those involving vertices between $b$ and $a$. Then compare
  two values of $b$. Only the edge between $a$ and $b$ survives.
  [**Exposure.two**](../FormalProof4FHE/TFHE/PBSExposurePair.lean)
  uses Cauchy–Schwarz twice. The four values are summation variables in
  the bound, with no extra coins in the circuit.
* The four negative mask sums have alternating sum zero. The parity
  equations force the signed residuals to have alternating sum divisible
  by $2^{19}$. Their range then forces exact equality to zero.
  [**The carry calculation**](../FormalProof4FHE/TFHE/PBSRectangleCarry.lean)
  bounds the remaining digit patterns by 32 choices at each of six
  positions and 40 at the highest position.
* [**Schur.table**](../FormalProof4FHE/TFHE/PBSSchurDigit.lean)
  fixes one corner $a$ and counts the other three. At each lower
  digit the matrix of counts indexed by the digits of the two
  opposite corners $a,d$ in the order $-2,-1,0,1$ is
  $\begin{pmatrix}1&2&2&2\\2&1&2&3\\2&2&3&2\\2&3&2&1\end{pmatrix}.$
  Multiplying by $(1000,1124,1283,1124)^T$ gives at most $8.064$
  times that vector, entry by entry. The top digit has row sum 10.
  The product of the fixed corner's digit weights is its potential.
* The two opposite source words at the far end of the comparison
  each get an offset in $[0,22272)$. These are counting variables.
  The remaining two residuals $B,C$ range over intervals of width
  284416. Given the first residual $A$, the integer $B+C-A$ lies in
  $[0,306688)$ after translation. Pairing each possible value in the
  lower half with the value 153344 higher gives at most
  .53344\cdot415488$ choices for $(B,C)$.
  [**Schur.locate**](../FormalProof4FHE/TFHE/PBSSchurPositions.lean)
  gives the encoding. The two incident sums determine the two
  translated source words.
* [**Schur.row_sum**](../FormalProof4FHE/TFHE/PBSSchurInvoice.lean)
  thus bounds the weighted count divided by the fixed corner's
  potential in the uniform space by
  $\left(\frac{8.064^6\cdot10\cdot63712591872}{2^{64}}\right)^{394}
    \le 2^{-2646}.$
  [**Schur.bound**](../FormalProof4FHE/TFHE/PBSSchurBound.lean)
  uses symmetry between opposite corners to transfer the estimate.
  If $u$ is the blurred density divided by the potential,
  $2\le u(x)/u(y)+u(y)/u(x)$ for every contributing pair.
  In either direction one density cancels, leaving the second
  moment of the other. This avoids taking a square root of the
  uniform bound at the transfer step.
* [**Schur.sharp**](../FormalProof4FHE/TFHE/PBSSchurMass.lean)
  applies at a fixed ring table. After the square root for the
  second exposure the mean squared densities over the common table
  suffice, yielding $2^{-1307}$. The 2048 choices for the second cell
  give $2^{-1296}$. A square root and the 2048 choices for the first
  cell give $2^{-637}$.

At the first loss of a unit mask translation, a subset of earlier
edges together with the new edge must satisfy this parity relation.
For $m$ earlier edges there are at most $2^m$ subsets.
[**Chronology.rank_bound**](../FormalProof4FHE/TFHE/PBSChronologyRank.lean)
sums the geometric series. With the earlier bounds for secret weights,
inputs and tests, [**Chronology.fixed_circuit**](../FormalProof4FHE/TFHE/PBSChronologyJoint.lean)
gives
$$2^{-44}+2^{-630}+G\,2^{-79}+(2^G-1)2^{-637}+G\,c\,2^{-50}.$$
Here $c=707,165,50,21$ for $d=66,65,64,61$ respectively. The integer
checker rounds upward in units of $2^{-79}$. The exponential term
bounds the loss of a proof technique. Above the sizes in the table,
the estimate can become inconclusive even when the circuit works.

#### Reconvergence through a shared output

[**Star.diamond65**, **Star.xor65** and **Star.reunion65**](../FormalProof4FHE/TFHE/PBSStarExamples.lean)
give a **single** $2^{-40}$ budget over all four outputs in each
of the following two fixed programs. The radius is strictly below
$1/65$ turn, at most 66,076,419 word units. At $1/66$ turn the
corresponding bounds are $4/2^{40}$. Both programs use just their
listed primary ciphertexts and one common evaluation key. All
probabilities include key generation.

| Gate | Two-input diamond | One-input reuse |
|---|---|---|
| A | NAND(a,b) | NAND(a,a) |
| B | NAND(a,A) | NAND(A,A) |
| C | NAND(b,A) | NAND(A,a) |
| D | NAND(B,C) | NAND(B,C) |

[**Verified.diamond_logic**](../FormalProof4FHE/TFHE/PBSVerifiedLogic.lean)
proves that D in the first column computes XOR. In both programs
the old path test fails because both operands of C have already
been read. The restrictions concern that test. The new bounds
still apply to the same evaluator, including the exact earlier
ciphertexts.

**How the first shared result is handled.** Consider a prefix in which
all requests use pairs from the primary inputs and the first NAND result
A. Each unordered pair may occur once after duplicate elimination.
For a new request involving a primary, a first loss of a unit shift
[produces a binary relation containing the new pair](../FormalProof4FHE/TFHE/PBSStarDetect.lean).
A relation supported only on (A,A) cannot be this witness.

* Hold the value of A fixed for the counting step. If the relation
  includes two different primaries paired together, four translations
  of those primary masks isolate this pair. Otherwise a translation
  by twice the stride toggles the parity of a selected (A,a) and
  preserves (a,a). If only loops occur, one stride toggles the
  selected primary loop. [**Star.witness**](../FormalProof4FHE/TFHE/PBSStarWitness.lean)
  never needs to translate A.
* At most three of four translations pass at each of 394 suffix
  coordinates and seven digit positions, preserving all lower tests.
  [**Star.one_relation**](../FormalProof4FHE/TFHE/PBSStarExtend.lean)
  gives $(3/4)^{394\cdot7}\le2^{-1144}$ per relation.
* In the real execution A depends on the primaries. Before the first
  loss, the first gate has a unit translation. [**Star.by_table**](../FormalProof4FHE/TFHE/PBSStarLoss.lean)
  permutes the original switch masks to bound the loss using a
  reference address vector. It retains the same ring table, errors,
  secret and twiddles. A union over 2,048 choices covers the actual
  initial rotation cell. This leaves A fixed for the primary count
  above without asserting independence between A and its inputs.
  With at most 1,083 pairs, $2048\cdot2^{1083}/2^{1144}=2^{-50}$.
  [**Star.tally**](../FormalProof4FHE/TFHE/PBSStarRank.lean) combines
  these steps with the first-reader and primary-pair tests.

#### Integer accounting for circuit checks

[**Verified.amount**](../FormalProof4FHE/TFHE/PBSVerifiedBudget.lean)
charges a successful schedule in units of $2^{-79}$. For $G$ instructions
with total integer score $S$ in units of $2^{-50}$, the numerator is
$2^{35}+1+G+2^{29}S$. This rounds $2^{-630}$ up to one unit.
A joint $2^{-40}$ certificate requires a numerator at most $2^{39}$.
A separate local criterion bounds the intersection of accurate inputs
and an inaccurate output by $2^{-40}$ for any gate whose score is at
most 959. Scores of 4,096 or more are rejected. Duplicate computations
can be charged once using [**Star.compact**](../FormalProof4FHE/TFHE/PBSStarScore.lean).
[**Verified.complete64** and **forks64**](../FormalProof4FHE/TFHE/PBSVerifiedExamples.lean)
give one $2^{-40}$ budget each for eleven and seven gates at $1/64$.

For unrestricted wiring [**Verified.arbitrary**](../FormalProof4FHE/TFHE/PBSVerifiedAny.lean)
uses any proved scoring function and rational rate. It charges a rejected
gate the signed-shift cost for the part already bounded, then retains
the probability of a specific first miss. This requires an ordinary
secret, safe primary operands, all earlier checks on actual values
successful, a rejected instruction, a new labeled rotation code
and one of the unresolved events in [**Branch.gap**](../FormalProof4FHE/TFHE/PBSBranchGap.lean).
Replaying an already correct labeled code cannot realize that event.
The theorem leaves the risk of these events open outside the
certified classes.

#### Counting mask patterns on the actual shared table

[**Smooth.average_bound**](../FormalProof4FHE/TFHE/PBSSmoothDensity.lean)
compares the 394 extracted suffix words with uniform words. Fix the
secret, error words and initial rotation cell. For a fixed ring table
$R$, write $f_R(u)$ for the extracted suffix from the reference
rotation using switch vector $u$. Form the density of the translated
points $f_R(u)+d$ relative to the uniform torus. Here $u$ ranges over
the reference vectors and $d$ over $[0,22272)^{394}$. The average
over $R$ of the mean squared density is at most $2^{16}$. The sum
over $d$ is a counting device in the proof. No offset is sampled or
added by a NAND gate.

Two reference rotations in this calculation share the same table.
The [**difference estimate**](../FormalProof4FHE/TFHE/PBSSmoothAngle.lean)
handles the last differing gadget row, the identical-digit case and
the exceptional switch angles. It gives at most $2^{-6902}$ for
landing in a specified box of the above width. The ratio of the
two space sizes is at most $2^{6918}$. This proves the second-moment
bound without factorizing the law of the extracted words.

The signed switch expansion leaves an integer residual in
$[-131072,131072)$. A specified vector of marks therefore fits in
a [window](../FormalProof4FHE/TFHE/PBSSmoothContain.lean) of width
$262144+2\cdot22272$ after translation. A doubled input has two
preimages for each attainable displacement and only half the
displacements are attainable. The same count works for both operand
patterns. The uniform window mass is at most $2^{-5426}$. Cauchy–Schwarz
and a union over 2,048 possible cells give
[**Smooth.mark_list**](../FormalProof4FHE/TFHE/PBSSmoothList.lean),
a bound of $2^{h-2694}$ for any list of $4^h$ possible responses
selected using $R$. The other operand can also depend on $R$.
For a first read of a primary mask the exact grid count gives
[**Smooth.uniform_marks**](../FormalProof4FHE/TFHE/PBSSmoothSource.lean)
of $2^{-5516}$ for a single response.

#### Signed digits through 4933 gates

[**Pivot.outputs66**, **self66** and **adjacent66**](../FormalProof4FHE/TFHE/PBSPivotWord.lean)
certify **all** gate outputs in a fixed linked NAND program of length
$G\le4933$. The first gate may use any primary pair. Every later gate
reads the preceding output on either side and any available register
on the other. The theorem permits repeated operands, old registers,
fan-out and a single shared evaluation key. The joint probability of
a wrong bit or distance of at least $1/66$ turn from the intended
encoding at any output is at most $G/2^{40}$. The maximum integer
distance on success is 65,075,262. No gate consumes fresh random coins.
For the same programs **used65**, **used64** and **used61** give
$G/2^{41}$, $G/2^{42}$ and $G/2^{43}$ at strict radii $1/65$, $1/64$
and $1/61$ respectively.

[**Pivot.local66**](../FormalProof4FHE/TFHE/PBSPivotStock.lean) charges
at most $2^{-40}$ at any one gate for the intersection of two
accurate operands (within $1/55$) with an output miss at $1/66$.
The joint bound pays the exceptional-secret probability only once.
For the row and rounding cost $c/2^{50}$ below, the full
[**joint_bound**](../FormalProof4FHE/TFHE/PBSPivotJoint.lean) is

$$
  2^{-44} + 2^{-630} + G(2^{-79}+2^{-57}+c/2^{50}).
$$

The $2^{-57}$ term follows by counting possible signed switch digits
more closely. Fix the $m$ previous requests, with arbitrary linear
dependencies. [**Pivot.select**](../FormalProof4FHE/TFHE/PBSPivotSelect.lean)
eliminates one equation at a time over $\mathbb Z/65536$ using a
coefficient of least 2-adic valuation. This selects at most $m$
original slot coordinates. Among requests for which no stride-four
translation exists, matching the selected responses modulo four
implies equality of all signed marks. The earlier requests are
preserved exactly in the full ring.

At each of $394\cdot7=2758$ digit positions, selecting zero, one
or two slots allows at most one, three or four possible codes.
Both slots together encode one digit in $\{-2,-1,0,1\}$.
[**Pivot.count**](../FormalProof4FHE/TFHE/PBSPivotSize.lean) bounds
the number of codes for $m\le4932$ by
$(9/4)^{2758}(4/3)^m\le 4^{2637}$. The list in
[**Pivot.targets**](../FormalProof4FHE/TFHE/PBSPivotTarget.lean)
can depend on the entire previous history. Applying the signed
collision estimate to this list gives $2^{2637-2694}$ for a
new loss of translation. This counts a proof event. It places no
restriction on the observed values of the digits.

[**Pivot.reach**](../FormalProof4FHE/TFHE/PBSPivotReach.lean) also
searches backwards through unconsumed registers. Three such paths
suffice for a gate and the roots of its operands. The path allowance
is at most $3(m+1)/2^{57}$. [**Pivot.score**](../FormalProof4FHE/TFHE/PBSPivotScore.lean)
chooses the least certified cost from this test, its reduced ancestor
program and the unit-shift tests. At $1/66$, the path test costs at
most $735+116=851$ units of $2^{-50}$. A sufficient condition in
[**Pivot.from_cones**](../FormalProof4FHE/TFHE/PBSPivotPaths.lean)
is that each reduced program has at most 4,933 gates and every gate
either reads the latest result or is the first to use some primary
input in that program. The entire circuit may be wider. Failure of
this test leaves the gate unresolved.

#### Joint row, mask and body error

[**Tilt.used66**, **used65** and **used64**](../FormalProof4FHE/TFHE/PBSTiltStock.lean)
apply to fixed linked stock programs. Each gate after the first must
read the last result at least once. Its other operand can be any
register, including a reused primary input, any older output or the
same last result. All gates share one evaluation key. The table gives
**joint** bounds on the probability that some gate read or output misses
its strict radius. The first gate reads two primary inputs which may
coincide. The bounds also apply to self-NAND chains and chains that
read the latest two registers.

| Strict radius | Maximum word error on success | Maximum gates $G$ | Joint risk |
|---|---:|---:|---:|
| $1/66$ | 65,075,262 | 2,512 | $G/2^{40}$ |
| $1/65$ | 66,076,419 | 2,513 | $G/2^{40}$ |
| $1/64$ | 67,108,863 | 2,514 | $G/2^{40}$ |
| $1/65$ | 66,076,419 | 2,512 | $G/2^{41}$ |
| $1/64$ | 67,108,863 | 2,511 | $G/2^{42}$ |

[**Tilt.word_iff**](../FormalProof4FHE/TFHE/PBSTiltWord.lean) connects
the strict radius $1/d$ to correct decoding and an integer distance
of at most $\lfloor(2^{32}-1)/d\rfloor$ from the intended word
$\pm2^{29}$ modulo $2^{32}$. [**Tilt.local66** and **local65**](../FormalProof4FHE/TFHE/PBSTiltLocal.lean)
give **local** rates. The probability that both inputs lie inside
$1/55$ turn and the output misses $1/66$ is at most $2^{-40}$
through gate 2,500. The same statement for $1/65$ holds through
gate 2,502. These are probabilities of intersections under the
original sampling law. Conditional probabilities given a particular
key or history can differ.

The calculation uses four ingredients.

1. **A signed sum on the actual path.** Write $Y$ for the row error,
   $V$ for the sum of squared row coefficients and $M,B$ for the
   signed mask and body rounding errors in turns. The two parts of
   the gadget projection occur together in
   [**Tilt.project_total**](../FormalProof4FHE/TFHE/PBSTiltProjection.lean).
   The body reads just the coefficient selected by the remaining
   rotation. Its initial rounding error vanishes because both LUT
   encodings are multiples of the gadget spacing. The mask uses a
   step-8 translation grid with 2,048 points, the body a step-256
   grid with 64 points. Both include a possible 34-unit perturbation
   in the difference. [**Tilt.blend_test**](../FormalProof4FHE/TFHE/PBSTiltBlend.lean)
   applies convexity to the two normalized exponential moments with
   weights $31/32$ and $1/32$. The tilts are $6912$ and $214272$,
   giving the same coefficient $6696$ on both signed errors. The
   proof makes no factorization of mask and body probabilities.
2. **Reuse of primitive randomness.** For each reference cell and
   fixed switch vector with low weight $L$ and high weight $H$,
   [**Tilt.process**](../FormalProof4FHE/TFHE/PBSTiltProcess.lean)
   and [**Tilt.tail**](../FormalProof4FHE/TFHE/PBSTiltTerminal.lean)
   bound the clean-path moment of
   $t(Y+M+B)-2^{-50}t^2V/2$ for either sign of $t=\pm6696$.
   The log allowance is $\alpha LH+\beta L+1/2$, with
   $\alpha=(31/32)(14525/10^8)$ and $\beta=(1/32)(44/1000)$.
   The half pays for the first live update. Each backward step
   permutes a ring mask block on which the current digits do not
   depend, then removes the corresponding row-error terms.
   [**Tilt.cell_bound**](../FormalProof4FHE/TFHE/PBSTiltCell.lean)
   pays separately for the omitted paths and the six
   [energy tails](#gadget-energy-with-64-offsets-per-digit).
3. **The two weights share bits.** Under the stock key law $H=L+T$,
   where only the suffix weight $T$ is independent of $L$. Bounding
   the centered suffix moment leaves a quadratic $aL^2+bL$, where
   $a=\alpha+394\alpha^2/8$ and $b=\beta+788\alpha/3$.
   [**Tilt.binary**](../FormalProof4FHE/TFHE/PBSTiltBinary.lean)
   averages this quadratic by induction on the actual bits.
   For $n$ independent centered bits with sum $X$, it proves
   $\mathbb E\exp(a(x+X)^2)\le
   \exp(a(x^2+n/4)/(1-na/2))$ for $a\ge0$ and $na<2$.
   [**Tilt.joint_mean**](../FormalProof4FHE/TFHE/PBSTiltPremium.lean)
   completes the square at $x=315+b/(2a)$. This replaces the
   six-band estimate without assuming a law for accumulated noise.
4. **Rational certificate.** [**Tilt.check**](../FormalProof4FHE/TFHE/PBSTiltCheck.lean)
   takes a denominator $d$, a power-of-two exponent $k$ and two
   candidate charges in units of $2^{-50}$. It subtracts the
   existing numerical allowance $630\cdot695\cdot17/2^{32}$ from
   the radius, pays for $V\le1{,}345{,}680{,}000$, both signs,
   511 cells, and the address errors. The exponential bound uses
   a degree-five lower sum on the nonnegative remainder after
   subtracting $k\log(2)$ with an upper bound on the logarithm.
   [**Tilt.priced**](../FormalProof4FHE/TFHE/PBSTiltAudit.lean)
   proves that a passing check implies both gate rates. For example
   $(66,50,735,707)$ gives 735 for the stride-four test and 707
   for unit translations. These rates cover the tested events.
   The linked theorem also pays the probability of losing a
   translation, the common exceptional-secret probability and
   primary-input errors. The translation argument still has
   [finite capacity](#how-long-can-full-history-conditioning-work).

#### Gadget energy with 64 offsets per digit

[**Fine.stock_bound**](../FormalProof4FHE/TFHE/PBSFineStock.lean)
certifies a property of the gadget digits used at an **actual**
gate. For each of the mask and body polynomials and each of their
three signed digit levels, sum the squares of the 1,024 coefficients
over all 630 rounds. The probability that **any** of the six sums
exceeds $630\cdot356000$ is at most $2^{-61}$ for a linked gate
through gate 2,480. The same conclusion holds whenever
`Branch.fits n os (ordered o)` and the prefix has at most 2,479 gates.
It includes all addresses, even incorrect lookups. It requires
neither successful predecessors nor an assumption on intermediate
coefficient distributions. On the complementary event, the total
squared coefficient norm of the realized row-error sum is at most
$6\cdot630\cdot356000=1{,}345{,}680{,}000$.

1. [**Fine.at_most_one** and **interior**](../FormalProof4FHE/TFHE/PBSFineGrid.lean)
   use the previously proved translation property on the **whole**
   difference polynomial. At level $r$ the digit interval has width
   $16384\cdot64^r$. Use one of 64 within-interval offsets spaced
   $256\cdot64^r$ apart and one of 64 whole-digit translations.
   Even with perturbations of up to 34 word units in either direction,
   at most one offset per coefficient can straddle a boundary. For
   every other offset the shifted digit is exact, including signed wrap.
   These are permutations of existing mask samples used inside the proof.
2. [**Fine.mixture**](../FormalProof4FHE/TFHE/PBSFineMixed.lean)
   bounds a single coordinate at tilt $1/24576$ using rational
   exponential upper bounds $1.014072$ on the exact digit average and
   $1.015401$ on the perturbed envelope average. The mixture costs
   at most $\exp(0.013995)$. The product bound is over the translation
   indices. The original coefficients may be correlated.
3. [**Fine.mgf**](../FormalProof4FHE/TFHE/PBSFineTape.lean) bounds
   the log moment for $k$ steps by $128/3+14.333k$. The first live
   digits use a deterministic maximum. A subsequent live update uses
   a previously sampled block. An idle update has zero energy and
   retains the current test. [**Fine.tail**](../FormalProof4FHE/TFHE/PBSFineTail.lean)
   gives $2^{-76}$ per level and polynomial at the new threshold
   for a fixed reference rotation and active key.
4. [**Fine.adaptive**](../FormalProof4FHE/TFHE/PBSFineAdaptive.lean)
   transfers this result to an arbitrary pair of trees by the signed
   shift, for every fixed row-error tape. It pays for all 2,048 cells,
   giving $2048\cdot6/2^{76}<2^{-62}$ on the event that the shift
   works. The stock bound adds the probability of an inactive secret
   and the cost of losing a shift. The earlier $390000$ allowance
   used in the $1/55$ theorems remains valid.

#### Signed shifts on branching programs

[**Branch.outputs**](../FormalProof4FHE/TFHE/PBSBranchStock.lean)
applies to a fixed list of NAND instructions with $n+1$ primary
inputs. `Branch.accepts n os` checks every gate. Success gives
simultaneous correct decoding and error strictly below $1/55$ turn
at all $G$ outputs, except with probability at most $G/2^{40}$.
This includes every program previously accepted by `Cross.score`.
[**Branch.local55**](../FormalProof4FHE/TFHE/PBSBranchStock.lean)
bounds the event of two valid inputs and an invalid output at
a single accepted gate by $2^{-40}$. All probabilities are over one
joint draw of the inputs and shared key, for any fixed Boolean messages.

* [**Branch.score**](../FormalProof4FHE/TFHE/PBSBranchScore.lean)
  takes the least cost available from the unit-shift method and
  a search for signed shifts at the two producers and current gate,
  in the original order or after reducing to the required ancestors.
  It counts the gate's analytic cost too. A score below 4096 passes
  and [is at most 931](../FormalProof4FHE/TFHE/PBSBranchAccept.lean).
  Each unit costs $2^{-50}$ on ordinary secrets.
* [**Branch.starts**](../FormalProof4FHE/TFHE/PBSBranchPaths.lean)
  proves that through **2,502 gates** it suffices to read either
  the latest result or a primary input making its first appearance
  in the program. This is a sufficient condition on wiring, with
  no additional samples. The actual search can also bring forward
  an older result that has not yet been read. The length restriction
  may be applied to [each reduced ancestor program](../FormalProof4FHE/TFHE/PBSBranchCone.lean)
  separately, without bounding the total number of gates.
* [**Branch.single**](../FormalProof4FHE/TFHE/PBSBranchSingle.lean)
  checks a single $2^{-40}$ budget when all gates pass and their
  scores sum to at most 959. The seven-gate `Slide.forks` example
  checks this in the kernel. It has shared primary inputs, a merge,
  another use of a previously consumed wire and a repeated operand.
  `Branch.share` and `Branch.compact_single` allow paying just once
  for a gate and its exact or operand-swapped copies.

For a first primary read with $m\le2501$ prior queries, the
[signed-pattern estimate](../FormalProof4FHE/TFHE/PBSBranchSource.lean)
bounds the probability of losing the translation by
$4^{2501}/2^{5121}=2^{-119}$. Earlier queries may be dependent.
[Pulling an unused result forward](../FormalProof4FHE/TFHE/PBSBranchVia.lean)
and summing the losses along one path gives
$2^{-119}+2^{m+1}/2^{2543}$. The two producer paths and current
gate together [cost at most](../FormalProof4FHE/TFHE/PBSBranchCost.lean)
$3(2^{-119}+2^{\max(1,m)}/2^{2543})$. When the latest result is
used, the proof pays for losing the current translation only if
the latest producer's translation still works. It adds the
$113/2^{50}$ analytic estimate below.

**Arbitrary programs.**
[**Branch.arbitrary55**](../FormalProof4FHE/TFHE/PBSBranchStock.lean)
proves that the probability of a miss at any read or output is at most

$$
2^{-44}+2^{-630}+G/2^{79}+\operatorname{total}/2^{50}
  +\Pr(\mathrm{residual}).
$$

Here `Branch.total (Branch.score n) os` sums each passing score and
charges 113 for each rejected gate. [The residual](../FormalProof4FHE/TFHE/PBSBranchAny.lean)
requires an ordinary secret, primary reads inside $1/256$, a successful
prefix and a **first actual miss** at a rejected gate. Its intended
bit and full rotation code must be new together. Otherwise
[deterministic replay](../FormalProof4FHE/TFHE/PBSBranchRepeat.lean)
forces the same output as an earlier success. The remaining draw
also [fails both tests](../FormalProof4FHE/TFHE/PBSBranchRisk.lean)
and belongs to the earlier `Route.residual` for `Cross.score`.
[**Branch.gap**](../FormalProof4FHE/TFHE/PBSBranchGap.lean)
separates three disjoint cases on the actual sample.

1. The address is inside the window. The current shift fails and the
   blind-rotation error reaches the event `Coupled.large`.
2. The address is outside. The signed switch term exceeds
   $1560/65536$ in magnitude and the current shift fails.
3. The address is outside and the signed term is within the bound.
   The key-switch error reaches `FourStep.budget`'s tail threshold
   and the producer shifts fail the joint test.

All three exclude the events already charged by the signed-shift
estimates. The general proof still needs a probability bound on these
cases. A failed shift alone supplies no evidence of a wrong output.

#### Two bootstrapped operands through 2,514 gates

[**FourStep.outputs**](../FormalProof4FHE/TFHE/PBSFourStepWord.lean)
certifies conventional stock NAND programs of length $G\le2514$ under
one shared key, with strict radius **$1/55$** and joint failure at
most $G/2^{40}$. After the first instruction each gate must read
the most recent output. Its other operand may be any register,
including that same output. The proof covers the actual correlations
among earlier ciphertexts. The two examples use a repeated operand
at every step or always read the two latest registers. In the latter
case both inputs have been bootstrapped from gate three onward.

[**FourStep.local55**](../FormalProof4FHE/TFHE/PBSFourStepStock.lean)
bounds the joint event that both operands are inside $1/55$ and the
result misses $1/55$ by $2^{-40}$ through gate **2,502**. It also
applies after reducing to the gate's ancestors by `FourStep.cone_local`.
The input requirement matters. The earlier unit-translation estimate
allows $1/42$ on the inputs. The longer-chain proof uses $1/55$
on both sides of the renewal contract. It also gives a joint guarantee
on all the reads and outputs of a linked program, including the
original primary reads, of

$$
2^{-44}+2^{-630}+G/2^{79}+2^{-80}+2^{G-2543}+113G/2^{50}.
$$

This is at most $G/2^{42}$ through 2,511 gates. The program at
length zero has no reads or outputs. Each output check includes
correct decoding and distance at most 78,090,314 word units from the
intended encoding modulo $2^{32}$.

The proof uses the signed-pattern translation estimate below.
The probability bounds below apply to joint events over the primitive
draws. They do not condition on successful preceding gates.

* [**FourStep.draw**](../FormalProof4FHE/TFHE/PBSFourStepPair.lean)
  first moves the later operand while preserving the earlier operand's
  entire history. Moving the earlier operand next gives an upper
  bound by two reference vectors and two choices of rotation cell.
  The same operand twice needs only one reference response. Both
  references use the **same ring tape and row errors**. The retained
  angles depend only on the vector after rounding, so a stride of
  four suffices even when two low bits cannot be freely translated.
* A signed switch term above $1560/65536$ costs $2^{-45}$. With
  input allowance $2/55$, the key-switch tail test accepts 67 bits.
  This gives $2^{22}/2^{68}=2^{-46}$ over all pairs of cells.
  [**FourStep.address_bound**](../FormalProof4FHE/TFHE/PBSFourStepGate.lean)
  combines these terms for a total of $48/2^{50}$.
* The shared-key blind rotation uses the joint signed concentration
  proof at each of 511 possible cells. For a secret-weight band
  with $b$ bits this adds $511(2/2^b+9/2^{63})$.
  [**FourStep.rate55**](../FormalProof4FHE/TFHE/PBSFourStepRate.lean)
  sums the six weight bands to obtain $113/2^{50}$ on ordinary
  secrets and passing translations. Translation losses, exceptional
  secrets and primary errors are included separately in the displayed
  estimate.

The exponential term bounds a loss of a translation. Extending this
argument to unlimited depth requires a way to control first failures
after those losses, or a different bound avoiding them.

#### Signed switching patterns through 2,513 self-NANDs

[**Signed.local48**](../FormalProof4FHE/TFHE/PBSSignedLocal.lean)
bounds the probability of a correct-radius operand followed by an
out-of-radius output by $2^{-40}$ at each of the first **2,502**
self-NANDs. Each instruction reads the preceding register twice.
Both radii are strict $1/48$. This joint event is measured under the
original key and input draw. There is no conditioning on a chosen
key or the outcome of a preceding computation.

[**Signed.joint41** and **Signed.joint40**](../FormalProof4FHE/TFHE/PBSSignedBudget.lean)
bound the probability of any miss among the encrypted input and all
$G\ge1$ outputs by $G/2^{41}$ through 2,502 gates and $G/2^{40}$
through **2,513** gates. The latter joint result does not imply the
same local guarantee beyond gate 2,502. `Signed.outputs`
includes correct decoding and signed word error at most 89,478,485
modulo $2^{32}$. All gates use the same evaluation key. The exact
upper estimate is

$$
2^{-44}+2^{-630}+2^{-79}+2^{G-2543}+9G/2^{45}.
$$

**The transition estimate.** At a query, seek a switch-mask
translation preserving every preceding query and changing the current
mask by multiples of four. Failure forces the current linear response
to vanish modulo four on the exact nullspace.
[**Signed.probe4**](../FormalProof4FHE/TFHE/PBSSignedProbe.lean)
and [**Signed.marks_exist**](../FormalProof4FHE/TFHE/PBSSignedTarget.lean)
put every such response on a list of at most $4^m$ targets for
$m$ preceding observations. The list may depend on all earlier
ciphertexts. The earlier observations may be linearly dependent.

Knowing the responses modulo four fixes every signed switching digit
through its two table entries. For two candidates with the same
response the expanded words agree, leaving a single difference
interval of radius 262,144 word units at each suffix coordinate.
For two paths with a last differing gadget step,
[**Signed.grid_bound**](../FormalProof4FHE/TFHE/PBSSignedGrid.lean)
gives $(2049/2^{24})^{394}\le2^{-5121}$ on the resampled step.
It allows a perturbation of 34 units before doubling. All later
increments agree exactly, including the fixed FFT errors. When all
gadgets agree, a later angular mismatch after a live step forces a
small shifted-mask difference. The remaining angle sequences are
zero up to one free angle and prescribed after it. Their mass is
bounded by $630\cdot2048/2048^{630}\le2^{-6909}$.

Combining the cases gives a common-tape collision probability at most
$2^{-5109}$. [**Signed.mark_list**](../FormalProof4FHE/TFHE/PBSSignedList.lean)
uses $2^{-5108}$ in the second moment, giving
$2^{11}\sqrt{4^m/2^{5108}}=2^{m-2543}$ after allowing 2,048 rotation
cells. The other operand may depend on the same ring tape. The
four-step translation randomizes the retained angles with the original
switch masks. [**Signed.blocked_average**](../FormalProof4FHE/TFHE/PBSSignedAvg.lean)
bounds the event that the preceding query admits its translation
but its consumer loses one. This requires a read of the latest output
and permits a second, earlier operand, including a repeated wire.
Summing these losses geometrically bounds the first loss for a linked
program. The numerical gate estimates above use the self-NAND noise
theorem.

**Unresolved part at arbitrary depth.**
[**Signed.any_depth**](../FormalProof4FHE/TFHE/PBSSignedTail.lean)
allows any cutoff $k$. Replace $2^{G-2543}$ in the formula above
by $2^{k-2543}$ and add the probability of `Signed.remainder`.
This requires an ordinary secret, small input, no translation loss
through the cutoff and no already charged step in the given chain.
A first failure must occur after the cutoff, with distinct labeled
rotation codes up to that gate and a failed stride test. The
exponential cost of counting target responses eventually exceeds the
budget. This leaves the actual failure probability
at larger depths undetermined.

#### Cycles among primary pairs

[**Cross.output55**](../FormalProof4FHE/TFHE/PBSCrossStock.lean)
proves a joint bound $G/2^{40}$ on all $G$ decoded outputs and
their strict $1/55$ word radii under the original primitive draws.
Use `Route.accepts (Cross.score n) 875 os` with $n+1$ inputs.
[**Cross.local55**](../FormalProof4FHE/TFHE/PBSCrossStock.lean)
bounds a single passing gate's local miss with inputs within $1/42$.
The score includes the earlier operand paths and two further checks
on the original and the pruned schedules.

The new check accepts an initial block of up to 1,094 distinct
unordered primary pairs, including self-pairs. It identifies aliases
modulo the primary input count. Later instructions can use the
branching check through 847 total instructions. The direct bound
`Cross.joint` pays one unit of $2^{-50}$ for the *entire*
nonempty block, then one unit per later instruction. For a passing
direct check of cost $U$, the joint estimate for reads and outputs is

$$
2^{-44}+2^{-630}+G/2^{79}+(U+84G)/2^{50}.
$$

[**Cross.complete55**](../FormalProof4FHE/TFHE/PBSCrossExample.lean)
uses all six distinct pairs on three inputs, then combines the six
results with five further NANDs. Its direct cost is six, so
$U+84G=930\le959$ and a single $2^{-40}$ budget covers the eleven
outputs. Lean checks that the previous path method rejects the final
gate.

**Why cycles cost so little.** A missing unit translation in a
collection of distinct pairs implies a nonempty binary relation
among their switching rows by
[**Cross.dependent**](../FormalProof4FHE/TFHE/PBSCrossSpan.lean).
Fix a proposed relation on any subset. If it contains a non-self
edge $(a,b)$, translate each of those two primary mask words by
either zero or $2^{17}4^r$ at coordinate $i$. Sum the four resulting
values of the relation modulo two at digit $r$. Each other pair
cancels because it uses at most one of the two inputs. For $(a,b)$
the two middle terms cancel and the extreme terms differ by one
full digit step, flipping parity. Thus at least one of the four
choices violates the relation. For a set of self-pairs, translating
a single participating input already flips its digit.

The translations preserve every lower digit. They are permutations
of the original uniform masks, so averaging over them costs no
extra random samples in evaluation. [**Cross.decay**](../FormalProof4FHE/TFHE/PBSCrossMass.lean)
bounds the fraction surviving another digit by $(3/4)^{394}$
times the previous mass. Across seven digits each fixed relation
costs at most $2^{-1144}$. A union bound over at most $2^m$ subsets
of $m$ edges gives the stated threshold. This reasoning preserves
the dependence between shared inputs, digits and repeated operands.
The argument uses the exact linear form of input masks before
bootstrapping. It leaves the general case of pairs of adaptively
generated ciphertexts open.

#### Following the two operands

[**Route.output55**](../FormalProof4FHE/TFHE/PBSRouteCycle.lean)
gives the same $G/2^{40}$ joint bound and exact $1/55$ word check
on a larger class of conventional NAND programs. Test each gate with
`Route.score n os o ≤ 875` or the whole program with
`Route.accepts (Route.score n) 875 os`. As elsewhere $n+1$
is the number of primary inputs and the most recent instruction is
first in the list. [**Route.local55**](../FormalProof4FHE/TFHE/PBSRouteStock.lean)
gives the $2^{-40}$ local bound for a single passing gate with both
operands within $1/42$ on the original joint draw.

The score takes the minimum over the original and reduced schedules,
then over two ways to bound the chance of a failed translation.
Both proofs use at most 846 prior queries in the selected schedule.
One uses full linear independence. The other needs only the current
query and the producers of the two operands to have a unit translation,
each preserving its preceding queries. [**Route.raw**](../FormalProof4FHE/TFHE/PBSRoutePin.lean)
proves these suffice. Repeated operands cost one producer.

* For a producer, follow a path of first reads backwards. If the next
  operand is a gate output, permute its producer to the last position
  before this read. The ciphertexts are unchanged. Bound
  the *joint* event that the producer has its
  translation and the consumer loses its own. This costs at most
  $2^{-50}$ by the collision estimate. If the gate first reads a primary
  input, [**Route.source_bound**](../FormalProof4FHE/TFHE/PBSRouteSource.lean)
  gives $2^{-134}$, rounded up to one unit of $2^{-50}$ in the checker.
* [**Route.seek_bound**](../FormalProof4FHE/TFHE/PBSRouteSeek.lean)
  adds these charges along a shortest available path. All preceding
  queries enter the nullspace test, including those off the path.
  The proof allows arbitrary linear dependencies among them. When the
  current instruction reads the latest result, the current loss costs
  just one more unit once that producer has been charged.

For example, take the NAND pairs in order
$A=(a,b), B=(b,c), C=(a,c), D=(B,d), E=(D,C), F=(E,A)$.
The complete triangle of primary pairs survives pruning at $F$ and
the previous check rejects it. The new proof follows $F,E,D$ to $d$
and $A$ to a primary input. The final score is four and the total is
12. Lean checks all six outputs within one $2^{-40}$ budget, for all
four fixed input bits and one evaluation key.

[**Route.arbitrary55**](../FormalProof4FHE/TFHE/PBSRouteCycle.lean)
uses the formula below with $M$ the sum of available scores. A score
of at least 4096 means unavailable, contributes zero to $M$, and
leaves a first-miss probability when the actual translation test fails.
[**Route.smaller**](../FormalProof4FHE/TFHE/PBSRouteStock.lean)
proves this residual event is contained in the earlier residual.
The proof still leaves open histories for which all available paths
stop at reused operands or extend beyond the counting bound.

#### Stock circuits at 1/55 turn

[**Radius.output55**](../FormalProof4FHE/TFHE/PBSRadiusDecode.lean)
bounds the probability that *any* output of a fixed program of $G$
conventional stock NANDs fails its check by $G/2^{40}$ when
[$\texttt{Radius.accepts}$](../FormalProof4FHE/TFHE/PBSRadiusProgram.lean)
holds. For each gate, its reduced ancestor list, including the gate,
must pass the branching check and contain at most 847 instructions.
Program width, duplicate gates and the number of primary inputs are
unrestricted. All bits are fixed before the primitive draw. The check
uses one key for the entire circuit.

A word passes exactly if it decodes to the intended Boolean result
and its phase equals the intended center plus a signed integer $e$
modulo $2^{32}$, with $|e|\le 78{,}090{,}314$. The equivalence to
strict circular distance below $1/55$ is proved in `Radius.word_iff`.
The check compares against the *correct* circuit, even if an earlier
instruction has failed.

Two joint estimates include every operand read as well as every gate
output. Unused inputs incur no charge.

* If the program itself passes the branching check and $G\le847$,
  [**Radius.branching55**](../FormalProof4FHE/TFHE/PBSRadiusStock.lean)
  proves $2^{-44}+2^{-630}+G(2^{-79}+85/2^{50})$.
  This gives $G/2^{42}$ for nonempty programs, including self-NAND
  chains, and one $2^{-40}$ budget through 11 gates.
* For a program passing the per-gate check, sum the lengths of its
  reduced lists to obtain $M$. The bound from
  [**Radius.certified**](../FormalProof4FHE/TFHE/PBSRadiusScope.lean)
  is $2^{-44}+2^{-630}+G/2^{79}+(M+84G)/2^{50}$.
  The integer test $M+84G\le959$ suffices for one $2^{-40}$ budget.
  The nine-gate reconvergent example satisfies this test.

[**Radius.share55**](../FormalProof4FHE/TFHE/PBSRadiusShare.lean)
charges the output guarantee once per distinct instruction in the
globally compressed circuit if its per-gate check passes. In
particular, ten self-NANDs followed by any positive number of identical
consumers of the last output fit a single $2^{-40}$ budget.

For arbitrary wiring, `Radius.arbitrary55` uses the second estimate
with $M$ summed over passing lists and adds the probability of
`Radius.remainder`. This event requires an ordinary secret, safe
primary reads, and a first miss at a rejected gate where the actual
translation test also fails. The structural check alone cannot certify
that this probability is small for every circuit. The quantities
are joint probabilities over the primitive samples, with no conditioning
on the preceding gates having succeeded.

#### Joint concentration at 1/55 turn

[**Coupled.local55**](../FormalProof4FHE/TFHE/PBSCoupledLocal.lean)
proves a stock NAND renewal bound of $2^{-40}$ for the event

$$
|e_1|<1/42,\quad |e_2|<1/42,\quad |e_{\rm out}|\ge 1/55.
$$

The distances are circular distances from the *intended* torus encodings,
so a wrong decoded bit also misses this target. The probability uses
the original joint draw, with a single evaluation key reused throughout.
The proof applies to any gate whose prefix through that gate passes
[`Slide.check`](#branching-circuits-through-847-gates) with at most 847
instructions. [**Coupled.cone55**](../FormalProof4FHE/TFHE/PBSCoupledLocal.lean)
accepts the same test on the reduced `Cone.schedule` for that gate.
No fresh operand or independent intermediate error is required.
The exact local bound for a qualifying list of length $m$ is

$$
2^{-44}+2^{-630}+(m+84)/2^{50}.
$$

The terms pay for exceptional secrets, the first loss of a unit
translation and a tested failure. This is a bound on a joint event.
It does not give a conditional probability for a particular fixed
key, successful prefix or pair of observed operands.

**Joint exponential bound.** Fix a reference switch vector and a
rotation cell. Write $Y$ for the signed row error in turns, $V$ for
the realized sum of squared row multipliers, $A$ for 16384 times
the signed mask component of the gadget-rounding error and $B$ for
$0.000444$ times the product of the low and high secret weights.
For $t=8192$ and $S=tY-2^{-50}t^2V/2$,
[`Coupled.process`](../FormalProof4FHE/TFHE/PBSCoupledProcess.lean)
and [`Coupled.last_bound`](../FormalProof4FHE/TFHE/PBSCoupledTerminal.lean)
give

$$
\mathbb E\big[\mathbf1_{\rm clean}\exp(S+A-f-B)\big]\le 1,
\qquad 0\le f\le 1/2.
$$

Here $f$ pays for the first live update and the clean event excludes
the existing coarse-grid exceptions. Each step first averages a block
of ring masks. All coefficients through that step stay fixed by
[`Coupled.gain_move`](../FormalProof4FHE/TFHE/PBSCoupledMove.lean).
[`Coupled.rows`](../FormalProof4FHE/TFHE/PBSCoupledRow.lean) then
integrates out the primitive error coordinates of the block, retaining
the same arbitrary nonnegative weight from the preceding history.
The induction preserves the correlations between rounding, the digits
of the next decomposition and all earlier row errors.

Averaging with the row estimate $\mathbb E[\exp S]\le 1$ bounds
$S+(A-B-1/2)/2$ on clean paths by the arithmetic-geometric mean
inequality. The same proof with both signs reversed gives a two-sided
bound on the **sum** of the two error components. Body rounding costs
at most $8192L/2^{32}$ for low weight limit $L$. The arithmetic
allowance remains $630\cdot695\cdot17/2^{32}$. The existing six
energy estimates give $V\le6\cdot630\cdot390000$ outside their
exception. All exceptional cases are charged under the primitive law.

| Low limit | High limit | Signed tail bits per cell | Mass charged at most |
| ---: | ---: | ---: | ---: |
| 342 | 611 | 56 | 1 |
| 354 | 626 | 51 | $2^{-5}$ |
| 365 | 640 | 47 | $2^{-9}$ |
| 376 | 654 | 43 | $2^{-14}$ |
| 390 | 671 | 38 | $2^{-20}$ |
| 409 | 694 | 30 | $2^{-29}$ |

[`Coupled.accepted55`](../FormalProof4FHE/TFHE/PBSCoupledCheck.lean)
checks the rational tail inequalities.
[`Coupled.weights55`](../FormalProof4FHE/TFHE/PBSCoupledWeights.lean)
checks the exact integer counts bounding each successive mass.
The charge in a row of the table with $b$ bits is
$331/2^{54}+511\cdot2/2^b$, including switching, the grid and
energy exceptions and both signs. [`Coupled.rate55`](../FormalProof4FHE/TFHE/PBSCoupledRate.lean)
bounds the sum weighted over the original secret draw by $84/2^{50}$
per gate, uniformly over its preselected computation trees. The
translation test remains inside that event.

#### Checking each gate by its ancestors

[**Cone.used40**](../FormalProof4FHE/TFHE/PBSConeBudget.lean) proves a
joint bound $G/2^{40}$ for all operand reads and all produced NAND
ciphertexts on a fixed $G$-gate circuit accepted by `Cone.accepts n 847 os`.
Here $n+1$ is the number of primary ciphertexts and the head of
`os` is the most recent gate. All gates use the same evaluation key.
The number of gates, primary inputs and consumers of a register can
be arbitrarily large. The check constrains the ancestry of each gate.
The decoded output and signed integer radius version is `Cone.outputs40`.
[**Cone.local40**](../FormalProof4FHE/TFHE/PBSConeStock.lean) bounds the
probability of a specific gate missing $1/48$ when both inputs are
within $1/42$, as a joint event under the original law.

The check is deterministic and uses only the wiring. Each gate passes
if it is at depth at most two, or the following test succeeds.

1. Start with the two operands. [`Cone.slice`](../FormalProof4FHE/TFHE/PBSConeFind.lean)
   keeps just the instructions needed to compute them. Primary
   addresses wrap modulo the number of inputs. Identical operand
   pairs, including swapped pairs, reuse a single result.
2. Attach the current gate. Count the resulting list **including**
   this gate and check that it has at most 847 entries. Run
   [the branching check](#branching-circuits-through-847-gates)
   on the list. An operand previously used elsewhere can be a first
   read within this list. [`Cone.local_eq`](../FormalProof4FHE/TFHE/PBSConeGate.lean)
   proves equality of the local failure events pointwise, including
   the actual finite word calculation. The reductions run only in
   the proof. They do not change the evaluated circuit.

The probability accounting uses `Cone.total n os`, a sum of integer
costs in units of $2^{-50}$. Each shallow gate costs 41. Each other
accepted gate costs 32 plus the size of its reduced list.
`Cone.joint` gives

$$
2^{-44}+2^{-630}+G/2^{79}+\mathrm{total}/2^{50}.
$$

For lists limited to $d\le847$, `Cone.counted` bounds this by
$G(97+\max(d,9))/2^{50}$ for nonempty circuits. Through $d=31$ this
gives $G/2^{43}$. A total up to 959 fits a single $2^{-40}$ budget.
[**Cone.example40**](../FormalProof4FHE/TFHE/PBSConeExample.lean)
checks all nine gates of an example with reversed duplicates,
reconvergence and a later NAND of two previously consumed operands.
All reduced lists have at most six gates.

[**Cone.transfer**](../FormalProof4FHE/TFHE/PBSConeShare.lean) also
allows global deduplication via `Cone.distinct n os`. Apply
`Cone.repeated40` to count each distinct computation once.
[**Cone.fan40**](../FormalProof4FHE/TFHE/PBSConeFan.lean) proves
one $2^{-40}$ bound for $d\le28$ consecutive self-NANDs followed by
**any** positive number of consumers NANDing the last wire with itself.
The identical consumers have exactly equal ciphertexts. `Cone.fan_bound`
uses $d+1$ for the cost through $d=846$ even if there are more than
5,516 gates in total.

For any fixed wiring, [**Cone.split_bound**](../FormalProof4FHE/TFHE/PBSConeRisk.lean)
gives the same formula with the probability of `Cone.remainder` added.
An unaccepted gate costs 32 in the sum. The remainder requires a first
miss with an ordinary secret, an unaccepted gate and a failed translation
test on the actual history. The bound does not assign a distribution to
that history. It leaves open the concentration estimate for this event,
including deeper self-NANDs and dependent branches whose reduced lists
fail the check. A failed check alone implies no error.

#### Branching circuits through 847 gates

[`Slide.check`](../FormalProof4FHE/TFHE/PBSSlideRank.lean) checks a
fixed instruction list from the wiring alone. In chronological order,
at least one operand of each gate must be read for the first time.
Either slot may supply it and a doubled first read counts. The other
operand can have arbitrarily many earlier readers. This applies to
the [linked circuits](#linked-nand-circuits-through-847-gates) below
and also to branching computations. No ciphertext is added or refreshed
to meet the check. Primary aliases wrap modulo the actual input count.
For $I$ inputs use `Slide.check (I-1) os`, with $I>0$.

[`Slide.joint`](../FormalProof4FHE/TFHE/PBSSlideStock.lean) proves the
same strict $1/48$ bound for $G\le847$ gates as `Fiber.linked_bound`.
`Slide.outputs43` gives $G/2^{43}$ for decoded outputs with their word
radii, `Slide.used29` gives a single $2^{-40}$ budget through 29 gates,
and `Slide.local40` proves the local implication for each gate.
[`Slide.forks40`](../FormalProof4FHE/TFHE/PBSSlideExample.lean)
certifies seven NANDs on three inputs. In chronological order they
are $A=(a,b)$, $B=(a,c)$, $C=(A,b)$, $D=(B,a)$, $E=(C,D)$,
$F=(E,B)$ and $G=(F,F)$.

* A first read of a computed register permits moving its producer
  immediately before its consumer in the proof.
  [`Slide.pull`](../FormalProof4FHE/TFHE/PBSSlideTrace.lean)
  preserves the expression for every wire and permutes the query
  list. `Slide.permute` carries the pivot property across this
  permutation. The first pivot loss still costs at most $2^{-50}$.
* On a first read of a primary ciphertext, translate its original
  suffix mask in steps of 256 word units, or 128 for a double read.
  The preceding history stays fixed. The grid count gives at most
  $2^{-980}$ for each of at most $2^{846}$ patterns.
  [`Slide.first_bound`](../FormalProof4FHE/TFHE/PBSSlideFirst.lean)
  gives $2^{-134}$ for the first pivot loss there.

A failed wiring check indicates the need for another argument.
It gives no lower bound on the probability of a wrong result.

#### Linked NAND circuits through 847 gates

[`Fiber.used43`](../FormalProof4FHE/TFHE/PBSFiberStock.lean)
gives an unconditional bound of $G/2^{43}$ for all operand reads and
outputs of a fixed list of $G\le847$ stock NANDs. Every gate after the
first reads the preceding output in either position. The other operand
can be **any** available register, including that same output, an older
output used many times or any primary input. The proof uses one key
for the entire computation. [`Fiber.linked`](../FormalProof4FHE/TFHE/PBSFiberRank.lean)
is decidable on the instruction list alone.

The target is strictly $1/48$ turn around the intended bit. The
equivalent word and decoding guarantee is `Fiber.outputs43`.
The sharper joint bound in `Fiber.linked_bound` is

$$
2^{-44}+2^{-630}+G(2^{-79}+33/2^{50}).
$$

[`Fiber.used29`](../FormalProof4FHE/TFHE/PBSFiberLocal.lean)
therefore covers through 29 gates with one $2^{-40}$ budget.
`Fiber.local40` gives a separate $2^{-40}$ bound at **each** gate
through gate 847 for the joint event that its two inputs are within
$1/42$ and its output misses $1/48$. This is an implication under
the full draw. It does not divide by the probability of input success.
[`Fiber.all_registers`](../FormalProof4FHE/TFHE/PBSFiberChain.lean)
also covers unused primary inputs, replacing $G/2^{79}$ by $I/2^{80}$.
For repeated self-NAND, `Fiber.self` counts the single input once.

**How the adaptive bound works.** A pivot is a translation of the
switching masks that leaves earlier switched vectors fixed and can
move the current one by any vector. This is an algebraic property
of the realized queries. The proof bounds the first loss of a pivot
directly from the primitive masks.

1. On the common nullspace of earlier rows over $\mathbb Z/65536$,
   each new row takes values in a cyclic subgroup.
   [`Fiber.probes`](../FormalProof4FHE/TFHE/PBSFiberGenerator.lean)
   uses at most one binary probe per row, including dependent rows.
   [`Fiber.targets_exist`](../FormalProof4FHE/TFHE/PBSFiberTargets.lean)
   puts every nonpivot's seven low-slot parities on 394 suffix
   coordinates in a list of at most $2^{846}$ patterns.
2. Compare two reference vectors with **the same** ring masks, row
   errors and initial cell. Equal parity patterns constrain every
   coordinate of the mask difference to one of $2\cdot3^6$ intervals,
   even with an arbitrary common second operand. The self-NAND
   comparison doubles the difference. At the last differing gadget
   row, the shared ring mask supplies shifts on a grid.
   [`Fiber.exact_difference`](../FormalProof4FHE/TFHE/PBSFiberExact.lean)
   cancels the later equal-row increments exactly in the finite
   arithmetic model. With the rounding slack, at most 2,049 of
   $2^{24}$ grid points fit each interval. The product bound over
   the original mask shifts is at most $2^{-980}$. In the case
   of identical digits, a live accumulator at a differing rotation
   gives a shifted-mask collision. Two blocks of 92 angles handle
   the other cases. [`Fiber.common_bound`](../FormalProof4FHE/TFHE/PBSFiberAngle.lean)
   bounds the resulting collision probability by $2^{-968}$.
3. A [second-moment bound](../FormalProof4FHE/TFHE/PBSFiberList.lean)
   gives $\sqrt{2^{846}2^{-968}}=2^{-61}$ for hitting the list
   in one cell. Both the list and the other operand can depend on
   the entire ring mask table. Union over 2,048 possible cells
   costs $2^{-50}$. The comparison vectors occur only in finite
   averages in the proof. [`Fiber.loss_average`](../FormalProof4FHE/TFHE/PBSFiberLost.lean)
   transfers this estimate to the actual next query by permuting
   the original switching table along the preceding pivot.
4. `Fiber.rank_bound` charges at most $G/2^{50}$ for the first
   pivot loss. The aggregate energy and row-error proof contributes
   $G/2^{45}$. Exceptional secrets are charged once. The argument
   uses neither independent intermediate coefficients nor a law
   for accumulated noise.

For $D=847+d$ repeated self-NANDs,
[`Fiber.after847`](../FormalProof4FHE/TFHE/PBSFiberExtension.lean) gives

$$
\Pr[\mathrm{failed48}]\le (28016+288d)/2^{50}+\Pr[\mathrm{later847}].
$$

The remaining event requires a first failure from gate 848 on, no
earlier labeled rotation recurrence, and failure of the step-four
test, outside the prefix charges. `Fiber.sufficient847` needs a
bound of $(839312+736d)/2^{50}$ on that probability. The list
size limit constrains this proof technique. It establishes no
failure of the circuit past that limit.

#### Two layers with arbitrary fan-out

[Layer.used43](../FormalProof4FHE/TFHE/PBSLayerUsed.lean) proves a joint
bound of $G/2^{43}$ at strict radius $1/48$ for any fixed $G$-gate NAND
circuit of depth at most two. The event checks every operand read
and every output, even when a gate has no consumers. There is no limit
on the number of primary inputs. The more precise bound is

$$
2^{-44}+2^{-630}+G(2^{-79}+81/2^{51}).
$$

In particular [Layer.used23](../FormalProof4FHE/TFHE/PBSLayerUsed.lean)
gives a single $2^{-40}$ budget through 23 gates. All calls use one
shared key. The bounds include repeated operands, arbitrarily many
uses of a child, two children sharing primary inputs, and reading
a primary input together with a child that used that same input.
Each radius is measured relative to the gate's intended Boolean value.

[Layer.word_iff](../FormalProof4FHE/TFHE/PBSLayerDecode.lean) proves
that this radius is equivalent to correct decoding and a signed
error of at most 89,478,485 word units modulo $2^{32}$ about
$\pm2^{29}$. [Layer.outputs43](../FormalProof4FHE/TFHE/PBSLayerDecode.lean)
states the circuit result directly for that word check.
[Layer.two_layers](../FormalProof4FHE/TFHE/PBSLayerStock.lean)
also covers unused primary ciphertexts, replacing $G/2^{79}$ by
$I/2^{80}$ for $I$ inputs.

The decidable predicate [Layer.twoLayers](../FormalProof4FHE/TFHE/PBSLayerDepth.lean)
checks the dependencies of every gate. The newest register has
index zero. The operation list stores the most recent instruction
at the head. [Layer.reconvergent40](../FormalProof4FHE/TFHE/PBSLayerDecode.lean)
checks a concrete ten-gate example on three encrypted inputs. In
chronological order the primary gates are $A=(a,b)$, $B=(b,c)$,
$C=(b,a)$ and $D=(a,a)$, where each pair denotes a NAND. The remaining
six gates use $(A,B)$, $(A,C)$, $(D,D)$, $(D,a)$, $(B,b)$ and $(C,D)$.

1. [Layer.same_run](../FormalProof4FHE/TFHE/PBSLayerArm.lean) proves
   identical ciphertexts for equal or reversed pairs. They use the
   repeated-operand estimate. For different pairs at least one
   input is used by just one pair. Shifting that input mask by
   $2^{18}$, or $2^{17}$ when used twice in the pair, flips one
   low digit parity and leaves the other branch fixed. When comparing
   a primary input with a child using it twice, a $2^{18}$ shift
   flips only the single occurrence.
2. [Layer.mobile_bound](../FormalProof4FHE/TFHE/PBSLayerProbe.lean)
   bounds a prescribed parity pattern by $2^{-80}$ using 80 original
   mask coordinates. A failed translation for the two primary queries
   costs at most $3/2^{80}$. Once these translations are available,
   the two paths can be compared to references sharing the actual
   ring tape. The same parity bound applies to each nonempty binary
   relation involving the primary queries after fixing both references.
3. [Layer.pair_vector](../FormalProof4FHE/TFHE/PBSLayerAngle.lean)
   charges at most $2050/2^{80}$ for a completely inactive parent
   query in a fixed pair of cells. It includes exceptional early
   angles and aligned later angles. Otherwise cancellation of the two
   paths is controlled by the last live ring row and a shifted-mask
   collision. The repeated-child case uses the same allowance.
   [Layer.reference_cost](../FormalProof4FHE/TFHE/PBSLayerReference.lean)
   sums over all $2048^2$ cell pairs. The resulting loss is at most
   $17/2^{51}$, including the primary-query cost.
4. The ordinary aggregate tail charge adds $2^{-45}$, giving
   $81/2^{51}$ per gate with the exceptional secret charged once.
   Two initial input errors per gate suffice for the used-wire bound.
   Neither operand is resampled. This is an unconditional union bound
   over the same primitive draw, with no assumption about the
   distribution after earlier successes.

For arbitrary wiring [Layer.circuit](../FormalProof4FHE/TFHE/PBSLayerStock.lean)
also gives the all-register bound plus the probability of a first
failure at depth at least three outside the original translation
test. This reduces the set of paths needing further analysis at the
cost of a larger per-gate coefficient than the aggregate test alone.

#### Limits of the translation test

`remaining` requires good primary inputs and secret, followed by a first
failure at a gate with at least one feedback operand, a combined ciphertext
never previously submitted, and a failed mask test.
[History.Circuit.novel](../FormalProof4FHE/TFHE/PBSHistoryRepeat.lean)
excludes exact repeats because valid operands determine the truth value
from the combined phase and the same query produces the same ciphertext.

[History.loop_limit](../FormalProof4FHE/TFHE/PBSHistoryCapacity.lean)
shows that every chain $x_{i+1}=\mathrm{NAND}(x_i,x_i)$ of length
greater than 5,516 has a query failing the current linear test.
If every test passed, the table directions would realize all possible
16-bit responses to the chain. There are only $394\cdot7\cdot2=5516$
row coordinates. This limits that proof strategy. It gives no lower
bound on decryption failure. A depth-independent proof must control
failures on dependent histories even when those histories are common.

#### How long can full-history conditioning work?

The signed-shift test has a finite limit even if the probability
estimate for its first loss can be improved.

* [**Capacity.weighted**](../FormalProof4FHE/TFHE/PBSCapacityCount.lean)
  covers any ordered list of switch queries, including linearly
  dependent ones. Let $S$ count queries admitting a stride-four
  direction that vanishes on **all earlier queries**. Let $F$ count
  the subset admitting a unit direction. Then
  $14S+2F\le16\cdot5516=88256$. A unit shift can encode 16 bits
  of response, a stride-four shift 14. The proof
  [constructs an injection](../FormalProof4FHE/TFHE/PBSCapacityCode.lean)
  by changing one new response while fixing the preceding ones.
  It works even with arbitrary intervening failed shifts.
* At most 6,304 full-history shifts can succeed. For any fixed
  program of greater length,
  [**Capacity.certain**](../FormalProof4FHE/TFHE/PBSCapacityBound.lean)
  proves that `Signed.interrupted` has probability one. For a linked
  program the latest operand retains the entire previous history.
  Thus [**Capacity.maximum**](../FormalProof4FHE/TFHE/PBSCapacityPass.lean)
  applies directly to the number of passing `FourStep.verified`
  tests. With at least 847 linked gates, the probability that more
  than **6,183** tests pass is at most $847/2^{50}$. The first 847
  unit shifts exhaust part of the same capacity except on that
  exceptional event.

One can ask for much less information than an exact linear response.
Consider observing just the rounded mask angles for a gate. The
reference uniform angle vector has $11\cdot630=6930$ bits. Call a
step counted when the conditional mass of its realized vector,
given the previous realized vectors, is at most $2^{-b}$. Lean uses
the inequality on the two prefix masses directly, avoiding division
by zero. No distributional assumption on the intermediate values
is used.

* With the other draws fixed, there are $2^{55601280}$ equally
  likely switch-mask tables. On every path, each counted step
  reduces the number of matching tables by a factor at least $2^b$.
  [**Capacity.exact_limit** and **relaxed_limit**](../FormalProof4FHE/TFHE/PBSCapacityAngles.lean)
  give at most **8,023** counted steps at $b=6930$ or **8,024**
  at $b=6929$. This covers arbitrary deterministic observables of
  those tables.
* Even if **every** primitive sample is allowed to vary, the
  [finite word experiment](../FormalProof4FHE/TFHE/PBSCapacityPopulation.lean)
  with $N$ primary inputs has at most $2^{303417034+32800N}$ possible
  samples. [**Capacity.finite_law**](../FormalProof4FHE/TFHE/PBSCapacityLaw.lean)
  applies to any probability law on a finite space of size at most
  $2^k$. If there are $L$ counted steps, $\Pr[bL\ge k+a]\le 2^{-a}$.
  This follows by bounding the mass of each individual sample by
  $2^{-bL}$ and summing. For **any fixed length** of the self-NAND
  chain with one input, at most **43,794** angle vectors can satisfy
  the twice-uniform conditional mass bound except with probability
  at most $2^{-80}$.

These limits concern proof strategies requiring a separate
near-uniform innovation given the entire past. They do not imply
that noise necessarily grows, that a gate decrypts incorrectly, or
that the requested correctness guarantee is impossible. For instance,
a deterministic return to a previously successful labeled code needs
no new random vector. A proof using only selected failures or a
marginal estimate at the demanded gate need not satisfy these
full-history conditions.

#### Counting masks on dependent histories

[History.Density.density](../FormalProof4FHE/TFHE/PBSHistoryDensity.lean)
counts the original switch-mask tables with a given observable. Fix all
other primitive samples, including the ring mask table and the noisy rows.
For a selected set of switch tables $P$ and an observable $f$, write

$$
m_P(y)=\Pr_W[W\in P, f(W)=y].
$$

For a reference mass $q(y)$ the sum of $m_P(y)$ over any event restricted
to values where $m_P(y)\le k q(y)$ is at most $k$ times its reference
probability. This is a pointwise count with no normalization by the
probability of $P$. The reference averages are proof devices only.

The second bound applies this inequality after the first translation
test has failed. The counts include only local failures with both operands
inside their radii. It admits a parent mask if its selected mass is at most
twice uniform. Outside the NAND window it also checks the pair of child
masks against twice the mass of the corresponding projected uniform
pair. Leaf slots and the redundant slot of a repeated wire are fixed at
zero for this comparison. When the signed statistic has magnitude at
least 51, its joint mass with that pair must be at most $2/2^{18}$ times
the projected reference mass for two distinct computed operands.
For a repeated wire or a primary operand, [Density.diagonal](../FormalProof4FHE/TFHE/PBSHistoryDensity.lean)
proves that every candidate ciphertext already occurs on the diagonal
of the pair of cell indices. The row-error union then has 2048 choices
instead of $2048^2$. [Density.scaled_choice](../FormalProof4FHE/TFHE/PBSHistoryCounts.lean)
uses that saving to relax the two child thresholds to 4096 and $1/64$
respectively, leaving the parent threshold at two. Each comparison uses its own selection.
The tests do not presume that every observed value passes.

[History.Density.loss_bound](../FormalProof4FHE/TFHE/PBSHistoryCounts.lean)
bounds the additional joint risk by $4921/2^{53}$ per feedback gate.
For $F$ gates that read at least one previous output,
[History.Circuit.excess_bound](../FormalProof4FHE/TFHE/PBSHistoryExcess.lean)
therefore gives

$$
\Pr[\mathrm{failed}]\le
\frac{2973G+4921F}{2^{53}}+\Pr[\mathrm{excess}].
$$

Here `excess` is the part of `remaining` outside the additional charge.
[After.joint_excess](../FormalProof4FHE/TFHE/PBSAfterChain.lean)
retains the one-time secret cost instead of repeating it in each
gate allowance. With at most $2G$ inputs it gives the stronger bound

$$
\Pr[\mathrm{failed}]\le
\frac{1025+4922G+9842F}{2^{54}}+\Pr[\mathrm{excess}].
$$

The first instruction always reads primary inputs, so $F\le G-1$.
Consequently `After.joint_sufficient` only needs
$\Pr[\mathrm{excess}]\le (8817+1620G)/2^{54}$.
This is still open for arbitrary wiring.

#### Deterministic recurrence and the remaining event

[History.Circuit.same_response](../FormalProof4FHE/TFHE/PBSHistoryOrbit.lean)
uses the initial rotation cell and all 630 rounded mask angles. The
angles retain a possible carry to 2048 because the implementation's skip
decision matters. Under the shared key, equal codes give equal output
ciphertexts even when the original combined ciphertexts differ.
`witness` shows that an excess event requires a first failing feedback
gate with a new pair of intended output bit and code, failing both the
translation and frequency tests.

For $x_{i+1}=\mathrm{NAND}(x_i,x_i)$, `forever` proves that returning
to an earlier labeled code after a safe prefix implies safety for every
later depth. `chain_bound` leaves only failures before any such return
that also evade both tests. The recurrence argument supplies no estimate
on the time to the first return.

#### One encrypted input and two repeated NANDs

For $y=\mathrm{NAND}(x,x)$ and $z=\mathrm{NAND}(y,y)$,
[Double.twice](../FormalProof4FHE/TFHE/PBSDoubleTest.lean) proves that the
probability of any of $x,y,z$ missing the strict $1/42$-turn contract is
at most $2^{-40}$. Both calls use the same evaluation key. The stock draw
contains exactly one encrypted input. Each repeated operand reads the same
ciphertext. This is an unconditional circuit bound under the modeled
primitive laws.

The proof pays at most $2^{-55}$ for the second gate's remaining event.
It does not multiply probabilities for two uses of a ciphertext.

1. An inactive first switch query forces small sums in the input suffix.
   The original mask bound charges at most $2^{-80}$.
2. When the first query is active, permutations of the existing switching
   table dominate its switched mask by a uniform reference vector. For a
   fixed vector, initial rotation cell, ring mask table and row errors,
   the entire first output is fixed. In particular, the reference second
   query is fixed while varying the original input mask.
3. If the second query is active but has no translation preserving the
   first, [Double.matching](../FormalProof4FHE/TFHE/PBSDoubleDigit.lean)
   forces equality of the lowest switch-digit parities in every suffix
   position. Translating 80 coordinates of the original mask by optional
   increments of $2^{17}$ flips the corresponding parities of the doubled
   input. At most one of $2^{80}$ translations matches a fixed pattern.
4. [Double.inactive](../FormalProof4FHE/TFHE/PBSDoubleReference.lean)
   bounds an inactive reference second query by $2^{-68}$ for each initial
   cell. The proof handles a rotation that never starts and uses the
   repeated-child cancellation bound once it starts. Summing both cases
   of conflict over 2,048 cells costs at most $2^{-56}$.

For $D\ge2$ repeated gates, `Double.continuation` proves

$$
\Pr[\mathrm{failed}]\le
\frac{2973 D+4921(D-1)}{2^{53}}+2^{-55}+\Pr[\mathrm{later}].
$$

The open event requires a first failure at gate three or later, a failed
translation and counting test, and distinct labeled rotation codes up
through that gate. The estimate for two gates does not justify treating
the second output as a newly sampled input.

#### Third repeated NAND under the same key

[Double.thrice](../FormalProof4FHE/TFHE/PBSThirdChain.lean) proves a joint
failure probability of at most $2^{-40}$ for the encrypted input and all
three outputs, with strict radius $1/42$. Each gate reads the preceding
ciphertext twice. The only inputs to the theorem are the Stockham table,
the plaintext bit and the primitive row laws. All calls share one key.

1. Keep the first two switch translations. Losing either costs at most
   $2^{-55}$ by [Double.blocked_bound](../FormalProof4FHE/TFHE/PBSDoubleTest.lean).
   With both present, a failure to translate the third query forces
   [a binary relation](../FormalProof4FHE/TFHE/PBSThirdSpan.lean) among
   the three signed switch-row maps. This follows by eliminating two
   pivots over the 16-bit ring. An odd residual is invertible.
2. [Double.peel_pair](../FormalProof4FHE/TFHE/PBSThirdPair.lean) bounds
   the selected event by a reference average over two switch vectors
   and a union over $2048^2$ cell pairs. It preserves the shared ring
   table and error tape. No step treats the two outputs as independent.
3. A relation involving the original input costs at most $2^{-80}$ per
   choice of the second multiplier, by flipping 80 low digit parities.
   A zero third map costs at most $2^{-68}$ by the inactive-query bound.
   The remaining relation requires equal digit parities for the two
   doubled outputs. For each extracted coordinate, their undoubled
   mask difference modulo $2^{20}$ then avoids the closed interval
   $[393216,655360]$ by [Double.digit_gap](../FormalProof4FHE/TFHE/PBSThirdGap.lean).
4. At the last unequal gadget row the difference of the two digit
   polynomials acts on the **same** ring mask. Its nonzero coefficient
   has magnitude at most 64, so the image contains all multiples of 128.
   For each of 300 coordinates, at least one of five fixed shifts spaced
   by 209920 enters the forbidden interval. This gives
   [$(4/5)^{300} \le 2^{-96}$](../FormalProof4FHE/TFHE/PBSThirdGrid.lean)
   by averaging permutations. The count allows 34 units of error at the
   translated round and 34 per later round where both digit arrays agree.
   The proof unions over the possible last rounds instead of conditioning
   on which round was last.
5. If every gadget row agrees, the two masks stay close. Once the
   first rotation has started, differing angles force a small rotated
   difference of a live accumulator. The existing collision estimate
   covers this case. [Double.common_bound](../FormalProof4FHE/TFHE/PBSThirdAngle.lean)
   includes the exceptional angles and charges at most $2^{-68}$ for
   equal parities for a fixed cell pair, averaged over the reference vectors.

Consequently `Double.stuck_bound` charges $513/2^{54}$ after the cell
union. This includes the [previous parent-mask event](../FormalProof4FHE/TFHE/PBSThird.lean)
by `Double.heavy_bound`. The combined remaining term for three gates is at
most $514/2^{54}$. Paying for the secret once yields the joint estimate

$$
\Pr[\mathrm{failed}] \le
2^{-44}+2^{-630}+4\cdot2^{-80}+(3\cdot4921+514)2^{-54}<2^{-40}.
$$

#### A 1/48-turn guarantee for four repeated NANDs

[Aggregate.prefix48](../FormalProof4FHE/TFHE/PBSAggregateFour.lean)
proves a joint bound of $5/2^{44}$ for the encrypted input and every
output through four self-NANDs. Each step reads the same wire twice and
uses the original evaluation key. The success event requires a strict
phase distance below $1/48$ turn from each wire's intended encoding
modulo one turn. This is 31.25% of a single $2^{-40}$ budget. The only
parameters are the Stockham table, a bit, the primitive row laws and
the depth up to four. The primitive sampling and numerical arithmetic
model is unchanged.

For arbitrary wiring, [Aggregate.circuit48](../FormalProof4FHE/TFHE/PBSAggregateStock.lean)
uses the same strict radius for all primary inputs and all computed
registers. For $I$ primary inputs and $G$ gates it gives

$$
\Pr[\mathrm{failed48}]\le
2^{-44}+2^{-630}+I\,2^{-80}+G\,2^{-45}
 + \Pr[\mathrm{residual48}].
$$

The residual requires a good secret and primary inputs, then a first
failing gate for which `History.tested` fails. This statement uses the
translation test alone. The $1/42$ counting bound below has a different
residual. A claim about one residual cannot be substituted for the other.
The four-gate specialization uses `prefix_tests` and the existing
`Four.unavailable_bound` to pay at most $1922/2^{54}$ for this term.

**Total gadget energy.** Fix the reference address, key and primitive
error tape. For each of the mask and body polynomials and each of the
three levels, sum the squares of the 1024 signed digits at each of 630
rounds. [Aggregate.heavy_bound](../FormalProof4FHE/TFHE/PBSAggregateTape.lean)
bounds the probability that any of these six sums exceeds
$630\cdot390000$ by $6/2^{70}$ for an active key.

* [Aggregate.row_mgf](../FormalProof4FHE/TFHE/PBSAggregateRow.lean)
  uses the existing block translations at spacing 256. A cubic
  exponential majorant includes the 34-word-unit perturbation.
  The conditional exponential moment at tilt $1/16384$ is at most
  $\exp(23.61)$ after a live update.
* The first live contribution can be as large as $1024\cdot32^2$.
  An idle step costs zero and preserves the current accumulator. The
  induction carries a nonnegative test of that state and charges
  $\exp(23.61)+1\le\exp(23.62)$ per step. This yields an exponential
  moment at most $\exp(64+630\cdot23.62)$ for one sum. The factorization
  uses permutations of the primitive mask blocks. The intermediate
  coefficients, row energies and operands may be correlated.
* [Aggregate.controlled](../FormalProof4FHE/TFHE/PBSAggregateError.lean)
  uses the realized predictable squared coefficients in the primitive
  row-error exponential bound. The total proxy is
  $6\cdot630\cdot390000\cdot 2^{-50}$. The event restricting the
  energy remains inside the probability throughout.

**Secret-dependent allowances.** [Aggregate.accepts](../FormalProof4FHE/TFHE/PBSAggregateCheck.lean)
checks the rational inequalities. At projection setting $u$, write
$L,H$ for the two weight limits. The allowance in turns is

$$
\frac{0.000444\,L H + 1/2 + u\cdot0.693147181}{16384}
+\frac{8192 L}{2^{32}} .
$$

[Aggregate.rare](../FormalProof4FHE/TFHE/PBSAggregateProjection.lean)
retains the exceptional-path cost $2^{-61}$ per sign. The two-sided
projection and energy cost per rotation cell is bounded by
$2/2^u+9/2^{63}$. With row setting $v$, the row tail costs $2^{-(v+1)}$.
Using 511 possible cells, the signed switching bound and both
key-switch tails gives a charge per tested gate of at most
$331/2^{54}+511(2/2^u+2^{-(v+1)})$.

| Radius | $L$ | $H$ | $u$ | $v$ | Upper bound on mass charged |
| --- | ---: | ---: | ---: | ---: | ---: |
| $1/44$ | 409 | 694 | 56 | 54 | 1 |
| $1/48$ | 338 | 607 | 59 | 57 | 1 |
| $1/48$ | 356 | 629 | 55 | 53 | $2^{-4}$ |
| $1/48$ | 376 | 654 | 51 | 48 | $2^{-10}$ |
| $1/48$ | 409 | 694 | 44 | 40 | $2^{-20}$ |

The $1/44$ row applies uniformly across the allowed weights. For
$1/48$, [Aggregate.weight_tail](../FormalProof4FHE/TFHE/PBSAggregateWeights.lean)
uses exact coefficient counts from $(1+X)^{630}(2+X)^{394}$ and the
binary marginal. The two weights share all 630 binary coefficients.
[Aggregate.mixture](../FormalProof4FHE/TFHE/PBSAggregateMixture.lean)
charges each later band only when the previous weight limits are
exceeded. Their weighted sum is at most $2^{-45}$ per gate.
[Aggregate.local_bound](../FormalProof4FHE/TFHE/PBSAggregateRenew.lean)
only needs $1/42$-turn inputs for the local implication. The probability
bound covers the joint event of in-budget inputs, a passing test and
an out-of-budget output. It gives no conditional probability after
observing earlier successes.

#### Four successive repeated NANDs

[Four.four](../FormalProof4FHE/TFHE/PBSFourChain.lean) proves
$\Pr[\mathrm{failed}]\le 3/2^{41}$ for one encrypted input and four
consecutive repeated calls, using one shared key. This is 37.5% of
the four-gate budget. The joint event includes every intermediate wire
and uses the same strict $1/42$ radius.

The fourth query can be dependent even when none of the first three
fails its translation test. [Four.cases4](../FormalProof4FHE/TFHE/PBSFourSpan.lean)
classifies this possibility. A two-way relation among computed queries
is covered by the previous mask difference estimate. A relation involving
the input still forces 80 prescribed input parities after fixing the
reference outputs. A three-way relation among computed queries needs
a separate estimate.

At each of the $394\cdot7=2758$ digit positions, a binary relation
among three maps requires an even number of nonzero digits, since
each nonzero digit occupies exactly one slot. Hence one of the three
queries must have at least $\lceil2758/3\rceil=920$ zeros.
A query with no active slot is also covered by this test.

* [Four.sparse_bound](../FormalProof4FHE/TFHE/PBSFourSparse.lean) uses
  permutations of a live block in the existing ring mask. The 14-bit
  shifted word has seven base-four fields. A factor of $3/2$ per zero
  gives mean $(9/8)^7$ over the 14-bit grid. The arithmetic error can
  straddle a cell boundary for at most one of 1024 finer shifts. Counting
  both adjacent cells there costs at most a factor of $1025/1024$
  per coordinate. Consequently the probability is at most
  $((9/8)^7(1025/1024))^{394}/(3/2)^{920}\le 2^{-68}$.
  The factorization is over translations, without independence of
  the observed coefficients.
* [Four.sparse_cells](../FormalProof4FHE/TFHE/PBSFourLast.lean) includes
  the case where no rotation starts, all 630 possible last live rounds
  and all 2048 initial cells. It charges $2^{-47}$ per query.
* [Four.peel_three](../FormalProof4FHE/TFHE/PBSFourPeel.lean) preserves
  both earlier evaluations when translating the third. The reference
  average charges $3\cdot2^{-47}$ for sparse queries, $2\cdot2^{-46}$
  for pair relations and $2^{-45}$ for a relation with the input,
  including all choices of reference cells. These are joint bounds
  under the same primitive draw.
* [Four.unavailable_bound](../FormalProof4FHE/TFHE/PBSFourChain.lean)
  combines this estimate with the first three translation failures
  for a total of at most $1922/2^{54}$. This covers the remaining
  event for four successive repeated NANDs.

The fifth step can involve a binary relation with four computed
queries. Even parity at a position now allows four nonzero digits,
so the pigeonhole argument for 920 zeros does not extend directly.
The [fifth-step proof](#five-successive-repeated-nands) uses the signed
row maps modulo eight to handle this case.

#### Continuing a certified prefix

[After.with_prefix](../FormalProof4FHE/TFHE/PBSAfter.lean) applies to
any fixed circuit extension. It pays once for the secret, once per
primary input, and once per gate for the translation method. The
counting method is charged only for feedback gates in the extension.
The bound on the prefix's remaining event can be supplied separately.
The extension may use every earlier register and the same key.

For $D=d+4$ repeated calls, [After.chain_extension](../FormalProof4FHE/TFHE/PBSAfterChain.lean)
substitutes the four-call certificate and gives

$$
\Pr[\mathrm{failed}]\le
\frac{22635+14764d}{2^{54}}+\Pr[\mathrm{afterFour}].
$$

The open event requires a first failure at gate five or later, no
previous recurrence of a labeled rotation code, and failure of both
tests. The sufficient remaining allowance is
$(42901+1620d)/2^{54}$. This calculation does not use a conditional
distribution given success of the prefix.

To reproduce the audit and fresh kernel replay from the Lean project,
run `lake build FormalProof4FHETest.PBSAudit` followed by
`lake env lean -s 64000 --run scripts/PBSHistoryReplay.lean`.

#### Shifting by four in a repeated-operand chain

[Stride.extension](../FormalProof4FHE/TFHE/PBSStrideStock.lean) handles
a chain of $D=d+4$ conventional self-NANDs from one encrypted input, at
strict radius $1/48$ turn under one shared evaluation key. It proves

$$
\Pr[\mathrm{failed48}]\le
\frac{4995+4608d}{2^{54}}+\Pr[\mathrm{outstanding}].
$$

The first term includes the input, the common secret, the first four
gates and all cases charged by the step-four test for later gates.
[Stride.sufficient](../FormalProof4FHE/TFHE/PBSStrideStock.lean)
needs $\Pr[\mathrm{outstanding}]\le(60541+11776d)/2^{54}$ to conclude
$D/2^{40}$. The event requires a first failure, distinct labeled
rotation codes through that failure, and an unavailable translation
at the failing query or at its operand root outside the NAND window.
[Stride.forever48](../FormalProof4FHE/TFHE/PBSStrideChain.lean)
proves deterministic renewal after a safe return to a labeled code.

[Stride.Shiftable](../FormalProof4FHE/TFHE/PBSStrideMove.lean) asks for
a switch-mask direction that annihilates the earlier queries and has
coefficient four at the current query modulo 65536. Every direction
giving coefficient one can be multiplied by four. This relaxation
admits some dependent histories. It still preserves the earlier
evaluations exactly.

* [Stride.trace_same](../FormalProof4FHE/TFHE/PBSStrideTrace.lean)
  shows that the two lowest mask bits can be dropped in the reference
  averages for the accumulator, projected rounding and adaptive row
  error. The angle includes the carry to 2048. The shifted draw and a
  permutation of a uniform vector have identical retained angles.
  The proof fixes the initial rotation cell separately, including the
  effect of the body correction.
* For signed switching, [Stride.field_mgf](../FormalProof4FHE/TFHE/PBSStrideSigned.lean)
  checks all 32 starting fields, both secret bits and the eight
  shifts by multiples of four. The exponential moment at scale $1/32$
  is at most $\exp(0.104)$ for every starting field. The original
  two low bits can be arbitrarily correlated. The resulting two-sided
  cost at $1560/65536$ turn is at most $2^{-45}$.
* [Stride.budget_ok](../FormalProof4FHE/TFHE/PBSStrideMargin.lean)
  uses the $2/48$ input allowance to accommodate the signed threshold.
  The adaptive row bound for the switch uses one cell for the repeated
  child and costs at most $2048/2^{54}=2^{-43}$.
  [Stride.local_bound](../FormalProof4FHE/TFHE/PBSStrideRenew.lean)
  combines these estimates with the aggregate blind-rotation bounds.
  Averaging the four secret-weight bands costs at most $9/2^{45}$
  per additional gate.

#### Five successive repeated NANDs

[Five.five](../FormalProof4FHE/TFHE/PBSFiveChain.lean) proves

$$
\Pr[\text{input or any of five outputs misses the strict }1/48\text{ radius}]
\le 11651/2^{54} < 2^{-40}.
$$

Each call reads the same ciphertext twice. The five calls share the
switching table, blind-rotation table and their errors. The bound is
joint over the original primitive draw. The translation argument varies
that draw by permutations only.

* [Five.dependence](../FormalProof4FHE/TFHE/PBSFiveSpan.lean)
  eliminates any list of earlier unit pivots. If the fifth query
  cannot be shifted by four while preserving its four predecessors,
  its signed row map is a combination of the earlier maps modulo eight.
  [Five.cases5](../FormalProof4FHE/TFHE/PBSFiveCases.lean)
  separates relations involving the primary input, a sparse query,
  a matched pair, and the case of four odd coefficients among the
  computed queries.
* In the last case [Five.slot_lift](../FormalProof4FHE/TFHE/PBSFiveLift.lean)
  lifts the modular slot relation to an integer one. Each entry
  belongs to $\{-1,0,1\}$. Choosing a common odd multiplier gives
  total absolute coefficient weight at most 12.
  [Five.extracted](../FormalProof4FHE/TFHE/PBSFiveGap.lean)
  bounds the signed combination of doubled output masks by 1,572,864
  word units modulo $2^{32}$ at every tested coordinate.
* If some weighted gadget row is nonzero, consider the last such
  round. The common ring mask can shift its result by any multiple
  of 512 in each of 300 coordinates. The two shifts 0 and $2^{29}$
  per coordinate leave at most one choice inside the required interval.
  This permits 204 units of arithmetic error at the translated round
  and 408 per later round for the doubled masks. The union over all
  possible last rounds costs at most $2^{-290}$ per reference path
  by [Five.selected_bound](../FormalProof4FHE/TFHE/PBSFiveRewind.lean).
* If all weighted rows cancel, the first three digit sequences determine
  the fourth one. Outside [a single exceptional event](../FormalProof4FHE/TFHE/PBSFiveCollision.lean)
  of probability at most $2^{-46}$, two such fourth paths on the same
  tape must agree modulo 2048 on 16 later angles. Averaging translations
  of those angles costs at most $2^{-176}$ per path by
  [Five.unique_fourth](../FormalProof4FHE/TFHE/PBSFiveUnique.lean).
  The exceptional event is paid once for the fourth vector and all its
  cells. The total for odd relations, including $2048^4$ cell tuples
  and $4^3$ factors, is at most $2^{-45}$.
* A relation involving the original input fixes 128 of its parity
  bits after the four reference paths have been fixed. Including the
  possible cells and $8^4$ factors gives $2^{-72}$. The four sparse
  events cost $4\cdot 2^{-47}$ and three pair events cost
  $3\cdot 2^{-46}$. [Five.peel_four](../FormalProof4FHE/TFHE/PBSFivePeel.lean)
  and [Five.blocked5_bound](../FormalProof4FHE/TFHE/PBSFiveChain.lean)
  transfer the sum, at most $2^{-43}$, to the adaptive fifth query
  with all four earlier unit pivots present.

For $D=d+5$, [Five.after_five](../FormalProof4FHE/TFHE/PBSFiveExtension.lean)
proves the stronger continuation bound

$$
\Pr[\mathrm{failed48}]\le (11651+4608d)/2^{54}+\Pr[\mathrm{later}].
$$

The remaining event requires a first failure at gate six or later,
distinct labeled codes through the failure, and a failed step-four test.
The first four unit pivots and a fifth step-four translation are available.
It suffices to bound this event by $(70269+11776d)/2^{54}$.
A fifth shift by four need not give a fifth unit pivot. Reusing the
same elimination lemma without addressing this distinction would leave
a gap. This is a limitation of this proof method.

#### Numerical checks for tighter radii

[History.Radius](../FormalProof4FHE/TFHE/PBSHistoryRadius.lean) checks
the rational blind-rotation row inequality with all other allowances
fixed. At the original per-row energy cap 512,000 the adjacent passing
and failing bit settings are 51 and 52 for $1/42$, 41 and 42 for
$1/44$, and 26 and 27 for $1/48$. To retain setting 51, the check passes
at 421,990 for $1/44$ and at 279,862 for $1/48$, and fails one unit above
each. These are limits of the original uniform per-row test. The
[aggregate bound](#a-148-turn-guarantee-for-four-repeated-nands)
instead controls the total energy and varies both tail settings with
the primitive weights. It certifies the tighter radii on tested paths
and the four-call prefix.

### Conventional NAND on two previous outputs

[Direct.renewal](../FormalProof4FHE/TFHE/PBSDirectRenew.lean) gives a
**partial bound** for the ordinary NAND evaluator with one shared key.
Each operand may be an arbitrary fixed NAND tree. Evaluation uses the
same switch masks $W$, ring masks $R$ and row errors throughout both
trees and at the parent. It draws no extra ciphertexts or operand masks.

Fix the leaves, the Stockham table, a secret of low weight at most 409
and high weight at most 694, and any primitive error tape $x$ with
$x(\mathrm{none})=0$. This zero slot ensures that the already encrypted
input receives no second input error. Average over independent uniform
$W,R$. For any fixed input bits, let $F$ mean that both child phases
are within $1/42$ turn of their respective encodings and the parent
misses the same strict radius around the NAND result. Lean proves

$$
\Pr(F)\le 5121/2^{53}+\Pr(\mathrm{gap}\cap\mathrm{rounding})
  +\Pr(\mathrm{rowsBad}).
$$

This bounds a joint event. Dividing by the probability of correct children
would change the bound. [Direct.radius](../FormalProof4FHE/TFHE/PBSDirectRadius.lean)
uses the $2/42$ input margin, including wraparound, and proves a strict
$1/42$ output margin when the checks pass. Neither radius depends on
tree depth.

[Direct.Free](../FormalProof4FHE/TFHE/PBSDirectHistory.lean) asks whether
a linear combination of switch-mask translations over $\mathbb Z/65536$
leaves every prior switch response fixed and translates the current
mask by an arbitrary vector. The proof averages permutations of the
original table. [One unused row](../FormalProof4FHE/TFHE/PBSDirectRow.lean)
selected by a nonzero digit suffices. An exact repeat of a previous
query always fails this test. Such a repeat alone implies no error.

On histories passing the test, the joint cost of exceeding the signed
switch threshold $1200/65536$ is at most $2^{-53}$. The joint cost of
a gadget projection or digit energy exception is at most $5/2^{43}$,
including a union over 2048 possible initial rotations. Their sum gives
the first term above. The second term counts rounding exceptions on
histories failing the test. The third counts large signed key-switch or
blind-rotation row sums. Earlier outputs depend on the same error tape
that supplies those rows, so a fixed-input row tail cannot be applied
directly to the selected input.

To reach $2^{-40}$, the remaining terms averaged under primitive sampling
and any out-of-range secret probability must together fit in
$3071/2^{53}$ with this allocation. That step is open. The theorem makes
no accumulated-noise distribution assumption.

### Three conventional NANDs with one key

[Triple.law](../FormalProof4FHE/TFHE/PBSTripleStock.lean) samples the
binary and ternary secret, the two evaluation-key mask tables and the
primitive evaluation-key errors once. For the ordinary circuit it samples
four independent input encryptions. Equal plaintext bits are allowed.
[Triple.shared and Triple.eval_eq](../FormalProof4FHE/TFHE/PBSTripleCircuit.lean)
identify the prepared key used in all three calls to the native word model.
No ciphertext of zero is added. The Stockham table and primitive row laws
are parameters of the proof.

For $y=\mathrm{NAND}(a,b)$ and $z=\mathrm{NAND}(c,d)$ the two results
below concern different events.

* [Triple.child41 and Triple.children40](../FormalProof4FHE/TFHE/PBSTripleStock.lean)
  bound each child's failure at radius $1/44$ by $2^{-41}$ and the union
  by $2^{-40}$. The proof checks each marginal under the same joint draw.
* [Triple.parent40](../FormalProof4FHE/TFHE/PBSThreeNand.lean) bounds
  the probability of $F$ by $2^{-40}$. Here $F$ means both parent inputs
  are within $1/42$ turn of their intended encodings and the parent
  misses that same strict radius. This covers both $\mathrm{NAND}(y,z)$
  and $\mathrm{NAND}(y,y)$.

This is a joint probability over the full primitive draw. No conditioning
on child success or on switch digits is needed. Combining
[Triple.parent_residual](../FormalProof4FHE/TFHE/PBSAdaptiveFinal.lean)
with the all-zero bound below gives

$$
\Pr(F)\le 6815/2^{53}+2^{-630}+2^{-68}<2^{-40}.
$$

Including inherited failures, `Triple.circuit39` bounds the probability
of any used gate missing its radius by $2^{-39}$. `Triple.output39`
gives the same bound for a wrong final decoded bit or a missed final
radius. The $2^{-40}$ budget applies per gate.

#### Adaptive evaluation-key rows

The proof uses the primitive row laws throughout. It does not assume
a distribution for accumulated noise or independence of the chosen
digits from the reused errors. The contributions below are union bounds.

| Event | Probability bound |
|---|---:|
| Secret outside the two weight limits | $2^{-44}$ |
| No unit coefficient in the high secret | $2^{-630}$ |
| Signed switching, gadget projection or energy exception with a nonzero switch digit | $5121/2^{53}$ |
| Blind-rotation row tail with a nonzero digit, valid window and both energy checks passing | $511/2^{52}$ |
| Larger key-switch row tail | $2^{-46}$ |
| Smaller key-switch row tail together with unfavorable signed rounding and a nonzero digit | $2^{-48}$ |

For blind rotation, [Triple.same_path](../FormalProof4FHE/TFHE/PBSAdaptivePath.lean)
matches the actual signed row sum and both digit energies to a reference
execution with the same switched mask and initial rotation. Each fixed
reference costs at most $2^{-52}$ by
[Triple.fixed_tail](../FormalProof4FHE/TFHE/PBSAdaptiveRows.lean).
The strict NAND window contains 511 possible rotation indices.
[Triple.br_bound](../FormalProof4FHE/TFHE/PBSAdaptiveBR.lean) sums
over those choices and averages the original mask tables. The reference
executions exist only in the proof.

For key switching, fix the blind-rotation rows and vary the switching
errors. [Triple.same_parent](../FormalProof4FHE/TFHE/PBSAdaptiveChild.lean)
proves that the two child rotation indices determine the entire
parent query with the other draws fixed. [Triple.ks_adaptive](../FormalProof4FHE/TFHE/PBSAdaptiveKS.lean)
charges for at most $2048^2$ possible pairs. A single threshold would
give a loose bound. Instead, when the absolute signed rounding statistic
is below 51, the switching term is at most $816/65536$ turn. This leaves
an extra $24/4096$ turn for row noise compared with the original
$1200/65536$ allowance. For the other values of the statistic,
[Triple.weighted](../FormalProof4FHE/TFHE/PBSAdaptiveJoint.lean)
uses permutations preserving the parent query to obtain a factor of
$2^{-18}$ on the original row tail. No new row or mask is sampled at
evaluation time.

#### Bounding the all-zero switch digits

[Triple.dormancy](../FormalProof4FHE/TFHE/PBSAdaptiveBudget.lean)
requires every parent switch digit to vanish and at least one of the
signed switching, gadget projection, digit energy or blind-rotation row
checks to fail. [Triple.inactive_zero](../FormalProof4FHE/TFHE/PBSAdaptiveIdle.lean)
proves that the signed key-switch row sum is exactly zero on that branch.
[Triple.inactive_range](../FormalProof4FHE/TFHE/PBSTripleSilent.lean)
restricts all 394 suffix words to $[-2^{17},2^{17})$ modulo $2^{32}$.
For a repeated child, `Triple.repeated_range` restricts the original child
words to intervals around zero and the half turn. [Dormant.inactive_bound](../FormalProof4FHE/TFHE/PBSDormantBound.lean)
bounds the probability of the entire all-zero event by $2^{-68}$.

1. [Extraction](../FormalProof4FHE/TFHE/PBSDormantExtract.lean) puts eight
   coefficients of the sum of the child masks in a small box. At any
   round with a nonzero sum of gadget digit polynomials, permutations of
   the shared ring mask give $1024^8$ separated translations. At most one
   can meet the [enlarged box](../FormalProof4FHE/TFHE/PBSDormantBox.lean),
   even allowing 17 units of numerical error per child.
2. In later rounds with complete digit cancellation the ideal sum is
   unchanged and the actual sum moves by at most 34 units per round.
   [Rewinding](../FormalProof4FHE/TFHE/PBSDormantLast.lean) to the last
   noncancelling round and taking a union over 630 rounds costs at most
   $2^{-70}$.
3. If all rounds cancel, a repeated child cannot have started rotating.
   For two children, a differing angle after the first child starts
   forces a small rotation difference. The [last live round](../FormalProof4FHE/TFHE/PBSDormantRotate.lean)
   bounds this case by another $2^{-70}$.
4. [Original input mask permutations](../FormalProof4FHE/TFHE/PBSDormantAngles.lean)
   bound each of two exceptional events by $2^{-80}$, namely eight initial
   zero angles or eight subsequent angles matching the second child.
   All permutations act on the original samples. The proof needs no
   independence between the two bootstrapped masks.

#### Why the linear history test disappears

[Triple.invariant](../FormalProof4FHE/TFHE/PBSTripleChild.lean) compensates
a translation of the existing switch table by translating the original
left input prefix of each child. The suffix digits stay fixed. A shift
by a multiple of 65536 before narrowing shifts the 16-bit word exactly,
including carries and wraparound. The body follows the secret dot
product. Both switched addresses and both full child outputs stay fixed.
[Triple.uniform_mask](../FormalProof4FHE/TFHE/PBSTriplePair.lean)
therefore only needs a single nonzero parent digit to translate the
parent's mask. That digit may have been used by both children. The
translations are permutations used in the proof and require no runtime
randomness.

Setting `reuse = true` feeds $y$ to both parent inputs.
`Triple.reuse_bound` counts the one child failure once. Separately,
`Child.other = none` models a child receiving the same ciphertext twice.
Its proof uses a prefix shift in multiples of 32768 to account for
doubling. This latter case is covered by the rounding argument only.
The stock four-input sampling theorem does not cover arbitrary sharing
of leaf ciphertexts between the two children.

### Continuing a conventional NAND circuit at arbitrary depth

[Feedback.nand40](../FormalProof4FHE/TFHE/PBSFeedback.lean) starts with
either parent from the three-NAND theorem. Each later NAND takes the
preceding ciphertext unchanged and one independently encrypted input
bit. All gates use the same prepared key. No encryption of zero or
mask refresh is required. With $m=3$ for distinct children or $m=2$
for a repeated child, and $n$ subsequent NANDs, the joint bound is

$$
\Pr[\text{any used gate fails}]
\le (m+1)2^{-41}+2^{-44}+n\cdot2955/2^{54}
\le (m+n)2^{-40}.
$$

The child radius is $1/44$ turn. The parent and all later outputs
have the same strict $1/42$-turn contract, including correct decoding.
`Feedback.nandLinks` takes the subsequent plaintext bits in reverse
execution order. The repeated case ignores the second child's inputs.

[Feedback.reordered](../FormalProof4FHE/TFHE/PBSFeedbackLaw.lean)
rearranges the primitive draw into the first gate's draw and the
additional input samples. Both key tables occur once. `Feedback.start_eq`
recovers the exact starting ciphertext and `Feedback.same_key` identifies
the key in each later NAND. The starting ciphertext may be any function
of the original draw, including its row errors.

[Shared.edge_bound](../FormalProof4FHE/TFHE/PBSFeedbackStep.lean)
and `Feedback.edge41` bound the joint event of an in-budget previous
output and a failing next gate at any fixed depth by
$2^{-44}+2955/2^{54}\le 2^{-41}$ after averaging over key generation.
This allows earlier failures. `Shared.broken_bound` charges the secret
exception only once when combined with `Feedback.risk_bound`. The
proof uses independence of the next input encryption from the earlier
draw. It imposes no independence on intermediate RLWE coefficients.

Repeated use of a child as both operands is certified at the initial
parent. Applying `NAND(x,x)` again at later links would remove the
independent input used in the renewal proof and remains open.

### Two previously bootstrapped operands

[Shared.Circuit.stock_bound](../FormalProof4FHE/TFHE/PBSMergeStock.lean)
covers fixed circuits with arbitrary reuse of earlier wires, including
using one ciphertext for both operands. Gates use the stock parameters
and a single prepared key. **This construction needs one fresh encryption
of torus zero per bootstrap.** The client can supply these ciphertexts
in advance. The proof does not cover applying the original gate directly
to two previous outputs without this extra randomness.

[Shared.mergeGate](../FormalProof4FHE/TFHE/PBSMerge.lean) adds the
zero ciphertext to the left operand word by word modulo $2^{32}$, then
calls the existing evaluator. Torus zero is a zero message before adding
the usual encryption error. A Boolean false encrypts $-1/8$ turn, so
`zeroSample` adds $1/8$ to the body of an encryption of false.
Every zero sample has a fresh uniform full mask and independent primitive
error. It must be independent of the key generation randomness and of all
other inputs and zero samples.

For the proof, move the left operand's message center $m_a$ into the
zero sample. The new left operand is a fresh encryption of $a$. The
other operand is the sum of both original ciphertexts with $m_a$ removed
from the body. Its phase is $m_b+e_x+e_y$ modulo one turn.
`merged_eq` proves word equality through the evaluator. This works even
if the errors have the same sign or the wires coincide. Each wire
contributes at most 102,261,126 units and the sum fits the 204,522,252
unit allowance. No plaintext bits or secret are needed by the evaluator.

| Logical operation | Implementation | Bootstraps | Fresh zeros |
|---|---|---:|---:|
| NAND | NAND after zero addition | 1 | 1 |
| XOR | AND of OR and NAND of the same two wires | 3 | 3 |

Direct XOR can double the sum of the errors, exceeding this allowance.
[Shared.Circuit.xor_truth](../FormalProof4FHE/TFHE/PBSMergeCircuit.lean)
verifies the Boolean identity for the three-instruction sequence.
`execute` uses a list with the final instruction first. Register 0 holds
the newest result and each push increments all previous register
numbers. After indexing past the computed results, input indices wrap
modulo the positive input count.

For $K$ independently encrypted inputs and $M$ bootstrap instructions,
the probability of any wrong bit or phase distance reaching $1/42$ turn
on any input or computed wire is bounded by

$$
2^{-44} + K 2^{-80} + M\frac{197\cdot15}{2^{54}}.
$$

The terms cover the sampled secret, [input errors](../FormalProof4FHE/TFHE/PBSMergeInput.lean),
and first failures at the instructions. For each rotation offset the
signed mask, digit energy, row noise and projection bounds contribute
$2,1,8,4$ units of $2^{-54}$ respectively. No independence between
wire failures is assumed. The secret and input terms are paid once.

`joinNand40` and `joinXor40` each cover a complete four-input circuit
under one $2^{-40}$ budget. The first two bootstraps compute NAND of the
two input pairs. The final operation combines those outputs by NAND or
XOR, respectively. These circuits use three and five bootstraps. To
check the local table, use the specialization procedure above with
`FormalProof4FHE.TFHE.PBSMergeStock` and append

```lean
open Gates.Renew.Shared.Circuit
theorem mergeXor (x : Fin 4 → Bool) (rows : RowLaws stock) :
    (distribution rows 4 5).real
      (Set.ofPred (failed coefficients x joinXor)) ≤ 1/2^40 :=
  joinXor40 coefficients rows x
```

### Combine two fresh inputs

```sh
scripts/pbs-check --tfhepp-proof search tfhepp 40 nand rn45 > build/Nand40.lean
scripts/pbs-check tail tfhepp 40 xor rn45 8 2 3 8
```

In `tail`, `search` and `means`, use a gate name in the `INPUT` position
for a two-input `HomGate` with the default positive table. All four bit
pairs are covered. Both input errors are fresh independent draws,
independent also of the error tables. The masks may be fixed arbitrarily.
For two uses of the same ciphertext, see the fixed-input proof below.

| Gate names | Weights | TFHEpp input proxy |
|---|---|---|
| `nand`, `nor`, `and`, `or`, `andny`, `andyn`, `orny`, `oryn` | Each $\pm1$ | $2^{-49}$ |
| `xor`, `xnor` | Both $2$ or both $-2$ | $2^{-47}$ |

[Gate proofs](../FormalProof4FHE/TFHE/PBSGates.lean) cover the input
law, quantization before addition, the signed word sum and the body
offset. The proxy for weights $a,b$ is $(a^2+b^2)\sigma_{\rm BK}^2$.
`Gate.window` checks the sign window at each combined message center,
including wrapped XOR centers. [`wordGate40`](../FormalProof4FHETest/PBSProbability.lean)
gives the result with three gadget levels for all ten operations using
the finite transform with checked coefficients.

### Require the output to be a valid input again

The `8 2 3 8` sign certificate only promises correct decoding. To check
that a PBS restores a smaller error bound, specify `--radius D` for
an integer $D>8$. This uses the circular torus distance, in turns.
For example, for a limit of $1/90$ use

```sh
scripts/pbs-check --radius 90 search tfhepp 40 fresh rn45
scripts/pbs-check --tfhepp-proof --radius 90 search tfhepp 40 fresh rn45 > build/Renewal40.lean
scripts/pbs-check --radius 90 --lut 10 1610612736 0 tail tfhepp 40 0 rn45 4 4 7 4
```

The first command selects `4 4 7 4`. The switching and FFT keys occupy
15,911,296 and 144,506,880 bytes. With that shape, the maximum phase cap
is 30,275 high units per CMUX. The modeled transform uses 28,700.
The largest accepted power-of-two input proxy is $2^{-21}$.

There are two useful interpretations of the proof.

* **A fixed ciphertext.** For the 16-bit low level, `restoredFailureBound`
  takes a TLWE with an arbitrary mask and body whose phase is strictly
  within $1/D$ of the programmed center. Its output ciphertext lies
  strictly within $1/D$ of the correct signed encoding except with
  probability at most $2^{-\mathrm{BITS}}$. The input error may have
  any origin. No extra input error is sampled in this theorem.
* **A bounded deviation and a random input error.** The numeric input
  proxy, `fresh` or a gate's proxy reserves room for additional centered
  noise. `renewalFailureBound` and `finiteRadiusFailureBound` allow this
  noise on top of a fixed deviation of at most $w/D$. Use `0` when there
  is no additional error. `parameterRange` includes the requested reserves.

Here $w=1$ for a lookup or refresh. For a gate with weights $a,b$ use
$w=|a|+|b|$. The [ciphertext proof](../FormalProof4FHE/TFHE/PBSCipher.lean)
uses the componentwise affine operation on the two 32-bit TLWEs.
The two fixed operands may be correlated or identical. Each must already
be within $1/D$ of its own encoding. The full proof covers all four input
bit pairs. For example, the following select `4 4 14 2` and `2 8 15 2`
respectively.

```sh
scripts/pbs-check --radius 180 search tfhepp 40 nand rn45
scripts/pbs-check --radius 210 search tfhepp 40 xor rn45
```

[`Within`](../FormalProof4FHE/TFHE/PBSRenewal.lean) asks for a signed
integer lift $e$ of the phase difference modulo $2^{32}$ satisfying
$|e|/2^{32}<1/D$. `Within.sign` proves the decrypted bit agrees.
[`restored40`](../FormalProof4FHETest/PBSProbability.lean) applies this
contract to the selected refresh parameters and any accepted lookup.
The probability is over the **independent evaluation-key error draws for
this call**. Applying the result to an earlier PBS output requires that
the current errors satisfy this law given the input. A previous output
using the very same noisy key need not meet that condition.

### Several calls and key reuse

[Stock NAND and XOR](#stock-nand-and-xor) may share one sampled key
and the same two independently encrypted inputs. The theorem bounds
both simultaneous outputs. Neither output is used as an operand.

[`PBSBatch`](../FormalProof4FHE/TFHE/PBSBatch.lean) provides two
different guarantees when `--radius` is used with a supported 16-bit
word program. They both bound the probability of **any** output leaving
tolerance by $q/2^{\mathrm{BITS}}$ for $q$ calls.

* `sharedKeyFailureBound` evaluates a fixed batch using a single sample
  of the noisy evaluation keys. Each query may have its own ciphertext,
  table, center and expected bit. The queries must be fixed before
  sampling these errors, and satisfy their window and input bounds.
  The union bound needs no independence between the output events.
* `programFailureBound` allows later operations to read earlier results.
  It uses **independent evaluation-key error tapes at every step**.
  A program writes one register at a time using a Boolean refresh or a
  two-input gate. The allowed sum of absolute weights is 1, 2 or 4 as
  specified by the search input. The setup must preserve the same high
  secret, and every initial register must already be within tolerance.
  The theorem covers every register after every step. The paired
  specification bits follow the Boolean truth tables and take no part
  in the ciphertext calculation. `ValidRegisters.decode` gives strict
  signed decryption of each register.

For a **whole-run** $2^{-40}$ goal with at most 1,024 calls, allocate
$2^{-50}$ to each. For example, with two unit-weight inputs, run

```sh
scripts/pbs-check --tfhepp-proof --radius 115 search tfhepp 50 nand rn45 > build/Program40.lean
```

This selects `2 8 9 3`. The exported `totalBudget40` proves the conversion
for $q\le 1024$. [`program40`](../FormalProof4FHETest/PBSProbability.lean)
proves the combined result for the second experiment. Each step can use
any of the eight gates with unit weights or a refresh. The two weight-2
gates, XOR and XNOR, need a larger input reserve. Fresh evaluation keys
are expensive here. A single set of tables has 127,290,368 switching
bytes and 185,794,560 FFT bytes. These results leave open the case of
feeding outputs back into calls with the same noisy evaluation key.

## Run and export proofs

```text
scripts/pbs-check [--proof | --table-proof | --tfhepp-proof] [--masses FILE] stock-circuit D MODE INPUTS i,j ...
scripts/pbs-check [--proof | --table-proof | --tfhepp-proof] [--masses FILE] stock-chain KIND G [D MODE]
scripts/pbs-check [EXPORT] [--masses FILE] stock GATE
scripts/pbs-check [EXPORT] [--masses FILE] [--lut TABLE CENTER BIT] stock
scripts/pbs-check [EXPORT] [--masses FILE] [--radius D] [--lut TABLE CENTER BIT] tail PROFILE BITS INPUT U [T K L G]
scripts/pbs-check [EXPORT] [--masses FILE] [--radius D] [--lut TABLE CENTER BIT] search PROFILE BITS INPUT U
scripts/pbs-check [EXPORT] [--masses FILE] [--lut TABLE CENTER BIT] means PROFILE BITS INPUT U LOW HIGH [T K L G]
scripts/pbs-check [--certificate | --proof] PROFILE BITS INPUT [T K L G]
```

* `EXPORT` is one of `--certificate`, `--proof`, `--table-proof` or
  `--tfhepp-proof`. The last two require a supported FFT shape and
  accept an optional `--masses FILE` before the other arguments.
* `BITS` is the positive exponent of the budget $2^{-\mathrm{BITS}}$.
  Besides the gate names, `INPUT` accepts `fresh` for the profile's squared level-1 noise scale, `0`
  for zero error, or a positive exponent $m$ for $2^{-m}$. Both numeric
  exponents are limited to 512. The tail tests need a sub-Gaussian proxy.
  A variance estimate alone is insufficient. For a numeric proxy the
  exported example uses a centered normal with that variance, then
  quantizes it. See the finite-law option below for the fresh proxy. `inputFailureBound` accepts other incoming laws.
* `U` is a total phase cap, a pair `KEY,CMUX` of coefficient caps or a
  transform accuracy hypothesis `fftD` or `rnD`. `LOW` and `HIGH` are nonnegative
  integer caps on the absolute conditional means per signed rounding
  term in low and high torus units.
* `T K L G` overrides switching rows, switching base bits, gadget levels
  and gadget base bits together. `8 2 3 8` retains 16 and 24 bits.
  `valid` checks the arithmetic domain. Custom overrides need compatible
  C++ templates. The `search` mode selects all four fields automatically.
* A valid run exits with 0 for acceptance, 1 for rejection or 2 for
  invalid input. Build errors are reported separately. Displayed decimals
  round up. Only exact rationals affect acceptance.

The wrapper `scripts/pbs-check` has Lean's kernel replay every acceptance
using `decide +kernel`. `--certificate` saves the parameter record and
arithmetic proofs using Std. `--proof` builds the dependencies and saves
a specialized theorem about failure, with all hypotheses visible.

```sh
git submodule update --init vendor/VCVio vendor/ArkLib
scripts/check-pbs --cache
scripts/pbs-check --proof tail tfhepp 40 fresh fft44 8 2 4 6 > build/PBS40.lean
scripts/pbs-check --tfhepp-proof --lut 10 1610612736 0 tail tfhepp 40 fresh rn45 8 2 3 8 > build/PBSLookup40.lean
scripts/pbs-check --proof means tfhepp 40 fresh fft44 1 256 > build/PBSStock40.lean
scripts/in-container lake env lean -s 64000 build/PBSLookup40.lean
```

`--tfhepp-proof` invokes the native exporter on the host, then runs
`--table-proof` on its output. The exporter checks the layouts of both
twist and butterfly arrays from SPQLIOS-Intl and emits 2,048 lines in
positive-angle order. Each line gives the real and imaginary coordinates
as signed decimal integers in units of $2^{-107}$. The exported proof
checks the data again using [integer arithmetic](#finite-precision-transform).
This flag takes the **coefficient table** from the local checkout. The
requested profile and decomposition still select the parameters.

For repeated screening, compile the same Lean source once. The native
program prints diagnostics or emits Lean source. Replay that source
to check the claim and inspect `candidate` and the theorem statements.
The compiled checker itself needs neither Python nor Mathlib at runtime. Obtaining the table from TFHEpp requires the native test
dependencies listed [below](#profiles-and-native-checks).

```sh
scripts/in-container lake build pbs-check
scripts/check-pbs-tfhepp --twiddles > build/roots.txt
.lake/build/bin/pbs-check search tfhepp 40 fresh rn45
.lake/build/bin/pbs-check --table-proof search tfhepp 40 fresh rn45 < build/roots.txt > build/Native40.lean
scripts/in-container lake env lean -s 64000 build/Native40.lean
```

`scripts/check-pbs --cache` fetches the relevant Mathlib cache, builds
the targeted modules and executable, compares native and interpreted
outputs, tests acceptance and rejection, replays exported theorems
and rejects unexpected axioms. Omit `--cache` on subsequent runs.

| Exported theorem | Available for | Meaning |
|---|---|---|
| `accepted` | Every certificate or proof | The ordinary arithmetic test passes |
| `outputBound` | `stock GATE` proof | Either a wrong bit or a radius violation for the selected gate, with probability at most $2^{-41}$ |
| `nandXorBound` | `stock nand` or `stock xor` proof | Both calls on the same ciphertexts and keys, with total failure probability at most $2^{-40}$ |
| `radiusAccepted` | `--radius` | Both stricter margins pass |
| `renewalFailureBound` | `--radius` proof | Output deviation under the phase cap and input proxy |
| `finiteRadiusFailureBound` | `--radius` with supported transform | Output deviation for the modeled transform |
| `restoredFailureBound` | Same, 16-bit low level | Output tolerance for arbitrary fixed ciphertexts satisfying the input tolerance |
| `sharedKeyFailureBound` | Same | A fixed batch may share one sampled key |
| `programFailureBound` | Same | Later calls may consume earlier outputs with independent key errors per step |
| `totalBudget40` | Same, at least 40 bits | Maximum count under a whole-run $2^{-40}$ budget |
| `minimumKeys` | `search` | No passing decomposition uses a smaller table in either stage |
| `parameterRange` | `tail` proof | All accepted proxies and backend caps |
| `failureBound` | Every full proof | Probability or fraction bound under the stated model |
| `correctWindow` | `--lut` proof | The table has the required margin |
| `inputFailureBound` | `tail` proof | Any independent input law with the certified proxy |
| `exactFailureBound` | `tail` proof | Specified input law and exact products |
| `idealFailureBound` | `tail` proof | Any causal backend with the phase cap |
| `conditionalFailureBound` | `means` proof | Specified law and additional rounding forecasts |
| `numericFailureBound` | Proof using component caps or a transform | Separate key and CMUX coefficient caps |
| `fftFailureBound` | Proof using `fftD` or `rnD` | Library satisfying `Fourier.Accurate` |
| `stockhamFailureBound` | Supported transform | Library satisfying the local butterfly and dot-product contract |
| `finiteFailureBound` | Supported transform | Finite-exponent transform with coefficients meeting `Stockham.Twiddles` |
| `tableFailureBound` | Either table export | The same program with the supplied, checked coefficients |
| `wordFailureBound` | Table export for a 16-bit profile | Explicit word-level switch, CMUX and signed decryption with those coefficients |
| `samplerFailureBound` | Either table export | Any independent row laws with certified proxies after quantization |
| `sourceFailureBound` | Either table export | Independent torus error words and a separate random source of secrets and masks |
| `finiteLawFailureBound` | Table export with `--masses` | The exact symmetric error laws from the supplied weights |

After selection, `search` exports the same results as `tail`. All
probability results in `means` retain the forecast hypotheses.

### What the example tolerates

For `8 2 3 8`, the exported `parameterRange` proves that all and only
the pairs of nonnegative input proxies and phase caps within the
following limits pass. The first two columns use the fresh input and
`rn45`. The limits in the last column apply simultaneously.

| Stage | Deterministic radius, rounded up | Proxy, rounded up | Limit at 40 bits |
|---|---:|---:|---|
| Address | 0.084976196290 | 0.000026976297 | Input proxy up to about $5.36325\times10^{-7}$ |
| Output | 0.048112124205 | 0.000056326390 | Phase cap up to 330,560 units per CMUX |

```sh
scripts/pbs-check tail tfhepp 40 21 330560 8 2 3 8
```

This passes. Changing `21` to `20`, increasing `330560` by one, or asking
for 41 bits with `fresh rn45` makes the check reject.

For $(8,2,4,6)$ at 40 bits, [`range40`](../FormalProof4FHETest/PBSProbability.lean)
proves the proxy must be between zero and `Tail.inputLimit extraRows 40`
(about $5.36325\times10^{-7}$) and the backend phase cap must be at most
**608,272** units per CMUX. The two limits can be used simultaneously.

```sh
scripts/pbs-check tail tfhepp 40 21 608272 8 2 4 6
```

With the fresh proxy,
fixed widths 2 and 6 and a cap of 1025, `fixedBaseCounts` proves that
the only passing row counts are $(8,4)$ and $(8,5)$. `bothChangesNecessary`
proves that keeping either stock decomposition unchanged prevents passing
that worst-case test.

## What the tail proof checks

Let $H(d)=\lfloor 2^d/2\rfloor$, $b$ be the low word width, $n$ the
low dimension, $c$ the copied prefix length ($n$ for subset switching,
zero for full switching) and $s=1024-c$. The high word width is 32.
[PBSTail](../FormalProof4FHE/TFHE/PBSTail.lean) computes the bounds below
in normalized torus units. With switching settings $(t,k)$, gadget
settings $(l,g)$, backend cap $u$ and input proxy $v_0$, it uses

$$
\begin{aligned}
r_{\rm KS}&=((c+1)H(32-b)+s H(32-tk))/2^{32},\\
r_{\rm addr}&=r_{\rm KS}+((n/2+1)H(b-11)+1/2)/2^b,\\
v_{\rm addr}&=v_0+st\,\sigma_{\rm KS}^2,\\
r_{\rm out}&=n(1025 H(32-lg)+u)/2^{32},\\
v_{\rm out}&=n(2l\cdot1024)(2^{g-1}\sigma_{\rm BK})^2.
\end{aligned}
$$

With `--radius D` the checker adds $w/D$ to $r_{\rm addr}$ and
$1/8-1/D$ to $r_{\rm out}$. Equivalently the available margins
before subtracting rounding are $1/8-w/D$ and $1/D$.
For each stage with radius $r$ and proxy $v$, the checker requires
$0\le r<1/8$, $v>0$ and

$$
2v(\mathrm{BITS}+2)\,\frac{693147181}{10^9}\ \le\ (1/8-r)^2.
$$

[PBSProbability](../FormalProof4FHE/TFHE/PBSProbability.lean) proves the
rational constant bounds $\log 2$ from above. Each of the two signs at
each of the two decisions receives a quarter of the budget. A union bound
combines them without assuming independence between the decisions.

### From random draws to the output bit

[`Setup`](../FormalProof4FHE/TFHE/PBSProgram.lean) fixes a binary low
secret, the high secret suffix with entries of magnitude at most one,
the shared prefix when applicable, and all ciphertext masks. It defines
the input body, the entire switching table, the encryptions of zero for
the bootstrapping key and the accumulator updates on integer words.
[`idealLaw`](../FormalProof4FHE/TFHE/PBSTape.lean) gives the input and
each key error its own independent centered normal coordinate with the
configured scale. [`sampleWord_phase`](../FormalProof4FHE/TFHE/PBSGaussian.lean)
proves the phase identity for the real-arithmetic analogue of `dtot16`
and `dtot32`. Truncation toward zero preserves the sub-Gaussian proxy.

The proof then connects those variables to the two decisions.

1. [Switching](../FormalProof4FHE/TFHE/PBSWordSwitch.lean) uses slot
   $|d|-1$ and the sign of each nonzero digit. The proof numbers rows
   least significant first, reversing the C++ array order.
   [Rounding](../FormalProof4FHE/TFHE/PBSRounding.lean) accounts for the
   copied masks, the body, the signed mask correction in `BRModSwitch`
   and integer division toward zero.
2. [External products](../FormalProof4FHE/TFHE/PBSProduct.lean) include
   both TRLWE components, the gadget diagonal, negacyclic convolution,
   reduction modulo $2^{32}$ and sample extraction. The zero-shift
   branch has all-zero digits. The
   [rotation proof](../FormalProof4FHE/TFHE/PBSRingTrace.lean) follows
   the extracted coefficient backwards, indexing each raw row error
   once with its correct wrap sign.
3. [Causality](../FormalProof4FHE/TFHE/PBSCausality.lean) shows that changing
   a current or later row error cannot change the multiplier of the
   current row. [Conditional sampling](../FormalProof4FHE/TFHE/PBSSampling.lean)
   and the [ideal experiment](../FormalProof4FHE/TFHE/PBSIdeal.lean)
   justify the row law even for adaptively chosen digits.
4. [`Execution`](../FormalProof4FHE/TFHE/PBSExecution.lean) derives the
   phase identities from local updates. [`decodeWord`](../FormalProof4FHE/TFHE/PBSPhase.lean)
   tests strict signed positivity. The table and tail proofs show that
   if both errors have magnitude strictly below $1/8$ then the decrypted
   bit is correct.

[`Native.execute_eq`](../FormalProof4FHE/TFHE/PBSNative.lean) connects
this ring proof to a program with explicit bit vectors on the 16-bit
path. The [switch](../FormalProof4FHE/TFHE/PBSNativeSwitch.lean) uses
unsigned shifts and masks in most-significant-first order. It adds or
subtracts one table entry per nonzero digit modulo $2^{16}$. The
[word identities](../FormalProof4FHE/TFHE/PBSMachineWords.lean) distinguish
a promoted mask carry producing index 2048 from a zero index that skips
the update. The corrected body wraps before shifting. The program
performs CMUX decomposition and accumulator updates modulo $2^{32}$,
reverses and negates the nonconstant mask coefficients at extraction,
and decrypts with a strict signed comparison. This refinement holds for
every error tape, independently of the probability argument.

[`InputLaw`](../FormalProof4FHE/TFHE/PBSRun.lean) allows any distribution
whose quantized phase error satisfies the proxy, independent of the ideal
key errors in `lawWith`. For a different row law, `failureBound` uses `NoiseModel`
and `Execution` or `Lookup`. It requires a centered sub-Gaussian input
and a conditional sub-Gaussian bound on each signed row increment given a
history determining the preceding sum. Proxy $v$ means
$\mathbb E[\exp(tX)]\le\exp(vt^2/2)$ for all real $t$.
[`weightedRow`](../FormalProof4FHE/TFHE/PBSRows.lean) allows predictable
signed weights. For a refresh at the fresh proxy, `freshFailureBound`
accepts a `TableModel` and `runFailureBound` accepts the individual
word equations in [`Run`](../FormalProof4FHE/TFHE/PBSRun.lean). The
caller must establish those hypotheses for its own probability space.

### Error words and random masks

The sampler interface can also be stated entirely in terms of torus
words. [`WordSource`](../FormalProof4FHE/TFHE/PBSWordLaw.lean) takes
one word for the input phase error and one for each candidate switching
entry and ring-row error coefficient. The switching words have width
`lowBits` and the others have width 32. The draws must be jointly
independent with the specified per-coordinate word laws. A gate's input
slot has the law of the combined word after quantizing each operand.

The exported `sourceFailureBound` proves the bound in any probability
space satisfying this contract. The setup may be any function of a
separate finite or countable random variable independent of the error
words. This permits a shared secret prefix and correlated masks. The
setup need not be uniform. `WordSource.joint` proves that these
conditions suffice to recover the full product law of the error words.
`mass_word_law` connects finite signed weights to the probabilities of
their residues, including collisions modulo $2^b$. The theorem assumes
the sampler contract. Using one seeded PRNG to generate all words still
requires a justification for the application.

### Finite symmetric errors

The default theorem uses independent normal draws. For an implementation
with a specified **exact discrete error distribution** the same proof
can instead certify two lists of integer weights. In a product experiment,
`RowLaws.ks` governs errors of switching-table entries and `RowLaws.br`
governs the bootstrapping-key entries. With `fresh`, the input uses a
separate draw from the second law. A two-input gate uses two independent
draws from it. A numeric proxy different from the fresh proxy continues
to use its specified normal input. The masks and secrets remain fixed.

Pass a file containing two lines of space-separated nonnegative decimal
integers. The first is for the low torus and the second for the high
torus. Entry $i$ is the weight $w_i$ of absolute error $i$ word units,
starting at zero. The total $W=\sum_i w_i$ must be positive. Draw
magnitude $i$ with probability $w_i/W$ and choose a fair sign.
For example, `3 2 1` assigns probabilities $1/2$ to zero, $1/6$ to
each of $-1,+1$ and $1/12$ to each of $-2,+2$.

```sh
# Small synthetic test laws for exercising the interface only
printf '3 2 1\n1 2 3 4\n' > build/masses.txt
scripts/pbs-check --tfhepp-proof --masses build/masses.txt search tfhepp 40 fresh rn45 > build/Discrete40.lean
```

The proof embeds both lists. Use `finiteLawFailureBound` for this
experiment. The default normal-law theorem is still in the file.
The example weights are test data. They have no security assessment
and are unrelated to TFHEpp's `std::normal_distribution`. A frequency
histogram from repeated trials cannot justify an exact sampling law.

For a $b$-bit word and scale $\sigma$, set $V=(2^b\sigma)^2$ and let
$R$ be the last index. The [integer checker](../FormalProof4FHE/TFHE/PBSMassCheck.lean)
requires

$$
  \sum_i w_i i^{2j} \le W (2j-1)!! V^j
  \quad (0 \le j \le k), \qquad R^2 \le (2k+1)V .
$$

Here $(-1)!!=1$. [`Mass.moment_bound`](../FormalProof4FHE/TFHE/PBSMass.lean)
extends this inequality to every higher order using the support bound.
Pairing opposite signs cancels odd powers. Comparing the series of
$\cosh$ with that of $\exp$ proves the required moment generating
function bound for every real argument. Failure of this sufficient
test leaves the law uncertified.

### Numerical arithmetic

The three forms of `U` give different ways to bound the backend error.

* A nonnegative integer bounds the absolute **phase** discrepancy per
  CMUX in high-word units of $2^{-32}$, including numerical errors in
  the key rows. For instance, `1025` covers exact key generation and
  one unit of error in each output component.
* `KEY,CMUX` specifies integer bounds $k,c$ on every TRLWE key-generation
  body coefficient and every CMUX output coefficient respectively.
  [`Numerical.bounded`](../FormalProof4FHE/TFHE/PBSBackend.lean) proves
  $u=2l\cdot1024\cdot2^{g-1}k+1025c$. The digit-weighted first term
  matters even if the same routine implements both calls. For extra rows
  at 40 bits and a fresh input, `componentRange40` gives the exact
  alternatives $(k=0,c\le593)$, $(k=1,c\le337)$ or $(k=2,c\le81)$.
* `fftD` or `rnD` for $1\le D\le512$ sets $\epsilon=2^{-D}$ in
  [`Fourier.Accurate`](../FormalProof4FHE/TFHE/PBSFFTBackend.lean).
  It is a deterministic accuracy requirement on the implementation.
  Choosing a floating-point format alone does not establish it.

For $R$ products with input coefficient magnitudes bounded by $A,B$,
the Fourier contract uses $N=1024$ and the full set of odd roots of
unity. Complete a packed transform by conjugation. Each unnormalized
forward transform must have Euclidean error at most $NA\epsilon$ or
$NB\epsilon$. At each frequency the dot product error must be at most
$\epsilon\sum_r|\widehat a_r||\widehat b_r|$ for the **computed** inputs.
The inverse error at each coefficient must be at most $\epsilon/N$
times the sum of magnitudes of the computed spectrum. Conversion to
an integer before modular reduction costs at most $\rho=1$ for `fftD`
and $\rho=1/2$ for `rnD`.

[Fourier inversion and Parseval](../FormalProof4FHE/TFHE/PBSSpectrum.lean)
and the [error proof](../FormalProof4FHE/TFHE/PBSFFT.lean) give the
integer cap $\lfloor RNAB((1+\epsilon)^4-1)+\rho\rfloor$. For key
generation $(R,A)=(1,1)$ and for CMUX $(R,A)=(2l,2^{g-1})$. Both use
$B=2^{31}$ for signed lifts. With extra rows, `fft44` gives `1,129`,
or 394,369 phase units. `fft43` gives `2,257` and rejects.

For the three-level selection, `rn45` gives $(k,c)=(0,192)$ and
$u=196{,}800$. The tighter conversion bound matters. The key-generation
allowance is strictly below one unit before taking the floor, so every
integer key product is exact. Either `fft45` or `rn44` gives a positive
key-generation cap and fails for these same parameters.

### Finite-precision transform

The proof discharges the numerical contract for a particular
[interleaved transform](../FormalProof4FHE/TFHE/PBSInterleaved.lean).
It packs two real halves into 512 complex inputs, applies the twist,
four radix-four passes and a radix-two pass, and handles the inverse
twist with the factor $1/512$. The fused row sum follows mask rows
then body rows, most significant field first.

1. [`Roots.verified`](../FormalProof4FHE/TFHE/PBSTwiddles.lean) proves
   that each supplied complex coefficient is within $4\cdot2^{-53}$
   of its exact root. A [seed proof](../FormalProof4FHE/TFHE/PBSRoots.lean)
   uses nine halvings of a quarter-turn. An integer recurrence and
   grid checks cover the entire table, without relying on library
   implementations of sine and cosine.
2. [Local roundoff](../FormalProof4FHE/TFHE/PBSRoundoff.lean) accounts
   for the complex product, including fused multiply-add and the
   separate accumulation. With unit roundoff $2^{-53}$ the twist and
   butterfly error is bounded by $\delta=2^{-49}$ times the sum of
   input magnitudes. A dot-product step costs at most $2^{-50}$
   times the previous magnitude plus product magnitude, taken together.
   The [propagated bounds](../FormalProof4FHE/TFHE/PBSStockhamError.lean)
   are $(1+2\delta)^5(1+\delta)-1$ and $(1+2^{-50})^R-1$.
3. [Exponent and grid proofs](../FormalProof4FHE/TFHE/PBSFinitePasses.lean)
   cover finite binary64 exponents and gradual underflow. The dyadic
   grids need up to 351 fractional bits for a forward transform, 702
   for a product and 1,062 through the inverse. This fits the subnormal
   grid with 1,074 fractional bits. Overflow is excluded. The proof
   tracks the exceptional near-zero quarter-turn coordinate separately.
4. [`Call.range`](../FormalProof4FHE/TFHE/PBSStockhamBackend.lean) bounds
   the unconverted output by $2^{51}$ in magnitude. For this range the
   [AVX2 conversion proof](../FormalProof4FHE/TFHE/PBSFiniteFFT.lean)
   accounts for adding $3\cdot2^{51}$, subtracting the corresponding
   bit pattern and taking the low 32 bits. It proves the half-unit
   allowance using ties-to-even rounding.

The finite program covers $2l\cdot2^{g-1}\le1023$ with at most 62 rows
for $D\le44$, or at most 31 rows for $D=45$. Outside this range `--proof`
can still produce an explicit `Fourier.Accurate` hypothesis.
`--table-proof` and `--tfhepp-proof` reject unsupported requests.

### Stock parameters without Gaussian accumulated noise

For a single fresh input and the conventional subset switch,
[`Primitive.primitive40`](../FormalProof4FHE/TFHE/PBSPrimitive.lean)
proves **at most $2^{-40}$ probability of an incorrect output bit**.
The theorem applies to the stock $7\times2$ key switch and $3\times6$
gadget, with $n=630$, $N=1024$ and 16-bit and 32-bit tori. It applies to
any accepted lookup window. There is no distributional assumption on the
switched mask, the gadget remainders or the accumulated noise.

```sh
scripts/pbs-check stock
scripts/pbs-check --tfhepp-proof stock > build/Stock40.lean
scripts/in-container lake env lean -s 64000 build/Stock40.lean
```

The first command checks the numerical budget. The second captures the
2,048 coefficient pairs from the local TFHEpp transform, checks their
integer certificates, and replays the exported Lean theorems. The third
replays the file independently. Use `--proof stock` to leave the verified
coefficient table as a parameter. The exported `pinned` record contains
all stock parameter values, including the exact rational error scales.
The `matchesStock` theorem fails if replay uses a different preset.

#### What must be sampled

* **Fix the base setup first.** The high secret shares its first 630
  coefficients with the binary low secret. Each of the 394 remaining
  coefficients is in $\{-1,0,1\}$. Fix the input suffix mask and the
  switching table masks arbitrarily. The fresh prefix and ring mask
  fields of `Setup` are overwritten. `Primitive.mixture40` also permits
  any independent finite or countable distribution of the base setup.
* **Draw fresh masks.** [`MaskSource`](../FormalProof4FHE/TFHE/PBSPrimitiveLaw.lean)
  requires mutually independent uniform 32-bit words for the 630 shared
  input-mask coordinates and the $630\cdot 2\cdot3\cdot1024$ raw
  bootstrapping-key mask coefficients. The entire mask draw must be
  independent of the entire error draw. Lean derives joint uniformity
  from the individual laws and independence.
* **Draw independent errors.** [`WordSource`](../FormalProof4FHE/TFHE/PBSWordLaw.lean)
  specifies the input, every switching candidate and every ring-row
  coefficient, including the exact laws of their torus words.
  `RowLaws` certifies the quantized signed errors $E$ in turns with
  $\mathbb E[\exp(tE)]\le\exp(t^2\sigma^2/2)$ for every real $t$.
  The switching scale is $853272570516939/2^{63}$ and the ring scale is
  $2^{-25}$. The exported fresh-input proof uses the ring law for the
  input. The library also accepts a separate `InputLaw` with the same
  proxy $2^{-50}$.

For its row budget the one-input checker uses nearest conversion and
the generic $2^{-45}$ accuracy proof. It allows zero units for key
generation and 48 units per CMUX component, or $1025\cdot48=49200$
per phase. The rounding proof below and the gate certificate use a
tighter bound proved for the stock transform.

| Exported theorem | Sampling model |
|---|---|
| `failureBound` | Any source satisfying the primitive word laws and independence above |
| `productFailureBound` | The explicit product measure for any certified row laws |
| `idealFailureBound` | The product measure with ideal Gaussian primitive errors, truncated to words |
| `refreshFailureBound` | The same experiment for either Boolean input, with the default lookup window proved |
| `stockFailureBound` | Also samples the binary and ternary secrets, input suffix and switching masks uniformly |
| `booleanFailureBound` | Fully sampled standard refresh for either input bit |
| `finiteLawFailureBound` | With `--masses`, the product measure for the two supplied finite magnitude tables |
| `finiteStockFailureBound` | Also samples the secrets and remaining masks uniformly |

The [fully sampled experiment](../FormalProof4FHE/TFHE/PBSStockExperiment.lean)
draws the secret prefix once and uses it at both levels. Each suffix
secret coefficient is uniform on $\{-1,0,1\}$, each input suffix mask
word is uniform on 32 bits and each of the $394\cdot7\cdot2\cdot630$
switching mask words is uniform on 16 bits. These draws are independent
of each other and of the input prefix mask, ring mask and error draws. In a local
table export, `booleanFailureBound` takes just one Boolean argument.

For example, check a programmed lookup with its expected output and
illustrative exact integer weights for both error laws.

```sh
printf '3 2 1\n1 2 3 4\n' > build/example-masses.txt
scripts/pbs-check --tfhepp-proof --masses build/example-masses.txt \
  --lut 10 1610612736 0 stock > build/StockFinite40.lean
```

With the table, window and mass inputs fixed, `finiteStockFailureBound`
has no parameters or sampler hypotheses. The illustrative weights
specify a mathematical distribution. They give no information about
the law of a particular C++ random number generator. See
[finite symmetric errors](#finite-symmetric-errors) for the format and
even-moment test. With `--lut` the certificate discharges the supplied
window instead of exporting the default refresh specialization.

**Scope.** The bound is over the fresh masks and errors of a single
invocation, including generation of the bootstrapping key. It does not
bound the risk conditional on a particular bootstrapping key or after
adaptive key reuse. The native comparison tests below exercise TFHEpp's
word arithmetic. They cannot show that a seeded PRNG and
`std::normal_distribution<double>` realize these independent laws, or
that a compiled binary refines every operation of `Native.execute`.

#### How the rounding tails are derived

1. [Shared prefix](../FormalProof4FHE/TFHE/PBSFreshMask.lean).
   Adding $2^{16}b_i$ to a prefix mask word before switching adds
   $b_i$ modulo 32 to the discarded field after switching. This works
   for every vector $b$, including wraparound. The discarded fields
   are therefore jointly uniform. The mean absolute residual is 8.
   A finite exponential bound gives probability at most $2^{-43}$ that
   their sum exceeds 8,192. The one-input certificate reserves $2^{-41}$
   for this event.
2. [Fresh ring block](../FormalProof4FHE/TFHE/PBSMaskImage.lean).
   Fix the entire error tape, address and previous accumulator. If a
   digit polynomial $d$ is nonzero, at least one coefficient has
   magnitude between 1 and 32. In the ring
   $(\mathbb Z/2^{32}\mathbb Z)[X]/(X^{1024}+1)$, the image of
   multiplication by $d$ contains all multiples of 64. For
   $r\not\equiv0\bmod 2048$ the image of $X^r-1$ contains all multiples
   of 2. Lean proves both facts by ordering rotation-stable additive
   subgroups using the operator $1-X$. Thus the exact next mask
   difference can be translated by any vector of multiples of 128 via
   a permutation of one fresh row. This argument does not require the
   digit polynomial to be invertible.
3. [Rounding grid](../FormalProof4FHE/TFHE/PBSMaskGrid.lean).
   The [finite FFT analysis](../FormalProof4FHE/TFHE/PBSRoundoff.lean)
   tracks two successive rounds with $u(1+u)+u$, where $u=2^{-53}$.
   With the checked $4u$ coefficient errors, the radix stages satisfy
   $\delta=33/2^{55}$. The full transform error bound
   $(1+2\delta)^5(1+\delta)-1$ also covers the six-row dot product.
   [`stock_caps`](../FormalProof4FHE/TFHE/PBSStock.lean) gives at most
   17 units of CMUX component error. A signed difference can move by
   $2\cdot17=34$ units. Once a low mask digit is nonzero
   modulo four, multiplication by its polynomial reaches every multiple
   of four. Including the rotation difference gives spacing eight and
   2,048 grid cells per 14-bit rounding period. At tilt 16,384 per turn,
   an upper bound on the signed score in cell $k$ is
   $77/262144+(k-1024)/32768$. Bounding $\exp(x)$ by
   $1+x+(73/144)x^2$ for $|x|\le 1/32$ on this centered grid yields
   an exponential moment at most $\exp(444/10^6)$ per nonzero term.
   The perturbations can depend on the mask draw.
4. [First live update](../FormalProof4FHE/TFHE/PBSFreshBlock.lean).
   When every digit is zero, the local FFT bound with zero left
   magnitude gives zero error after integer conversion. The accumulator
   stays unchanged. The first live update may supply only the coarser
   128-unit spacing. Rounding each requested translation to the nearest
   multiple of 128 adds at most 64 units, costing at most $1/2$ in the
   exponent across all 1,024 coordinates, once.
5. [Full tape](../FormalProof4FHE/TFHE/PBSMaskTape.lean).
   After the first live update discard a path if a nontrivial rotation
   has all low mask digits divisible by four. Translating each coordinate
   by either zero or 32,768 leaves at most one such translation vector,
   even with the 34-unit perturbations. The probability is bounded by
   $630^2\,2^{-80}\le 2^{-54}$ over the full tape. On retained paths
   the induction bounds the partial exponential moment multiplied by a
   test of the next state. A trivial rotation carries the test forward.
   This accounts for dependence between successive decompositions.
6. [Extracted coefficient](../FormalProof4FHE/TFHE/PBSMaskProjection.lean).
   Reindex the mask terms with the actual negacyclic signs and selectors.
   With $C=LH\cdot444/10^6$, the total exponent is at most $C+1/2$.
   At threshold $C+32$ in tilted units, each sign costs at most $2^{-45}$
   on retained paths because $45\log 2+1/2<32$. Charging discarded
   paths for each sign gives a two-sided bound of $2^{-43}$. The body adds at most $8192L/2^{32}$ turns. Even for
   $L=630$, $H=1024$, the total
   $(C+32)/16384+8192L/2^{32}$ is below $1/10$, the allowance used
   by the one-input stock certificate. [Stock gates](#stock-nand-and-xor)
   use the smaller bound directly.

The [row bound](../FormalProof4FHE/TFHE/PBSProjected.lean) fixes the masks
and averages over the errors. The projection bound fixes the errors and
averages over the masks. The product law permits both orders. The final
union bound does not require the four events to be independent.

| Failure budget for one PBS | Upper bound |
|---|---:|
| Exceptional switched mask | $2^{-41}$ |
| Signed gadget rounding on the extracted path | $2^{-42}$ |
| Input and switching errors | $2^{-43}$ |
| Bootstrapping-key row errors | $2^{-43}$ |
| **Total** | **$2^{-40}$** |

#### Alternative setup models

`scripts/pbs-check --proof stock-moments` retains
[`Projected.stock40`](../FormalProof4FHE/TFHE/PBSStock.lean) for setups
where fresh uniform masks are unavailable. This separate route requires
the following hypotheses. `Primitive.primitive40` uses neither rounding law.

1. **Input and evaluation keys.** The fresh input error and all table
   error words are mutually independent. The input and ring errors use
   the same law. The 16-bit switching and 32-bit ring laws must come from
   quantized errors with MGF bounded by $\exp(t^2\sigma^2/2)$ for every
   real $t$, with $\sigma=853272570516939/2^{63}$ and $2^{-25}$ respectively,
   in turns. `RowLaws` accepts certified discrete laws. No Gaussian draws
   are required. `WordSource` states the exact marginal word laws.
2. **Setup.** A separate finite or countable random source supplies the
   secrets and masks independently of those error words. The binary
   prefix is shared and the suffix coefficients have magnitude at most
   one. Other dependencies within the setup are allowed subject to the
   next two hypotheses.
3. **Low mask.** The 630 absolute residuals after switching to level 0
   and rounding the mask to the rotation grid are mutually independent,
   measurable and have means at most 8 low units. Each is at most 16.
   Independent uniform five-bit fields suffice. The proof charges
   $2^{-41}$ for their sum exceeding 8,192. It proves that changing the
   message or error tape leaves this mask unchanged.
4. **Projected gadget rounding.** For each CMUX let $Z_i$ be the whole
   signed rounding contribution in turns to the selected coefficient,
   including the selector, mask and body, before adding the row noise
   and FFT error. Skipped steps contribute zero. Define
   $W_i=\exp(510\sum_{j<i}|Z_j|)$. The measurable $Z_i$ must satisfy
   $\mathbb E[W_i Z_i^2]\le q_i\mathbb E[W_i]$ for deterministic
   $q_i\ge0$ with $\sum_i q_i\le 630\cdot1156/2^{38}$ squared turns. This is
   a joint condition over setup and error draws. It allows dependence
   between coefficients, CMUX steps and row errors.
   `Moments.ofConditional` proves it suffices to bound the conditional
   second moment by $q_i$ given a history revealing the prior absolute
   total. Ordinary unconditional variances alone do not suffice.

These specific moment and mask conditions need separate justification
when using this alternative with another setup distribution. The stock
proof from primitive draws bounds the signed total directly.

[The concentration proof](../FormalProof4FHE/TFHE/PBSProjected.lean)
uses $|Z_i|\le1025\cdot8192/2^{32}\le1/510$. On that range Lean proves

$$
e^{510|z|}\le1+1/72+4941900z^2.
$$

Multiplication by $W_i$ and integration give a recurrence for the
exponential moment of the absolute total. Markov's inequality then gives
$\Pr[|\sum_i Z_i|\ge1/10]\le2^{-42}$. The two row tails cost
$2^{-43}$ each. Adding the exceptional mask probability gives
$2^{-41}+2^{-42}+2\cdot2^{-43}=2^{-40}$. All comparisons are proved
in Lean. The proof needs no mean forecast per coefficient.

**Fixed setup.** `Projected.fixed41` gives $2^{-41}$ when the specific
switched mask passes and the moment condition holds for that fixed
setup under the product error law. To check the mask, put its 630
unsigned decimal 16-bit words in a whitespace-separated file, omitting
the body, and run `scripts/pbs-check stock-mask FILE`. This verifies
only the deterministic mask bound. `--certificate stock-mask FILE`
embeds those words in the exported theorem.

The C++ fixture reports the mask sum, absolute projection sum and sum of
squares, and signed mask and body sums for one deterministic stock trace.
These diagnostics check units and the execution path. A trace cannot establish the weighted inequality.

#### Deriving the projection bound from pairs of mask coefficients

[PBSPairs](../FormalProof4FHE/TFHE/PBSPairs.lean) gives two sufficient
conditions for the fourth hypothesis above. These alternatives do not
change the sampler, mask or lookup requirements.

Write $Z_i=B_i+M_i$ for the signed body term and the sum of the 1,024
signed mask terms $X_{ij}$ in step $i$. These are the actual terms of
`RingSteps.data`, with the selector and the negacyclic signs included.
Their absolute values are bounded by $R=8192/2^{32}=2^{-19}$ since the
stock gadget discards 14 bits. The body can depend arbitrarily on the
mask. Lean bounds the cross term with the body using

$$
(B_i+M_i)^2\le 33B_i^2 + (33/32)M_i^2.
$$

**Option 1.** For distinct $j,k$, `PairLaw` requires measurable fields and

$$
\mathbb E[W_i X_{ij}X_{ik}]\le 2^{-52}\mathbb E[W_i].
$$

This is a one-sided bound on raw products, including any bias. The proof
charges $1024R^2$ for the diagonal terms and at most
$1024^2 R^2/16384=64R^2$ for the remaining terms. Including the body
costs at most $(33+1088\cdot33/32)R^2=1155R^2$ per step.
`PairLaw.moments` therefore supplies the required budget, with a spare
$R^2$ per step. The original aggregate condition can still be used when
individual positive cross terms cancel against negative ones.

**Option 2.** The exported `pairedFailureBound` applies to measurable
setup seeds and error word draws. In the first CMUX the mask difference
vanishes because the initial accumulator encrypts the table trivially.
For every subsequent step and distinct ordered pair, supply a
measure-preserving bijection on sample outcomes. It must preserve the
previous absolute total and $X_{ik}$. It must either negate $X_{ij}$
or preserve its signed multiplier while mapping the stored coefficient
$x$ to $y$ with $x+y+1\equiv0\pmod{16384}$. The map may differ for
each pair. Inactive terms can stay fixed.

The two ties-up residuals then sum to $-1$ in the reflected case.
Consequently the paired average of products is at most
$R/(2\cdot 2^{32})=2^{-52}$. Lean proves this implication including
the half-step tie and wraparound. A symmetry of a marginal low field
alone does not establish the required joint symmetry. **Neither the
pair bound nor the pairing is established here for TFHEpp's sampler.**
The native trace checks the signed decomposition, first mask and
deterministic inequalities only.

### Additional obligations for stock parameters

[PBSConditional](../FormalProof4FHE/TFHE/PBSConditional.lean) proves
`soundMeanWords` together with `PBSPhase`. For low mask residual $r_i$,
the signed term in low units is $(s_i-1/2)r_i$ for binary key bit $s_i$.
For the output, each term is one gadget rounding residual times a signed
weight of magnitude at most one. `MeanModel` requires a reveal order
within each family and a conditional expectation for each term whose
absolute value is bounded by its cap. The history must determine the
previous centered sum and the forecast. An unconditional mean or an
empirical average does not establish this hypothesis.

The checker charges the full possible drift from the caps and uses
Hoeffding's bound for the centered fluctuations. It splits each remaining
margin and stage budget equally between the row noise and rounding.
There is no independence assumption between those groups. The example
caps 1 and 256 remain to be proved for TFHEpp. Raising them to 4 and 256,
or 1 and 1024, makes the example reject.

## Profiles and native checks

* `tfhepp` follows `include/params/128bit.hpp` at TFHEpp revision
  `8861f357fa66c2bc557a6397b97581e2f6605a38`. Use the conventional
  binary path with `USE_BLOCK_BINARY=OFF`, `USE_KEY_BUNDLE=OFF` and
  `USE_LVL1_SIGMA256=OFF`. This checkout enables block-binary parameters
  by default in CMake. `EvalIdentityKeySwitch<lvl10param>` selects subset
  switching for the stock type. A new C++ type derived from `lvl10param`
  takes the full-switch fallback in this dispatcher. The native tests call
  `SubsetIdentityKeySwitch` explicitly for the overrides. Integration must
  preserve that choice and the shared key prefix.
  The first 630 high secret coefficients equal the low binary secret and the
  remaining 394 use a ternary secret. The low torus has 16 bits.
* `tfhepp-full` uses the same constants with hypothetical full switching.
* `python128` mirrors `python/noiseestimation/params/λ128bit.py` with
  dimension 636, a 32-bit low torus and full switching. All profiles use
  the exact rational values of the binary64 noise constants.

All profiles assume one lane, rank one, $N=1024$, rotation modulus 2048,
equal mask and body gadget settings and trivial auxiliary decomposition.
To check the templates, run `scripts/check-pbs-tfhepp` with TFHEpp next
to Parameter-Selection, or pass the TFHEpp directory as the argument.
It requires the BLAKE3, cereal and SPQLIOS-Intl sources, a C++20 compiler
and a compatible x86 host with AVX2 and FMA. It builds in a temporary
directory with a deterministic public test seed. It checks torus
conversions, every 16-bit word in a single-mask rounding fixture, all 2048 indices for two tables,
signed decryption boundaries, sampled switch and address identities,
identity rotations, 32 refreshes, four programmed bootstraps and
40 two-input gate cases per configuration. For `4 4 7 4` it exercises both
extreme input deviations inside the $1/90$ radius at all four lookup
centers and checks the output radius. For `2 8 9 3` it repeatedly applies
NAND with identical operands for three steps, regenerating the keys
for each step and checking the $1/115$ radius. For the stock type it also
checks the mask, body and total energy limits on a rotation trace, the
$1/44$ radius for the same operand pair across gates, the
signed input phase, word equality against TFHEpp's public gate functions,
all 32 translations in each prefix position for every gate, a nontrivial
zero-digit rotation and the 34-unit mask difference bound against
schoolbook convolution. It compares sampled forward transforms, dot
products, inverse transforms and conversion against an independent
long-double DFT using the tighter stage tolerance $33/2^{55}$. A full rotation checks the selected path, digit-weighted
row errors, FFT discrepancies against schoolbook arithmetic, phase
allowances and the extracted word. It also compares a scalar replay of each sampled butterfly
pass and dot-product accumulation with the native packed outputs. The converter
is exercised at exact half ties and the endpoints $\pm 2^{51}$ using
constant spectra. These tests can detect implementation drift. They
cannot establish a $2^{-40}$ tail or a uniform FFT bound.

### Using the selected C++ types

[`interop/tfhepp/PBS40.hpp`](../interop/tfhepp/PBS40.hpp) defines
`TFHEpp::pbs40::High`, `KS` and `BR` and an `evaluate` adapter for
`8 2 3 8`. It leaves the TFHEpp checkout unchanged. Use the conventional
parameters above, `USE_OPTIMAL_DECOMPOSITION=OFF`, SPQLIOS-Intl,
interleaved layout, the AVX2/FMA branch, round-to-nearest ties-to-even
and gradual underflow. Fast math and the `USE_AVX512` truncating
conversion branch are outside this proof.

With `low` and `high` generated as in the
[native test](../FormalProof4FHETest/PBSCheck.cpp), the first 630
entries of `high` must equal `low`. Allocate the keys on the heap.
The input `in` and output `out` have type `TLWE<pbs40::High>`.

```cpp
using namespace TFHEpp;
auto switching = std::make_unique<SubsetKeySwitchingKey<pbs40::KS>>();
auto rotation = std::make_unique<BootstrappingKeyFFT<pbs40::BR>>();
subikskgen<pbs40::KS>(*switching, high);
bkfftgen<pbs40::BR>(*rotation, low, high);
auto table = μpolygen<pbs40::High, pbs40::High::μ>();
pbs40::evaluate(out, in, *switching, *rotation, table);
```

Replace the positive table with a validated polynomial to program a
lookup. For the `4 4 7 4` configuration, use `Refresh`, `RefreshKS`,
`RefreshBR` and `renew` in place of `High`, `KS`, `BR` and `evaluate`.
The integration test exercises the adapter at the four centers
of `--lut 10`. Its public deterministic test seed is unsuitable for
real keys.

## Gaussian variance checker

Use `normal` to check the conventional Python model. For example, from
the Lean project root, run

```sh
scripts/pbs-check normal tfhepp 40 fresh
scripts/pbs-check --proof normal tfhepp 40 fresh > Normal40.lean
scripts/pbs-check normal --calls 32 tfhepp 40 12
scripts/pbs-check --proof --lut 10 1610612736 0 normal tfhepp-full 40 13
```

The stock TFHEpp subset parameters `7 2 3 6` pass for one fresh input
under the assumptions below. The third example intentionally fails.
With input variance $2^{-12}$ the stock parameters pass for one call,
but the union bound for 32 calls exceeds $2^{-40}$. A rejection means
the checker could not certify the requested bound.

### Inputs and assumptions

The syntax is `normal [--calls N] [--fft-variance NUM DEN] [--bias A B] profile bits input [T K L G]`.
Give options in this order. The input is `fresh`, a gate name, zero for
no input error, or a positive integer $m$ for variance $2^{-m}$.
A gate uses the variance of its weighted sum of independent fresh inputs.
Use `--lut` before `normal` for a custom Boolean table with a fixed center.

[The executable](../FormalProof4FHE/TFHE/PBSNormalCheck.lean) uses
variances in squared turns. With $n$ blind rotation steps it computes

* $V_a = V_{in} + V_{IKS} + (1+n/4)/(12\cdot2048^2)$ for the address,
* $V_o = n V_{CMUX} + V_{FFT}$ for the extracted coefficient,
* $r_a=1/8-A/2^{32}$ and $r_o=1/8-B/2^{32}$ for the margins.

The bias allowances are nonnegative integer magnitudes in 32-bit phase
units, both zero by default. Supply any extra FFT variance for the whole
rotation as a normalized fraction `NUM DEN`, default zero. The Gaussian
threshold model follows [ePrint 2022/704](https://opencryptology.org/2022/704).
The paper's empirical FFT fit for a 64-bit modulus is omitted here.
The user must justify the FFT contribution and any unmodeled bias for
the actual backend.

The [proof](../FormalProof4FHE/TFHE/PBSNormal.lean) connects these sums
to the [reference moments](#legacy-second-moments). They use uncorrelated
sums, factorization of product moments, uniform discarded fields, a
continuous address approximation and a ternary ring projection. Subset
switching adds the direct narrowing term for the 630 shared masks.
See below for the differences from discrete rounding and shared keys.

**The statistical assumption is essential.** For each stage, `Envelope`
requires the probability that the absolute phase error reaches $1/8$
to be at most the two-sided centered Gaussian tail at the corresponding
margin and modeled variance. `Envelope.of_normal` proves this for an error
dominated in magnitude by a centered Gaussian plus the bias allowance.
Matching moments alone cannot establish this assumption. In particular,
the proof does not establish these tail inequalities for TFHEpp's discrete
errors, correlated key reuse or actual FFT implementation.

### What Lean verifies

`Normal.Run` relates the two errors to the rotation index and output
word modulo one turn. `Run.ofLookup` obtains those identities from the
existing execution model. The generated `failureBound` applies the
checked table window and decoding rule. `batchFailureBound` covers any
wrong result across `--calls N` calls (default one), allowing different
tables and centers. Each call needs both marginal bounds on the same
probability space. The union bound requires no independence between
calls or between stages.

For $x=r^2/V>0$, Lean integrates a tangent bound on the Gaussian density
to prove that the squared two-sided tail is at most $2/(\pi x e^x)$.
Python evaluates the tail with `erfcx`. Lean checks a rational upper
bound using a lower bound on $\pi$ and on $e^x$. A proposed tail cap is
checked by squaring and comparing exact rationals. The final test is
$N(q_a+q_o)\le 2^{-\mathrm{bits}}$. The caps are rounded up with
`bits + floor(log2 N) + 48` fractional bits, so very small tails can
print the same cap. They are upper bounds, not point estimates.
`--certificate` exports the arithmetic checks. Use `--proof` to include
the probability theorems and their hypotheses.

## Legacy second moments

The no-mode command runs [PBSCheck](../FormalProof4FHE/TFHE/PBSCheck.lean).

```sh
scripts/pbs-check tfhepp 9 30
scripts/pbs-check python128 7 30 4 3 2 8
```

For a finite list of equally weighted traces satisfying `Model`, `sound`
bounds the fraction with address or final coefficient error of magnitude
at least $1/8$. It assumes bounds on the incoming second moment and the
increments during switching, address rounding and each CMUX. A second
moment bound charges 64 times the squared error at each threshold.
This is too loose for the main $2^{-40}$ target.

The Python references are `iksnoisecalc` and `brnoisecalc` from
`keyvariation.py` and `address_variance` from `clpx.py`, normalized by
the respective squared moduli. The [regression tests](../FormalProof4FHETest/PBSCheck.lean)
pin representative values. The checker prints both the reference
estimates and the allowances it actually uses. To compare the installed
Lean executable directly with the Python sources, run the optional test

```sh
scripts/check-pbs-python
```

This needs Python with NumPy and SciPy, after building `pbs-check`.
The test checks three profiles and eight decompositions for each. The
two full-switch comparisons use `params/λ128bit.py` and `params/clpx.py`.
For the TFHEpp subset switch, the test charges Python's `iksnoisecalc`
for the 394 suffix coordinates and the one body. It adds direct narrowing
for the 630 shared binary masks. The test checks displayed values to
their rounding precision. The proofs use exact rational expressions.

[PBSMoments](../FormalProof4FHE/TFHE/PBSMoments.lean) proves the rules
for uncorrelated sums and products with factorizable first and second
moments over equally weighted finite spaces. It derives the mean and
variance of a uniform signed field. `rounding_moment` and `digit_moment`
connect the integer operations to that distribution, including full precision. Specializing
those rules gives the conventional formulas and the following corrections.

* For subset switching, independent uniform discarded fields give a net
  mean of $-157/2^{32}$ from the body and the 630 shared masks. The
  subset `iks` expression charges the second moment of each shared mask
  term, exceeding the centered variance by $630/(16\cdot2^{64})$ in
  total. `iksMSE` adds the square of the net mean. The full-width Python
  profile has zero narrowing bias.
* The Python address formula uses a centered continuous approximation.
  With independent discrete ties-up residuals, the second moment for the
  16-bit profile increases by $317/(12\cdot 2^{32})$ before the integer
  correction. `addressMSE` also charges the remaining half-unit from
  integer division. Young's inequality allows that remainder to depend
  on the mask terms.
* The Python CMUX formula models ternary coefficients throughout.
  `cmuxMSE` includes the squared mean for a full switch. In subset mode,
  the allowance includes the maximum binary-prefix bias over fixed
  negacyclic signs and bounds the selected projection by its entire
  second moment. This allows correlation between the selector and
  projection. The row contribution still needs a bound on its mixed
  moment with the selected projection.

The [moment tests](../FormalProof4FHETest/PBSMoments.lean) check these
differences exactly. For real executions, the model still needs justification
of the field distributions, cross terms with the preceding accumulator,
shared keys and numerical errors. A successful second-moment check does
not imply the conditional sub-Gaussian assumptions used in the tail modes.
