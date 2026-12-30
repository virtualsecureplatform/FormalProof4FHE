# Proof status

The target remains [the original fresh GSW game](GSWOneCircular.md#game)
with the same-key public rows. Under binary-secret LWE at the native
dimension, `Digits.BinarySearch.circular_iff` equates circular security
with hardness of returning a complete nonzero binary
kernel vector of a [public matrix](GSWOneCircular.md#a-public-binary-matrix).
The matrix is structured and the solver sees all same-key GSW controls.
`Digits.BinarySearch.oneWay_iff` gives the equivalence to whole-secret
one-wayness unconditionally. [BinaryDensity.separation](GSWOneCircular.md#why-uniform-replacement-fails-at-these-dimensions)
shows that a uniform matrix of the same shape has a nonzero binary
solution with probability at most 2⁻ᵏ, while the planted matrix has
one with overwhelming probability. Security from binary LWE alone
remains open.

[Reusing a generated key for arbitrary NAND circuits](GSWOneCircular.md#reusing-a-generated-key-for-arbitrary-nand-circuits)
proves probability-one correctness for the operational sampler
and public evaluator, eventually in k. One generated key works on
all circuits and inputs at once. For the full stored key,
`Operational.native_family` and `Operational.interval_family` give
security through degrees 12 and 14 under `Hard dimension`.
`Operational.cubic_family` gives degree 13 under `Hard cubic`.
[`IntervalFifteen.family`](GSWOneCircular.md#reusable-security-through-degree-fifteen)
gives degree 15 for the interval law under the separate assumption
`OuterLWE.Secure FreeSet.index FreeSet.aux`. In that setting
[`SecretFilter.one_iff`](GSWOneCircular.md#one-high-response-in-the-genuine-interval-key)
reduces all degrees to a single public change on a genuine key.
The all-degrees security statement remains open.

[Full key security with polynomial lists of local tests](GSWOneCircular.md#full-key-security-with-polynomial-lists-of-local-tests)
allows every fixed multiple of the
key length subject to the local circuit condition.

[Local choices of circuits on the second control block](GSWOneCircular.md#local-choices-of-circuits-on-the-second-control-block)
combines local agreement on one set
of positions with insensitivity on a second set.

[Circuits for the two translated evaluations](GSWOneCircular.md#circuits-for-the-two-translated-evaluations)
counts the extra gates for the
translated pairs on stored bits.

[Conditional binary LWE outside the internal product columns](GSWOneCircular.md#conditional-binary-lwe-outside-the-internal-product-columns)
charges probe estimates only on
internal products of a free block.

[Mask probes with a common error draw](GSWOneCircular.md#mask-probes-with-a-common-error-draw)
shares one draw of every fresh
error between both evaluations of the product.

[Changing selected high digits of the responses](GSWOneCircular.md#changing-selected-high-digits-of-the-responses)
bounds a change only above the
specified levels and preserves the other responses.

[Linear total size with an unrestricted first stage](GSWOneCircular.md#linear-total-size-with-an-unrestricted-first-stage)
combines shared exterior processing and
the full stored input in the native randomized circuit game.

[Arbitrary shared gates on exterior masks and responses](GSWOneCircular.md#arbitrary-shared-gates-on-exterior-masks-and-responses)
tracks the remaining mask positions
through a read-once expansion of the final stage.

[A tradeoff between unrestricted rows and state size](GSWOneCircular.md#a-tradeoff-between-unrestricted-rows-and-state-size)
derives an explicit row count for a
chosen bit budget at the terminal computation.

[Conditioning on adaptively selected exterior masks](GSWOneCircular.md#conditioning-on-adaptively-selected-exterior-masks)
allows fresh row choices at each stage
without paying for the number of branches.

[Scanning the entire stored input with reusable state](GSWOneCircular.md#scanning-the-entire-stored-input-with-reusable-state)
proves unconditional security at bounded
visit count for an oblivious read schedule.

[Reusable full keys with growing state spaces](GSWOneCircular.md#reusable-full-keys-with-growing-state-spaces)
allows the state space and tree to vary
with the key parameters and random coins.

[Growing the number of bits between subformulas](GSWOneCircular.md#growing-the-number-of-bits-between-subformulas)
bounds the accumulated state cost through
the square roots in the recursive estimate.

[An observer that needs every bit in the key](GSWOneCircular.md#an-observer-that-needs-every-bit-in-the-key)
exhibits an observer in the linear-size
class that requires the complete encoded key.

[Shared circuits near the minimum size for their support](GSWOneCircular.md#shared-circuits-near-the-minimum-size-for-their-support)
permits all inputs and shared gates when
the number of excess gates is small.

[Absorbing the gate surplus in the probe bound](GSWOneCircular.md#absorbing-the-gate-surplus-in-the-probe-bound)
uses a larger probe set to absorb any
fixed cubic additive gate cost.

[Reading the stored GSW wires in each formula branch](GSWOneCircular.md#reading-the-stored-gsw-wires-in-each-formula-branch)
connects the circuit expansion to the
mask formula security estimate.

[Expanding arbitrary shared circuits by their input support](GSWOneCircular.md#expanding-arbitrary-shared-circuits-by-their-input-support)
counts the expansion depth using gates
and distinct input signals through circuit composition.

[Eliminating shared labels in a Boolean formula](GSWOneCircular.md#eliminating-shared-labels-in-a-boolean-formula)
keeps the same distinct input set in
every branch of a pointwise expansion.

[Reusable GSW security for arbitrary depth mask formulas](GSWOneCircular.md#reusable-gsw-security-for-arbitrary-depth-mask-formulas)
combines full access on formula inputs
with reusable correctness of the fresh key.

[Negligible error at the existing fresh parameters](GSWOneCircular.md#negligible-error-at-the-existing-fresh-parameters)
handles each fixed finite alphabet at
the original dimension and noise-independent width.

[Full transcript comparison for repeated-read formulas](GSWOneCircular.md#full-transcript-comparison-for-repeated-read-formulas)
controls the number of cuts and the
alphabet growth at each step.

[Shrinking on a common set of mask probes](GSWOneCircular.md#shrinking-on-a-common-set-of-mask-probes)
charges only active cuts and propagates
per-bit read bounds to the smaller tests.

[Composing mask coefficient bounds through a cut](GSWOneCircular.md#composing-mask-coefficient-bounds-through-a-cut)
allows shared probe positions on both
sides of a formula cut.

[Mask formulas with arbitrary response access](GSWOneCircular.md#mask-formulas-with-arbitrary-response-access)
pairs translated evaluations at fixed mask
multiplicity and expands a cut at its output.

[Balancing formula cuts by mask reads](GSWOneCircular.md#balancing-formula-cuts-by-mask-reads)
tracks repeated occurrences through a
cut of an arbitrary binary tree.

[From mask probes to full transcripts](GSWOneCircular.md#from-mask-probes-to-full-transcripts)
propagates bounds at each bit level to
all response coordinates without an independence assumption.

[Bounding Walsh coefficients by products of smaller tests](GSWOneCircular.md#bounding-walsh-coefficients-by-products-of-smaller-tests)
charges the diagonal once per subcube and
reduces the off-diagonal terms to products of translates.

[Walsh signs for response translations](GSWOneCircular.md#walsh-signs-for-response-translations)
relates mask correlations to the response
distribution for any secret-dependent offset.

[Linear work and one public LWE response](GSWOneCircular.md#linear-work-and-one-public-lwe-response)
proves an exact comparison criterion for the
linear-size target while retaining all same-key controls.

[Moving a response to the first public row at linear cost](GSWOneCircular.md#moving-a-response-to-the-first-public-row-at-linear-cost)
uses one fixed permutation and translation
for the entire circuit.

[Linear work in the full bootstrapping key](GSWOneCircular.md#linear-work-in-the-full-bootstrapping-key)
proves the exact circuit target for arbitrary
constant multiples of the stored control length.

[Sharing subset sums across output columns](GSWOneCircular.md#sharing-subset-sums-across-output-columns)
bounds the common cost of preparing many
random sums of the ordinary LWE samples.

[A sharper count for true exterior bits](GSWOneCircular.md#a-sharper-count-for-true-exterior-bits)
checks an exponential moment of the
uniform binary secret.

[Equal work at the concrete 128 bit target](GSWOneCircular.md#equal-work-at-the-concrete-128-bit-target)
uses the same work cap for both games and
for the primitive bound.

[One gate cap in both security games](GSWOneCircular.md#one-gate-cap-in-both-security-games)
combines the two reductions with pointwise
reusable correctness.

[Same gate cap after averaging all secret bits](GSWOneCircular.md#same-gate-cap-after-averaging-all-secret-bits)
carries the same gate cap through all secret and
simulator averages.

[Paying for the simulator by restricting the circuit](GSWOneCircular.md#paying-for-the-simulator-by-restricting-the-circuit)
proves the same gate cap after inserting columns.

[A fixed address for each observed input](GSWOneCircular.md#a-fixed-address-for-each-observed-input)
checks the observed positions in the lifted
simulation.

[Compiling only the selected columns](GSWOneCircular.md#compiling-only-the-selected-columns)
derives the shared cost per live position.

[Shortening the ordinary LWE input table](GSWOneCircular.md#shortening-the-ordinary-lwe-input-table)
proves exact score identities for an injection
of the required columns into a shorter batch.

[Changing a response with an unread mask entry](GSWOneCircular.md#changing-a-response-with-an-unread-mask-entry)
proves the exact equality behind removing
unneeded responses.

[Counting columns after fixing exterior bits](GSWOneCircular.md#counting-columns-after-fixing-exterior-bits)
limits the columns needing variable inputs and
accounts for low-weight exterior secrets.

[Charging distinct fixed inputs in a Boolean circuit](GSWOneCircular.md#charging-distinct-fixed-inputs-in-a-boolean-circuit)
charges the restricted circuit for its fixed inputs
only once.

[The additive overhead at the concrete work target](GSWOneCircular.md#the-additive-overhead-at-the-concrete-work-target)
gives the two 128-bit work interpretations and
an optional numerical advantage threshold.

[An additive gate cost for both security games](GSWOneCircular.md#an-additive-gate-cost-for-both-security-games)
bounds reusable fresh GSW with a single additive
cost in the LWE premise.

[The single-evaluation challenge test](GSWOneCircular.md#the-single-evaluation-challenge-test)
gives the single-evaluation test and its shared
control positions.

[A shared circuit on each ordinary LWE block](GSWOneCircular.md#a-shared-circuit-on-each-ordinary-lwe-block)
combines the shared circuit with a constant
translation on a uniform secret block.

[One shifted mask word per key and challenge column](GSWOneCircular.md#one-shifted-mask-word-per-key-and-challenge-column)
uses the row structure of the correction to charge
a single circuit for the entire table.

[Sharing a fixed addition across a whole word](GSWOneCircular.md#sharing-a-fixed-addition-across-a-whole-word)
counts additions once for every shifted word.

[A short LWE premise at the 128-bit work target](GSWOneCircular.md#a-short-lwe-premise-at-the-128-bit-work-target)
applies the short LWE bound to the existing
fresh GSW parameter set.

[A finite security theorem with short LWE words](GSWOneCircular.md#a-finite-security-theorem-with-short-lwe-words)
packages the short LWE reductions with the
correctness certificate.

[Checking the joint error with integers](GSWOneCircular.md#checking-the-joint-error-with-integers)
reduces the new statistical costs to explicit
inequalities on the parameters.

[The two GSW games from one short LWE assumption](GSWOneCircular.md#the-two-gsw-games-from-one-short-lwe-assumption)
provides separate bounds for the operational game
and the real-versus-zero stored game.

[Ordinary binary LWE with short words](GSWOneCircular.md#ordinary-binary-lwe-with-short-words)
gives the translated-view bound for a short binary
LWE batch.

[Gate cost of the simulated GSW view](GSWOneCircular.md#gate-cost-of-the-simulated-gsw-view)
gives a gate cost independent of the number of
public encryption selectors.

[Recovering the original challenge from the pair of tables](GSWOneCircular.md#recovering-the-original-challenge-from-the-pair-of-tables)
relates the two-table experiment to the existing game
on real and ideal data.

[The cost of reading lifted columns](GSWOneCircular.md#the-cost-of-reading-lifted-columns)
charges at most one short constant addition per bit
of the lifted LWE output.

[Simulating the public challenge from a smaller modulus](GSWOneCircular.md#simulating-the-public-challenge-from-a-smaller-modulus)
simulates the key and public subset sums from a single
smaller-modulus batch for the same secret.

[Splitting and lifting an ordinary binary LWE table](GSWOneCircular.md#splitting-and-lifting-an-ordinary-binary-lwe-table)
checks the digit split and the laws of two groups of
columns from a single table sharing the same secret.

[Fresh masks in the public challenge with its original errors](GSWOneCircular.md#fresh-masks-in-the-public-challenge-with-its-original-errors)
combines conditional mask extraction, the joint error
estimate and the actual retry sampler in one experiment.

[Moving a table and its subset sums together](GSWOneCircular.md#moving-a-table-and-its-subset-sums-together)
turns the interval collision estimate into a joint
probability bound that retains the source table.

[Shifting subset sums of interval errors](GSWOneCircular.md#shifting-subset-sums-of-interval-errors)
bounds the effect of moving a collision target for two
different subsets of interval tickets.

[A reusable example with a smaller ordinary LWE work bound](GSWOneCircular.md#a-reusable-example-with-a-smaller-ordinary-lwe-work-bound)
specializes the finite work theorem to k = 645 and
states the winning probability in the operational experiment.

[A finite work check with the exact block condition](GSWOneCircular.md#a-finite-work-check-with-the-exact-block-condition)
makes the smaller gate budgets available to both
games and bounds the size required by the block criterion.

[Counting stored reads once for both messages](GSWOneCircular.md#counting-stored-reads-once-for-both-messages)
uses a single set of stored reads for both candidates
in a randomized two-stage IND-CPA test.

[Compiling only the variable rows](GSWOneCircular.md#compiling-only-the-variable-rows)
shrinks the ordinary LWE circuit by sharing the subset
sums of the d inner rows and the response.

[Sharing a carry across the output word](GSWOneCircular.md#sharing-a-carry-across-the-output-word)
gives a linear Boolean gate bound per addition
for a bank of modular subset sums.

[A concrete example at two to the power 128 gates](GSWOneCircular.md#a-concrete-example-at-two-to-the-power-128-gates)
specializes the two finite bounds to k = 741 and d = 8192.
The key occupies over 2¹⁸⁴ bits in the native representation.

[Checking a finite GSW parameter set](GSWOneCircular.md#checking-a-finite-gsw-parameter-set)
packages correctness and both finite security bounds
using a check on natural numbers and one LWE premise.

[Two stages with a single supplied ciphertext](GSWOneCircular.md#two-stages-with-a-single-supplied-ciphertext)
bounds the operational IND-CPA game for an adversary
choosing messages before receiving one ciphertext.

[Separate costs for public challenge encryption](GSWOneCircular.md#separate-costs-for-public-challenge-encryption)
moves the encryption circuit out of the restriction on
control reads in the operational IND-CPA game.

[Finite IND CPA and stored security from one LWE table](GSWOneCircular.md#finite-ind-cpa-and-stored-security-from-one-lwe-table)
uses a finite ordinary binary LWE bound for both games
and makes the gate and statistical losses explicit.

[One hidden increment on a genuine stored key](GSWOneCircular.md#one-hidden-increment-on-a-genuine-stored-key)
equates full interval security under auxiliary binary LWE
with hiding a single randomly located response change.

[Removing the affine part of the layer means](GSWOneCircular.md#removing-the-affine-part-of-the-layer-means)
uses within-layer variances after subtracting
a public affine function.

[Arbitrary integer phase lifts on an ordinary table](GSWOneCircular.md#arbitrary-integer-phase-lifts-on-an-ordinary-table)
removes the pointwise bound on the chosen
integer lifts in the pair calculation.

[Mean phase on three central Hamming layers](GSWOneCircular.md#mean-phase-on-three-central-hamming-layers)
compares the same circuit on three central
Hamming layers of an ordinary table.

[Two correlated copies with ordinary uniform masks](GSWOneCircular.md#two-correlated-copies-with-ordinary-uniform-masks)
doubles the auxiliary dimension using any
fixed set of complemented positions.

[One averaged pair coefficient on ordinary zero rows](GSWOneCircular.md#one-averaged-pair-coefficient-on-ordinary-zero-rows)
allows either sign of the pair coefficient on
ordinary zero samples with no additional query.

[One fixed aggregate of the binary secret](GSWOneCircular.md#one-fixed-aggregate-of-the-binary-secret)
uses one predetermined harmonic target
without any extra query input.

[Routing the ordinary helpers to a fixed circuit](GSWOneCircular.md#routing-the-ordinary-helpers-to-a-fixed-circuit)
implements the input and output permutations,
including a zero output on rejected masks.

[Computing the occurrence matching with Boolean gates](GSWOneCircular.md#computing-the-occurrence-matching-with-boolean-gates)
bounds the circuits for matching equal symbols
in coordinate order.

[The frequency of a fixed balanced mask](GSWOneCircular.md#the-frequency-of-a-fixed-balanced-mask)
gives a lower bound of 1/(k+1) for the probability
of the permutations of the cyclic mask.

[One phase prediction at a short uniform mask](GSWOneCircular.md#one-phase-prediction-at-a-short-uniform-mask)
uses one prediction with the public response set to zero.

[A correlation condition with doubly logarithmic query modulus](GSWOneCircular.md#a-correlation-condition-with-doubly-logarithmic-query-modulus)
requires a weighted correlation on two queries
at modulus of order log log k.

[A common rounded mask for two uniform responses](GSWOneCircular.md#a-common-rounded-mask-for-two-uniform-responses)
proves a joint identity for the first harmonic
and quadratic cost when two queries share a mask.

[First harmonic bounds at a doubly logarithmic modulus](GSWOneCircular.md#first-harmonic-bounds-at-a-doubly-logarithmic-modulus)
gives a polynomial lower bound on the first
harmonic at modulus of order log log k.

[Mean square approximation on a short uniform query](GSWOneCircular.md#mean-square-approximation-on-a-short-uniform-query)
accepts a constant mean square error relative
to the square of the requested weight.

[Coupling a fresh bit to a uniform query](GSWOneCircular.md#coupling-a-fresh-bit-to-a-uniform-query)
couples a single encrypted bit to a uniform
public row whose query modulus has order √d.

[A shorter uniform query by centered rounding](GSWOneCircular.md#a-shorter-uniform-query-by-centered-rounding)
reduces the uniform query modulus to order
√(d log d) in the sufficient circuit condition.

[Response comparisons on a single block](GSWOneCircular.md#response-comparisons-on-a-single-block)
only checks high internal products on one
block of FreeSet.aux secret coordinates.

[Weighted covers with rare failures](GSWOneCircular.md#weighted-covers-with-rare-failures)
allows a negligible average cover deficit and
charges binary LWE in proportion to total weight.

[Different tests in one block of high products](GSWOneCircular.md#different-tests-in-one-block-of-high-products)
combines a mask pattern estimate and a binary
degree estimate within a single block.

[Statistical security against adaptive real thresholds](GSWOneCircular.md#statistical-security-against-adaptive-real-thresholds)
allows an initial half-key-length response label
and nearly linear total comparison dimension.

[Statistical security from sampled mask patterns](GSWOneCircular.md#statistical-security-from-sampled-mask-patterns)
proves a statistical comparison at any noise law
with the sampled pattern condition on control masks.

[Adaptive threshold comparisons of bounded total dimension](GSWOneCircular.md#adaptive-threshold-comparisons-of-bounded-total-dimension)
allows arbitrary real weights and unrestricted
functions of the mask and earlier answers.

[Sampling masks to bound the Walsh energy](GSWOneCircular.md#sampling-masks-to-bound-the-walsh-energy)
uses one common sample to approximate the chosen
rows and bounds the discarded variation.

[One public query modulus at most 128 times the dimension](GSWOneCircular.md#one-public-query-modulus-at-most-128-times-the-dimension)
charges only interior failures with probability
at most 1/d³ for the encrypted high bit.

[Short uniform coefficients for a direct refresh](GSWOneCircular.md#short-uniform-coefficients-for-a-direct-refresh)
proves a factor two for the error when only two
interior intervals of the short phase are tested.

[Full security from the encrypted high bit of a uniform row](GSWOneCircular.md#full-security-from-the-encrypted-high-bit-of-a-uniform-row)
requires average error probability at most 1/d⁷
for the public high-bit evaluation circuit.

[One high digit of a uniform row](GSWOneCircular.md#one-high-digit-of-a-uniform-row)
uses a single encrypted high-bit test, with a
factor 24 on failure and a factor 3 on error.

[Full security with short gate input errors](GSWOneCircular.md#full-security-with-short-gate-input-errors)
allows polynomial NAND output error at moduli
retaining at least eight ninths of the bits.

[Calling an ordinary gate at the smaller modulus](GSWOneCircular.md#calling-an-ordinary-gate-at-the-smaller-modulus)
lifts a fresh lower-modulus NAND circuit and
bounds both its cost and additional failure.

[The distribution after randomized modulus switching](GSWOneCircular.md#the-distribution-after-randomized-modulus-switching)
bounds the effect of all incoming errors on the
law of a fresh smaller-modulus table.

[Secret-independent error in modulus switching](GSWOneCircular.md#secret-independent-error-in-modulus-switching)
randomizes the rounding offsets so the fresh
low digits are independent of the secret.

[Polynomial noise growth on ordinary fresh inputs](GSWOneCircular.md#polynomial-noise-growth-on-ordinary-fresh-inputs)
allows any fixed power of the auxiliary dimension
as a multiplicative error increase per NAND.

[Full security with a growing tolerance schedule](GSWOneCircular.md#full-security-with-a-growing-tolerance-schedule)
reduces unrestricted security to gates at a
sequence of radii with growing output error.

[Restarting the gate schedule at each halving](GSWOneCircular.md#restarting-the-gate-schedule-at-each-halving)
reuses one logarithmic-depth schedule for each
step in the product-row reduction.

[Noise growth by depth and failure by size](GSWOneCircular.md#noise-growth-by-depth-and-failure-by-size)
starts each decision with exact encrypted inputs
and grows the tolerance by depth only.

[Reusing a gate with variable noise](GSWOneCircular.md#reusing-a-gate-with-variable-noise)
bounds one more encrypted NAND call with a
new output tolerance and independent helper errors.

[Logarithmic depth for the encrypted carry decision](GSWOneCircular.md#logarithmic-depth-for-the-encrypted-carry-decision)
separates public arithmetic from the logarithmic
depth needed to evaluate the encrypted carry.

[Adding many binary words in parallel](GSWOneCircular.md#adding-many-binary-words-in-parallel)
uses carry-save addition to keep the circuit for
one bit of a large sum at logarithmic depth.

[Two-word sum at logarithmic depth](GSWOneCircular.md#two-word-sum-at-logarithmic-depth)
uses parallel carries with both possible inputs
to bound the depth of the final addition.

[Full stored security from one ordinary fresh NAND](GSWOneCircular.md#full-stored-security-from-one-ordinary-fresh-nand)
reduces the whole unrestricted comparison to an
average two-bit NAND under the same ordinary key.

[Repeated NAND evaluation for one product row](GSWOneCircular.md#repeated-nand-evaluation-for-one-product-row)
implements one product phase assuming a fresh
NAND of sufficient average accuracy.

[Recovering an encrypted carry by Boolean evaluation](GSWOneCircular.md#recovering-an-encrypted-carry-by-boolean-evaluation)
evaluates the carry bit on a common event
using a fixed fresh NAND operation.

[Sharing the outputs of encrypted NAND gates](GSWOneCircular.md#sharing-the-outputs-of-encrypted-nand-gates)
charges the cost and error of each encrypted
Boolean gate only once.

[An average fresh NAND test for adaptive ciphertexts](GSWOneCircular.md#an-average-fresh-nand-test-for-adaptive-ciphertexts)
proves the reuse estimate for one fresh NAND
on ciphertexts selected by an earlier computation.

[Security with shared parity gates at growing depth](GSWOneCircular.md#security-with-shared-parity-gates-at-growing-depth)
extends full stored security to shared parity circuits
of growing depth and superpolynomial gate count.

[A shared parity circuit with a single exceptional set](GSWOneCircular.md#a-shared-parity-circuit-with-a-single-exceptional-set)
counts the error once for each shared NOR gate
in a circuit with free binary arithmetic.

[A fractional cover by blocks with a mask degree bound](GSWOneCircular.md#a-fractional-cover-by-blocks-with-a-mask-degree-bound)
uses ordinary binary LWE to restrict the remaining
mask condition to high internal products of a small block.

[Stored security for binary degree d with d² log k sublinear in the dimension](GSWOneCircular.md#stored-security-for-binary-degree-d-with-d²-log-k-sublinear-in-the-dimension)
raises the unconditional binary degree range
for both original fresh key samplers.

[Binary degree approaching the square root of the dimension](GSWOneCircular.md#binary-degree-approaching-the-square-root-of-the-dimension)
uses superlogarithmically many blocks of active
rows for the two existing noise families.

[Changing responses on a selected set of LWE columns](GSWOneCircular.md#changing-responses-on-a-selected-set-of-lwe-columns)
gives a finite comparison for selected
columns and arbitrary exterior computation.

[A short cycle for each response digit](GSWOneCircular.md#a-short-cycle-for-each-response-digit)
bounds a whole response change by testing
cycles of length at least twice the block size.

[A constant majority coefficient for one shift](GSWOneCircular.md#a-constant-majority-coefficient-for-one-shift)
proves a stronger majority estimate for the
character comparison.

[Twice the preceding depth with a small exceptional block](GSWOneCircular.md#twice-the-preceding-depth-with-a-small-exceptional-block)
gives explicit levels for polynomial readers on the
stored key with the subset encoding.

[Security on the code indexed by subsets](GSWOneCircular.md#security-on-the-code-indexed-by-subsets)
uses the subset encoding inside a chosen block
and retains the public rows and all mask entries.

[One coordinate for each distinct parity](GSWOneCircular.md#one-coordinate-for-each-distinct-parity)
gives exact affine formulas for twice the products
whose combined parity has a stored coordinate.

[Means conditional on phase prefixes](GSWOneCircular.md#means-conditional-on-phase-prefixes)
removes the choice of a bounded test weight
from the uniform-response experiment.

[A uniform row with ordinary helpers](GSWOneCircular.md#a-uniform-row-with-ordinary-helpers)
cancels a common offset and bounds the cost
of the original error on the replaced row.

[Variation of the mean over uniform plaintexts](GSWOneCircular.md#variation-of-the-mean-over-uniform-plaintexts)
requires a change in the output mean on one
uniform plaintext space with a second moment bound.

[A weak parity signal on two independently encrypted bits](GSWOneCircular.md#a-weak-parity-signal-on-two-independently-encrypted-bits)
uses their parity coefficient in the average
phase of a public output row.

[Polynomially many independent encryptions from one marked row](GSWOneCircular.md#polynomially-many-independent-encryptions-from-one-marked-row)
copies the input message using a reserved row
and independent subset sums of the zero rows.

[A deterministic mean-square test on one encrypted bit](GSWOneCircular.md#a-deterministic-mean-square-test-on-one-encrypted-bit)
equates the weak program criterion with beating a
zero phase by inverse-polynomial mean-square error.

[Amplifying an inverse-polynomial signed gain](GSWOneCircular.md#amplifying-an-inverse-polynomial-signed-gain)
permits arbitrarily small inverse-polynomial
improvement in the signed phase experiment.

[Two average moments for one encrypted random bit](GSWOneCircular.md#two-average-moments-for-one-encrypted-random-bit)
uses random complements and a random bit flip
to make both the secret and bit uniform.

[Fresh interval samples suffice for the signed signal](GSWOneCircular.md#fresh-interval-samples-suffice-for-the-signed-signal)
replaces the conditional bias bound by two
moments on independent fresh samples.

[Resampling a fresh interval batch from one ordinary table](GSWOneCircular.md#resampling-a-fresh-interval-batch-from-one-ordinary-table)
accounts for the error after scaling by the
squared ratio of the modulus and signal weight.

[A weak signed parity signal on the ordinary table](GSWOneCircular.md#a-weak-signed-parity-signal-on-the-ordinary-table)
bounds both the residual conditional bias and
the total second moment for the same input table.

[Fixing all coins for a sum of noisy rows](GSWOneCircular.md#fixing-all-coins-for-a-sum-of-noisy-rows)
permits arbitrary integer lifts of the phase
in the analysis of a randomized row program.

[A single approximate product at each requested precision](GSWOneCircular.md#a-single-approximate-product-at-each-requested-precision)
permits variable weight for the single-pair
problem and no low phase constraint.

[Removing the low phase condition by public rounding](GSWOneCircular.md#removing-the-low-phase-condition-by-public-rounding)
uses constants and wiring to clear low bits
before the level comparison.

[Logarithmically many levels for each precision](GSWOneCircular.md#logarithmically-many-levels-for-each-precision)
permits different programs and inverse-polynomial
success probabilities for each desired accuracy.

[Charging only successful product translations](GSWOneCircular.md#charging-only-successful-product-translations)
keeps the loss from limited precision outside
the multiplier for the reciprocal success rate.

[Separating mask precision from the product level](GSWOneCircular.md#separating-mask-precision-from-the-product-level)
proves a uniform circuit bound and a separate
error budget for the high product digits.

[Reusable fresh GSW security for randomized parity formulas](GSWOneCircular.md#reusable-fresh-gsw-security-for-randomized-parity-formulas)
adds parity to the bounded-depth stored observer
class at both existing noise distributions.

[Binary approximation of parity formulas](GSWOneCircular.md#binary-approximation-of-parity-formulas)
allows a common weighting for both branches
of the game when fixing a formula approximation.

[A weighted approximation of NOR by binary polynomials](GSWOneCircular.md#a-weighted-approximation-of-nor-by-binary-polynomials)
bounds the error of a degree-r test for an all-zero
input by 2^(−r) times the total weight.

[Stored one-circular security against binary polynomials](GSWOneCircular.md#stored-one-circular-security-against-binary-polynomials)
handles all stored wires and arbitrary mixtures
of bounded-degree binary polynomials.

[Negligible polynomial-test bounds at the existing parameters](GSWOneCircular.md#negligible-polynomial-test-bounds-at-the-existing-parameters)
gives negligible loss for the two existing noise
families with a growing binary degree budget.

[A finite bound for polynomial tests with fresh noise](GSWOneCircular.md#a-finite-bound-for-polynomial-tests-with-fresh-noise)
combines the column argument, interval noise
and the probability of missing an active row.

[Polynomials on full rows of the LWE batch](GSWOneCircular.md#polynomials-on-full-rows-of-the-lwe-batch)
permits binary polynomial tests of arbitrary
single-row functions that see the whole response.

[Comparing responses by Fourier inversion](GSWOneCircular.md#comparing-responses-by-fourier-inversion)
cancels the low-order characters exactly and
bounds the others using the selected shift.

[A common shift for each additive character](GSWOneCircular.md#a-common-shift-for-each-additive-character)
uses an exact Hamming-weight collision identity
to select a shift independently of the test.

[From majority correlations to complex factors](GSWOneCircular.md#from-majority-correlations-to-complex-factors)
bounds a product of complex block functions
using one majority coefficient.

[Correlation with the XOR of majorities](GSWOneCircular.md#correlation-with-the-xor-of-majorities)
establishes an exponential correlation bound for
binary polynomials on disjoint majority blocks.

[Binary polynomial expansion on odd blocks](GSWOneCircular.md#binary-polynomial-expansion-on-odd-blocks)
proves the majority expansion and degree
accounting used to bound polynomial agreement.

[Halving the error of a fresh uniform bit](GSWOneCircular.md#halving-the-error-of-a-fresh-uniform-bit)
reduces full security to halving the phase error
bound of an ordinary fresh bit ciphertext.

[Composing refresh operations at different radii](GSWOneCircular.md#composing-refresh-operations-at-different-radii)
controls the error and size of a sequence of
operations using fresh ordinary columns.

[Average refresh of one fresh uniform bit](GSWOneCircular.md#average-refresh-of-one-fresh-uniform-bit)
requires refresh correctness on one fresh bit,
averaged over its mask, noise, secret and helpers.

[Dependence between successive refresh calls](GSWOneCircular.md#dependence-between-successive-refresh-calls)
bounds failure on the actual sequence of calls
using one unused public column per round.

[A randomized call with a fresh zero row](GSWOneCircular.md#a-randomized-call-with-a-fresh-zero-row)
bounds the error of one randomized refresh input
by the error of an ordinary bit experiment.

[Public refresh with ordinary helper samples](GSWOneCircular.md#public-refresh-with-ordinary-helper-samples)
reduces the unrestricted stored game to a public
refresh condition on ordinary helper samples.

[Repeated halving with encrypted carry correction](GSWOneCircular.md#repeated-halving-with-encrypted-carry-correction)
verifies the modular rounding argument for repeated
halving at the short LWE parameters.

[Recoding one encrypted bit at a smaller weight](GSWOneCircular.md#recoding-one-encrypted-bit-at-a-smaller-weight)
specializes the gate condition to a single
uniformly random bit with the same LWE secret.

[Correctness of a gate on independent encrypted bits](GSWOneCircular.md#correctness-of-a-gate-on-independent-encrypted-bits)
uses only ordinary samples in the input to a
two-bit gate correctness condition.

[Allowing a growing number of inaccurate product columns](GSWOneCircular.md#allowing-a-growing-number-of-inaccurate-product-columns)
proves a larger one-pair tolerance by fixing
one short list of corrected columns.

[One designated pair instead of a full phase table](GSWOneCircular.md#one-designated-pair-instead-of-a-full-phase-table)
reduces the required phase simulation to one
fixed pair of coordinates.

[A sufficient phase identity using an independent LWE batch](GSWOneCircular.md#a-sufficient-phase-identity-using-an-independent-lwe-batch)
separates phase accuracy from the distribution
of the masks in a sufficient simulation.

[Fresh GSW encryption of almost all secret coordinates](GSWOneCircular.md#fresh-gsw-encryption-of-almost-all-secret-coordinates)
proves partial self-key security for polynomial
readers and isolates the remaining comparison.

[Stored GSW with a smaller block of hidden coordinates](GSWOneCircular.md#stored-gsw-with-a-smaller-block-of-hidden-coordinates)
keeps the original sampler and permits any fixed
fraction of the previous block size.

[A tenth of the upper rows under the original assumption](GSWOneCircular.md#a-tenth-of-the-upper-rows-under-the-original-assumption)
obtains a constant fraction of the upper word
with polynomial-range additional disclosure.

[Lifting ordinary samples from a smaller index](GSWOneCircular.md#lifting-ordinary-samples-from-a-smaller-index)
handles all rounding errors, including the
secret-dependent errors in the new mask bits.

[Logarithmic prefixes under the original outer assumption](GSWOneCircular.md#logarithmic-prefixes-under-the-original-outer-assumption)
removes logarithmically many ordinary secret
coordinates with the exact factor 2^r.

[A short additional label on the undisclosed suffix](GSWOneCircular.md#a-short-additional-label-on-the-undisclosed-suffix)
allows selection of a polynomial list entry
after the entire auxiliary secret is fixed.

[A prefix missing a vanishing fraction of the hint](GSWOneCircular.md#a-prefix-missing-a-vanishing-fraction-of-the-hint)
proves an unconditional reduction to ordinary
binary LWE at the remaining dimension.

[A prefix of the linear hint](GSWOneCircular.md#a-prefix-of-the-linear-hint)
absorbs the entire undisclosed high part by a
permutation preserving the disclosed residue.

[The lower hint with arbitrary bounded disclosure](GSWOneCircular.md#the-lower-hint-with-arbitrary-bounded-disclosure)
gives exact lower-word privacy and negligible
advantage with up to d−2w further bits.

[One linear hint on a uniformly masked equation](GSWOneCircular.md#one-linear-hint-on-a-uniformly-masked-equation)
makes the masked row exactly uniform given any
fixed secret, before disclosure of the hint.

[A single square of a linear encoding](GSWOneCircular.md#a-single-square-of-a-linear-encoding)
turns the packed comparison into a square shift
on one scalar sample with a uniform lower pad.

[Adding an independent uniform lower word](GSWOneCircular.md#adding-an-independent-uniform-lower-word)
removes an arbitrary lower correction with a
fresh uniform pad and a bounded upper carry.

[The same packed sample without the product](GSWOneCircular.md#the-same-packed-sample-without-the-product)
removes the packed baseline without assuming
security at the wide modulus.

[One product of two linear encodings of the short secret](GSWOneCircular.md#one-product-of-two-linear-encodings-of-the-short-secret)
puts the strict-pair table inside a single scalar
product correction with independent added noise.

[Replacing a batch by one noisy radix equation](GSWOneCircular.md#replacing-a-batch-by-one-noisy-radix-equation)
bounds the cost of replacing digitwise inner
products with one packed inner product.

[Measuring comparison errors relative to validity](GSWOneCircular.md#measuring-comparison-errors-relative-to-validity)
removes the inverse success probability from
the compiler term in the stored gap bound.

[Restoring shared aggregate coefficients](GSWOneCircular.md#restoring-shared-aggregate-coefficients)
pays once per aggregate coefficient, including
when all columns depend on every aggregate.

[Restoring missing products by changing mask entries](GSWOneCircular.md#restoring-missing-products-by-changing-mask-entries)
restores omitted products with an efficient
mask adjustment and no extra seed loss.

[Fixing one guess for an input-dependent set of vertices](GSWOneCircular.md#fixing-one-guess-for-an-input-dependent-set-of-vertices)
shows how to pay for a variable subset of
coordinates without disclosing its locations.

[A transformation of one ordinary binary LWE table](GSWOneCircular.md#a-transformation-of-one-ordinary-binary-lwe-table)
reduces the auxiliary pair condition to one
polynomial map with prescribed low residues.

[An inverse polynomial chance of a valid short table](GSWOneCircular.md#an-inverse-polynomial-chance-of-a-valid-short-table)
allows a polynomial fraction of valid
short tables in an auxiliary comparison.

[Selecting among exponentially many input tables](GSWOneCircular.md#selecting-among-exponentially-many-input-tables)
preserves the two conditional bounds under
adaptive choice from exponentially large lists.

[A common score bound at each short input](GSWOneCircular.md#a-common-score-bound-at-each-short-input)
controls all readers, secrets and bounded
errors with common functions of the low seed.

[Mean squared error for reused subset sums](GSWOneCircular.md#mean-squared-error-for-reused-subset-sums)
gives an adaptive squared variation bound
for the subset sums in the short table.

[Checking exceptions on a uniform stored input](GSWOneCircular.md#checking-exceptions-on-a-uniform-stored-input)
tests for exceptional transcripts on the
uniform distribution with one block hidden.

[Superlinear pair support at the original key dimension](GSWOneCircular.md#superlinear-pair-support-at-the-original-key-dimension)
allows each term to depend on more ordered
pairs than the length of the original key.

[Independent selection in a pair packing](GSWOneCircular.md#independent-selection-in-a-pair-packing)
extrapolates over packed changes with
a larger interaction order.

[Disclosing most of the full pad](GSWOneCircular.md#disclosing-most-of-the-full-pad)
proves security under a bound on the number
of distinct readers selected by the pad.

[A public pad on all fresh GSW messages](GSWOneCircular.md#a-public-pad-on-all-fresh-gsw-messages)
introduces the public pad on the original
key with every same-key public row.

[Predicting a parity between two vertex groups](GSWOneCircular.md#predicting-a-parity-between-two-vertex-groups)
gives a two-group criterion and the exact
number of candidates for more groups.

[Predicates of the short vertex hint](GSWOneCircular.md#predicates-of-the-short-vertex-hint)
compares the candidate list requirement and
the group condition for vertex predicates.

[Perfect privacy of the absolute reference bit](GSWOneCircular.md#perfect-privacy-of-the-absolute-reference-bit)
removes one absolute vertex bit from the
disclosed hint without changing the goal.

[Relative vertex hints in the shorter game](GSWOneCircular.md#relative-vertex-hints-in-the-shorter-game)
proves the grouped disclosure bound on the
shorter vertex hint.

[Binary LWE with repeated or complemented bits](GSWOneCircular.md#binary-lwe-with-repeated-or-complemented-bits)
checks how extra coordinates may copy or
complement the free bits in ordinary LWE.

[One hint per vertex for all pairwise offsets](GSWOneCircular.md#one-hint-per-vertex-for-all-pairwise-offsets)
reduces the public hint from one bit per pair
to one bit per vertex.

[Detecting changes chosen from the secret](GSWOneCircular.md#detecting-changes-chosen-from-the-secret)
bounds the effect of arbitrary changes chosen
from the secret for the compiled test.

[Reusing one column while keeping its own mask fixed](GSWOneCircular.md#reusing-one-column-while-keeping-its-own-mask-fixed)
adds a column operation that can absorb signed
changes at both signal sizes.

[A binary message at each vertex of the short table](GSWOneCircular.md#a-binary-message-at-each-vertex-of-the-short-table)
checks the response law for vertex messages
and a case with dependence on other key bits.

[Two regimes for the same relative hint record](GSWOneCircular.md#two-regimes-for-the-same-relative-hint-record)
identifies the remaining block size gap for
the relative hint game.

[Prediction with a record admitting polynomially many completions](GSWOneCircular.md#prediction-with-a-record-admitting-polynomially-many-completions)
permits discarding any further information that
a polynomial-sized code could restore.

[Weak prediction of membership in a list of hints](GSWOneCircular.md#weak-prediction-of-membership-in-a-list-of-hints)
gives a weak membership criterion with any
polynomial number of candidates.

[Testing membership of the true hint in a supplied list](GSWOneCircular.md#testing-membership-of-the-true-hint-in-a-supplied-list)
turns the per-position vote into a test of
membership in a list of complete hints.

[A single changed position with any other hint discrepancies](GSWOneCircular.md#a-single-changed-position-with-any-other-hint-discrepancies)
controls the wrong-completion vote at every
changed coordinate, uniformly over fixed patterns.

[All relative hints and an arbitrary additional short label](GSWOneCircular.md#all-relative-hints-and-an-arbitrary-additional-short-label)
proves prediction bias negligible with all the
affine samples and all relative hints.

[Prediction under a mean rank bound on shifted hints](GSWOneCircular.md#prediction-under-a-mean-rank-bound-on-shifted-hints)
proves negligible prediction bias under a mean
rank condition on groups of hints.

[Predicting one missing linear hint beside all the affine samples](GSWOneCircular.md#predicting-one-missing-linear-hint-beside-all-the-affine-samples)
reduces the full stored comparison to prediction
of one linear hint with inverse-polynomial error.

[A single vote without an endpoint bit](GSWOneCircular.md#a-single-vote-without-an-endpoint-bit)
removes any need to know which correction
works at a fixed secret.

[Two corrections for one missing linear hint](GSWOneCircular.md#two-corrections-for-one-missing-linear-hint)
bounds both public corrections on a changed
hint and one of them on the genuine hint.

[Reusing one column at half the product coefficient](GSWOneCircular.md#reusing-one-column-at-half-the-product-coefficient)
gives a finite estimate for both signs of a
half-sized phase after a public translation.

[Predicting a single erased public response digit](GSWOneCircular.md#predicting-a-single-erased-public-response-digit)
turns weak testing into ordinary prediction of
one missing public response bit.

[Flipping just one response bit without any carry](GSWOneCircular.md#flipping-just-one-response-bit-without-any-carry)
proves a weak criterion with exactly one changed
bit in the genuine short table.

[Weak testing with a polynomial allowance for selecting the shifted input](GSWOneCircular.md#weak-testing-with-a-polynomial-allowance-for-selecting-the-shifted-input)
equates full security with weak testing for
laws covered by the signed response changes.

[Using one reader for either sign at any response](GSWOneCircular.md#using-one-reader-for-either-sign-at-any-response)
checks a single reader that handles both signs
of a public shift at any chosen response.

[Weak testing of one smaller shift inside the original triangular table](GSWOneCircular.md#weak-testing-of-one-smaller-shift-inside-the-original-triangular-table)
proves a weak criterion on a single lower bit
addition inside the original short table.

[Reusing a column to cancel the product terms](GSWOneCircular.md#reusing-a-column-to-cancel-the-product-terms)
checks the ordinary comparison and gate count
when the challenge column is part of the table.

[Separate error budgets above and below the low modulus](GSWOneCircular.md#separate-error-budgets-above-and-below-the-low-modulus)
verifies that the stored compiler tolerates
larger changes divisible by the low modulus.

[Counting support patterns on the original mask rows](GSWOneCircular.md#counting-support-patterns-on-the-original-mask-rows)
bounds the cost of the middle support sizes
without changing the original mask coordinates.

[One omitted mask coordinate per term after a change of variables](GSWOneCircular.md#one-omitted-mask-coordinate-per-term-after-a-change-of-variables)
uses conditional means on binary keys and proves
security for sums omitting one recoded mask coordinate.

[Choosing the mask endpoint after seeing the other fields](GSWOneCircular.md#choosing-the-mask-endpoint-after-seeing-the-other-fields)
allows the choice of mask endpoint to depend
on the remaining fields of the fresh key.

[Choosing either mask endpoint in every ordered pair](GSWOneCircular.md#choosing-either-mask-endpoint-in-every-ordered-pair)
permits one mask endpoint per ordered pair,
with arbitrary polynomial gate budgets and exceptions.

[One joint direction on each ordered product pair](GSWOneCircular.md#one-joint-direction-on-each-ordered-product-pair)
allows one translation period for all high
levels of a pair with only a one-bit condition.

[Testing signed changes on disjoint short bit patterns](GSWOneCircular.md#testing-signed-changes-on-disjoint-short-bit-patterns)
applies binary LWE to comparisons needed only
when a short pattern of the secret holds.

[One missing dimension in the full subset matrix](GSWOneCircular.md#one-missing-dimension-in-the-full-subset-matrix)
handles exact rank deficiency and a single
approximate relation for the full stored observer.

[An exact Walsh identity on the full stored key](GSWOneCircular.md#an-exact-walsh-identity-on-the-full-stored-key)
removes the approximation loss in the Walsh
identity by permuting the full secret before adding noise.

[Security from the rank of the signed subset responses](GSWOneCircular.md#security-from-the-rank-of-the-signed-subset-responses)
allows a common matrix approximation missing
only an inverse polynomial fraction of the rank.

[Exact uniformity off the matching overlap](GSWOneCircular.md#exact-uniformity-off-the-matching-overlap)
bounds the mean square error of the overlap
experiments at every pair of short binary strings.

[Security from joint approximation of the row experiments](GSWOneCircular.md#security-from-joint-approximation-of-the-row-experiments)
gives an unconditional finite bound and a
negligible bound for compressible row probabilities.

[Weak testing on two conditional tables without extra samples](GSWOneCircular.md#weak-testing-on-two-conditional-tables-without-extra-samples)
compares tables conditioned on one coordinate
without a computational assumption in the equivalence.

[Full security through a weak test on one additional noisy response](GSWOneCircular.md#full-security-through-a-weak-test-on-one-additional-noisy-response)
proves the equivalence for the compiled readers
under the ordinary binary LWE baseline.

[A fixed public shift of one extra noisy response](GSWOneCircular.md#a-fixed-public-shift-of-one-extra-noisy-response)
gives a finite simulation of the shifted branch
using two independent vectors of bounded coins.

[Tolerance for mixing one additional noisy sample](GSWOneCircular.md#tolerance-for-mixing-one-additional-noisy-sample)
bounds the effect of enlarging the short input
errors through the final majority votes.

[A direct weak criterion for the full original stored game](GSWOneCircular.md#a-direct-weak-criterion-for-the-full-original-stored-game)
removes the separate baseline hypothesis from the
exact weak testing criterion for the full game.

[Reading the stored zero score from the same short table](GSWOneCircular.md#reading-the-stored-zero-score-from-the-same-short-table)
concentrates at the zero score using low digits of
the same triangular input as the real branch.

[All polynomial stored observers from weak security on one table](GSWOneCircular.md#all-polynomial-stored-observers-from-weak-security-on-one-table)
gives an exact weak testing criterion for the
compiled family, conditional on binary LWE.

[Amplification at two concentrated scores on one table](GSWOneCircular.md#amplification-at-two-concentrated-scores-on-one-table)
proves a quantitative amplification theorem for
a reader concentrated at two scores.

[A common center on the genuine triangular table](GSWOneCircular.md#a-common-center-on-the-genuine-triangular-table)
shows concentration at the two stored scores using
one input table and a public change of secret.

[Conditional concentration of the short table compiler](GSWOneCircular.md#conditional-concentration-of-the-short-table-compiler)
proves concentration around a fixed center for
each short secret and around the ideal score on uniform tables.

[Exceptional observations measured under the uniform law](GSWOneCircular.md#exceptional-observations-measured-under-the-uniform-law)
proves the averaged approximation criterion with
exceptions certified on uniform raw observations.

[Growing degree and depth with quartic adaptive queries](GSWOneCircular.md#growing-degree-and-depth-with-quartic-adaptive-queries)
allows growing Boolean depth, growing binary query
degree and a quartic number of adaptive queries together.

[Sharing the depth and query budget](GSWOneCircular.md#sharing-the-depth-and-query-budget)
combines growing Boolean layers with adaptive
polynomial tests under the projected LWE hypothesis.

[Adaptive computation on shared Boolean outputs](GSWOneCircular.md#adaptive-computation-on-shared-boolean-outputs)
supports adaptive binary polynomial questions on
many shared Boolean circuit outputs.

[Repeating restrictions before adaptive queries](GSWOneCircular.md#repeating-restrictions-before-adaptive-queries)
proves simultaneous degree reduction for a bank
of outputs before adaptive polynomial queries.

[Using average approximation at fixed overlaps](GSWOneCircular.md#using-average-approximation-at-fixed-overlaps)
gives security when restricted answers admit low
dual norm approximations on average.

[Free bits at fixed overlap counts](GSWOneCircular.md#free-bits-at-fixed-overlap-counts)
provides unary key substitutions that keep all
projected overlaps fixed with a small additive error.

[Unconditional security at growing circuit depth](GSWOneCircular.md#unconditional-security-at-growing-circuit-depth)
permits a growing number of layers with arbitrary
polynomial width and unbounded AND and OR fan-in.

[Parity correlation for shared Boolean circuits](GSWOneCircular.md#parity-correlation-for-shared-boolean-circuits)
gives a switching bound linear in the number of
layers times the maximum number of new gates.

[Unconditional bounded depth security for the interval sampler](GSWOneCircular.md#unconditional-bounded-depth-security-for-the-interval-sampler)
gives unconditional interval security for randomized AC⁰
observers, including an absolute comparison to uniform.

[Checking whole systems of parity equations](GSWOneCircular.md#checking-whole-systems-of-parity-equations)
allows floor(N/104) adaptive tests of whole systems
of pairwise parity equations.

[Adaptive XORs of local predicates across the whole key](GSWOneCircular.md#adaptive-xors-of-local-predicates-across-the-whole-key)
allows adaptive XOR queries on the reference words
of all pairs, with masks and residuals available throughout.

[Free blocks for the stored interval game](GSWOneCircular.md#free-blocks-for-the-stored-interval-game)
includes low degree adaptive queries on a free block
in the real versus zero game for stored GSW keys.

[A labeled cube bound for interval samples](GSWOneCircular.md#a-labeled-cube-bound-for-interval-samples)
bounds the mean absolute interval gap for low degree tests
that can depend on a short key label.

[Stable records at every fixed vertex fraction below one](GSWOneCircular.md#stable-records-at-every-fixed-vertex-fraction-below-one)
proves security for any fixed p < 1 with stable,
efficiently reported vertex records and no rank condition.

[Sample and trial inequalities for the stored game](GSWOneCircular.md#sample-and-trial-inequalities-for-the-stored-game)
includes both the trial failure and the
zero-key comparison for capped records.

[Enlarging a record while preserving its decision](GSWOneCircular.md#enlarging-a-record-while-preserving-its-decision)
turns a stable record into a capped record with
polynomial membership tests.

[A uniform upper bound on the number of unreported vertices](GSWOneCircular.md#a-uniform-upper-bound-on-the-number-of-unreported-vertices)
uses the actual cap on the unreported vertices
in the comparison of guarded scores.

[The dyadic comparison using a uniform record](GSWOneCircular.md#the-dyadic-comparison-using-a-uniform-record)
moves the remaining product of membership
weights to uniform inputs.

[Comparing the projected charge to uniform](GSWOneCircular.md#comparing-the-projected-charge-to-uniform)
compares partial membership checks on projected
samples to their uniform counterparts.

[Probing response digits with any dyadic number of phases](GSWOneCircular.md#probing-response-digits-with-any-dyadic-number-of-phases)
allows any fixed power of two as the number of
phases in the stored digit identity.

[The average cost of the retained phases](GSWOneCircular.md#the-average-cost-of-the-retained-phases)
keeps the indicators in the product estimate
after all overlap labels are included.

[Approximating phases with a radius for each vertex](GSWOneCircular.md#approximating-phases-with-a-radius-for-each-vertex)
permits a separate radius for each sampled
vertex in the phase estimate.

[Stable vertex records up to the four-phase cutoff](GSWOneCircular.md#stable-vertex-records-up-to-the-four-phase-cutoff)
proves the fresh real versus zero game for stable
records of up to 64% of vertices, and more generally p < 1 − √2 / 4.

[The cost of repeating the vertex comparison](GSWOneCircular.md#the-cost-of-repeating-the-vertex-comparison)
removes the avoidance condition in the finite
bound on the stored score.

[The genuine key on the event that a sample avoids the record](GSWOneCircular.md#the-genuine-key-on-the-event-that-a-sample-avoids-the-record)
transfers the signed comparison to the fresh
key on the event that a sample avoids the record.

[A signed comparison with mask-dependent vertex records](GSWOneCircular.md#a-signed-comparison-with-mask-dependent-vertex-records)
bounds the mean over hidden selections under
one common binary LWE projection.

[An exact four-phase identity for the stored responses](GSWOneCircular.md#an-exact-four-phase-identity-for-the-stored-responses)
turns signed averages of four-phase tests
into a comparison for translated batches.

[The phase estimate at the projected GSW dimensions](GSWOneCircular.md#the-phase-estimate-at-the-projected-gsw-dimensions)
specializes the phase estimate to all
projected overlaps of grouped positions.

[A bound for products of four phases with hidden labels](GSWOneCircular.md#a-bound-for-products-of-four-phases-with-hidden-labels)
bounds a selected product of four-valued phases
with a label affecting every factor.

[Products of residuals from several groups](GSWOneCircular.md#products-of-residuals-from-several-groups)
controls products across groups of phases
using pairwise correlation bounds.

[Approximating four random phases after arbitrary deletions](GSWOneCircular.md#approximating-four-random-phases-after-arbitrary-deletions)
gives a finite approximation estimate for four
independent phase choices at each position.

[Letting the masks choose the unused vertices](GSWOneCircular.md#letting-the-masks-choose-the-unused-vertices)
allows mask-dependent unused blocks
at polynomial average cost.

[Decomposing a mask test over several variable blocks](GSWOneCircular.md#decomposing-a-mask-test-over-several-variable-blocks)
allows the centered reader to split across blocks
at polynomial average cost.

[Leaving only one small block outside a stable response record](GSWOneCircular.md#leaving-only-one-small-block-outside-a-stable-response-record)
allows a stable response record covering
all but FreeSet.aux k secret positions.

[Blocks chosen after the base responses are fixed](GSWOneCircular.md#blocks-chosen-after-the-base-responses-are-fixed)
controls the diagonal with nonnegative
block weights chosen separately at each response base.

[Ordinary LWE on one block of the interval key](GSWOneCircular.md#ordinary-lwe-on-one-block-of-the-interval-key)
lifts the binary LWE assumption directly
to a block of that same dimension in the interval game.

[Response records with no computation or stability condition](GSWOneCircular.md#response-records-with-no-computation-or-stability-condition)
uses small rank among compatible
responses without requiring an efficient or stable record.

[Completing response panels of low rank](GSWOneCircular.md#completing-response-panels-of-low-rank)
allows a different mask test for every
shift if its one-column matrices have sufficiently small rank.

[Choosing centered mask tests at shifted responses](GSWOneCircular.md#choosing-centered-mask-tests-at-shifted-responses)
permits signed averages of mask tests
selected separately at each shifted response.

[Stable records containing almost every vertex](GSWOneCircular.md#stable-records-containing-almost-every-vertex)
allows even a vanishing unrecorded fraction
if each mask column induces few different records.

[Avoidance tests on most uniform inputs](GSWOneCircular.md#avoidance-tests-on-most-uniform-inputs)
charges the matrix rank to the record tests
without charging for the reader on each input.

[A joint mask estimate across different readers](GSWOneCircular.md#a-joint-mask-estimate-across-different-readers)
charges joint Walsh energy over the sampled sets,
with real matrix rank as a sufficient bound.

[Stable vertex records of constant density](GSWOneCircular.md#stable-vertex-records-of-constant-density)
proves the stored real versus zero comparison
for adaptive vertex records at any fixed density below one half.

[Removing the disjointness condition by independent trials](GSWOneCircular.md#removing-the-disjointness-condition-by-independent-trials)
bounds the finite score gap without imposing
a size condition on the record for real inputs.

[Disclosing positions outside one hidden block](GSWOneCircular.md#disclosing-positions-outside-one-hidden-block)
bounds the mean absolute gap when the test
is restricted to samples disjoint from a stable record.

[Adaptive pair records and covers by vertices](GSWOneCircular.md#adaptive-pair-records-and-covers-by-vertices)
allows either size bound to hold outside a
negligible set of uniform inputs.

[A constant threshold for stable tests on stored keys](GSWOneCircular.md#a-constant-threshold-for-stable-tests-on-stored-keys)
uses the uniform law alone to bound the
frequency of exceptional records.

[Stable records with a uniform moment bound](GSWOneCircular.md#stable-records-with-a-uniform-moment-bound)
bounds a mixed difference using the constant
reader and uniform moments.

[Near-linear numbers of pairs in each summand](GSWOneCircular.md#near-linear-numbers-of-pairs-in-each-summand)
isolates the remaining terms above that order
for every stored reader.

[A uniform packing of hidden sets of vertices](GSWOneCircular.md#a-uniform-packing-of-hidden-sets-of-vertices)
retains the LWE estimate after conditioning on
all other blocks.

[Public reflections of the genuine stored key](GSWOneCircular.md#public-reflections-of-the-genuine-stored-key)
gives a public comparison on genuine stored keys
and verifies the finite retry cost.

[One changed endpoint per stored quadratic column](GSWOneCircular.md#one-changed-endpoint-per-stored-quadratic-column)
uses a smaller sphere and keeps all public,
direct and diagonal terms genuine.

[Sparse Walsh representations after public reflections](GSWOneCircular.md#sparse-walsh-representations-after-public-reflections)
proves security with polynomial mean Walsh
support of the conditional score over vertex coins.

[Public reflections of the genuine signed table](GSWOneCircular.md#public-reflections-of-the-genuine-signed-table)
proves the security of publicly reflected
tables and controls weighted means of their scores.

[Randomly changing hints independently of the key](GSWOneCircular.md#randomly-changing-hints-independently-of-the-key)
proves the conditional estimate when fresh
vertex bits change disjoint parts of the hint.

[Genuine single-table hints outside a small set of pairs](GSWOneCircular.md#genuine-single-table-hints-outside-a-small-set-of-pairs)
proves security with a second endpoint omitted
only inside a block of 2w free vertices.

[Ordinary LWE on any chosen block of auxiliary bits](GSWOneCircular.md#ordinary-lwe-on-any-chosen-block-of-auxiliary-bits)
allows arbitrary fixed exterior bits and
charges binary LWE only at the free dimension.

[One hidden vertex flip beside the single table](GSWOneCircular.md#one-hidden-vertex-flip-beside-the-single-table)
reduces the full game to one uniform hidden
vertex flip for specific mixtures of readers.

[Exact sampling weights for a random vertex change](GSWOneCircular.md#exact-sampling-weights-for-a-random-vertex-change)
constructs an exact finite sampler for the
random vertex comparison with harmonic loss.

[A single batch with one binary linear hint per pair](GSWOneCircular.md#a-single-batch-with-one-binary-linear-hint-per-pair)
reduces the compiled comparison to one batch of
noisy affine samples with a binary linear hint.

[An independently signed auxiliary error vector](GSWOneCircular.md#an-independently-signed-auxiliary-error-vector)
preserves the fresh comparison while symmetrizing
only the errors of the auxiliary table.

[One hidden vertex flip and the full vertex string](GSWOneCircular.md#one-hidden-vertex-flip-and-the-full-vertex-string)
reduces the stored comparison to replacing only
the vertex bits that generate the hint.

[Weighted tests and matching lists of possible strings](GSWOneCircular.md#weighted-tests-and-matching-lists-of-possible-strings)
proves joint security from a mean square bound
on the weights of a randomized representation.

[Rank of the joint reader and of its conditional errors](GSWOneCircular.md#rank-of-the-joint-reader-and-of-its-conditional-errors)
extends the list criterion to low real rank on
average over the auxiliary string.

[Every triangle parity and a short record of the hint](GSWOneCircular.md#every-triangle-parity-and-a-short-record-of-the-hint)
permits every triangle parity and a logarithmic
record in the joint affine table comparison.

[Joint readers of both affine tables](GSWOneCircular.md#joint-readers-of-both-affine-tables)
bounds the joint comparison using the number of
reader functions that occur at fixed auxiliary bits.

[Linear equations with a binary hint and a column selector](GSWOneCircular.md#linear-equations-with-a-binary-hint-and-a-column-selector)
reduces the full interval game to selecting
one noisy linear equation per pair by a binary hint.

[Adaptive records missing a complete set of selected positions](GSWOneCircular.md#adaptive-records-missing-a-complete-set-of-selected-positions)
derives security under an adaptive record condition
on the high response pairs of the fresh interval key.

[Different omitted pairs in different parts of the decision](GSWOneCircular.md#different-omitted-pairs-in-different-parts-of-the-decision)
derives an exact remaining interaction by inclusion
and exclusion over unions of directed graphs.

[Complete sets of groups inside larger patterns](GSWOneCircular.md#complete-sets-of-groups-inside-larger-patterns)
permits arbitrary pair functions outside a selected
square in a sum of response offsets.

[One hidden position per group and arbitrary single-position adjustments](GSWOneCircular.md#one-hidden-position-per-group-and-arbitrary-single-position-adjustments)
compares the real key with a change at one position per
group plus arbitrary response offsets from individual choices.

[Marking response pairs on uniform stored inputs](GSWOneCircular.md#marking-response-pairs-on-uniform-stored-inputs)
specializes uniform certificate costs to first-level
reference words, counting the pairs recorded at a uniform input.

[Uniform certificate costs on fresh interval GSW](GSWOneCircular.md#uniform-certificate-costs-on-fresh-interval-gsw)
applies the endpoint estimate to independent positive clique
shifts, with the circuit budget growing linearly in the number of tests.

[Charging mixed differences at the translated endpoint](GSWOneCircular.md#charging-mixed-differences-at-the-translated-endpoint)
uses a comparison for one shifted input with one label
to charge local certificates at the final vertex of a cube.

[Exceptional diagonal scores at fixed responses](GSWOneCircular.md#exceptional-diagonal-scores-at-fixed-responses)
allows approximate agreement with different sets of
responses for each secret, with a negligible average penalty.

[Selecting mask tests with nearly n bits of response information](GSWOneCircular.md#selecting-mask-tests-with-nearly-n-bits-of-response-information)
allows labels of up to the block size minus a polylogarithmic
reserve in the response-conditioned comparison.

[Independent signed shifts with the flipped key revealed](GSWOneCircular.md#independent-signed-shifts-with-the-flipped-key-revealed)
reduces the ordinary game to the signed mean change for
a public positive shift on an independently sampled set.

[Moving the auxiliary product into the stored key](GSWOneCircular.md#moving-the-auxiliary-product-into-the-stored-key)
states the remaining comparison on the actual stored
responses for any choice of the auxiliary block.

[Changing coordinates after seeing the entire box vector](GSWOneCircular.md#changing-coordinates-after-seeing-the-entire-box-vector)
permits changing a few entries of the independent vector
even as a function of the original vector, key and errors.

[Removing low-order terms on the integer box](GSWOneCircular.md#removing-low-order-terms-on-the-integer-box)
removes the low-order part of the acceptance function on
the short box, up to order bL divided by the coordinate bit budget.

[A small independent outer product at fixed errors](GSWOneCircular.md#a-small-independent-outer-product-at-fixed-errors)
leaves a comparison with pair products of a small independent
integer vector, with the original stored sampler unchanged.

[Matching conditional averages by affine shifts](GSWOneCircular.md#matching-conditional-averages-by-affine-shifts)
charges the ratio of two sets of shifts when matching
conditional averages over all masks.

[Conditioning on the entire LWE error tape](GSWOneCircular.md#conditioning-on-the-entire-lwe-error-tape)
conditions on the full error tape as well as the secret in
ordinary auxiliary LWE and proves the corresponding equivalence for tags.

[Overlapping subset sums chosen from all low bits](GSWOneCircular.md#overlapping-subset-sums-chosen-from-all-low-bits)
covers arbitrary overlaps among sums chosen using all
low words via one common list of high response translations.

[Dense sums chosen after part of the table is visible](GSWOneCircular.md#dense-sums-chosen-after-part-of-the-table-is-visible)
lets the chosen dense sums depend on all low data and
complete masks outside a reserved set.

[Choosing a response translation from the remaining information](GSWOneCircular.md#choosing-a-response-translation-from-the-remaining-information)
uses the conditional comparison to allow secret and table
dependent choices from a polynomial list of response shifts.

[Conditional variance of a refreshed LWE column](GSWOneCircular.md#conditional-variance-of-a-refreshed-lwe-column)
uses the exact extra sample to bound mean conditional
changes when refreshing only one column.

[Complete incident columns and dense sums of quadratic responses](GSWOneCircular.md#complete-incident-columns-and-dense-sums-of-quadratic-responses)
allows genuine products on all columns touching a
logarithmic set together with growing joint measurements.

[Quadratic projections with a list of affine translations](GSWOneCircular.md#quadratic-projections-with-a-list-of-affine-translations)
handles projected quadratic tags represented by a short
list of affine functions together with the exact pair.

[An exact extra sample with an intact ordinary table](GSWOneCircular.md#an-exact-extra-sample-with-an-intact-ordinary-table)
proves joint privacy for ordinary auxiliary LWE and one
extra exact sample without dropping any original column.

[A joint circuit for the entire exact scalar](GSWOneCircular.md#a-joint-circuit-for-the-entire-exact-scalar)
bounds the extra-sample gap and the full joint gap in
terms of the earlier table moment at a larger budget.

[One short combination of the full tagged table](GSWOneCircular.md#one-short-combination-of-the-full-tagged-table)
bounds the high-digit comparison for the extra response
using one projected tag sum at a time.

[Short coefficient words with an error label](GSWOneCircular.md#short-coefficient-words-with-an-error-label)
gives a finite extraction estimate for a power-of-two
modulus with the matrix and a label both disclosed.

[An extra exact sample beside the full triangular table](GSWOneCircular.md#an-extra-exact-sample-beside-the-full-triangular-table)
keeps all quadratic columns and the same secret when
appending a challenge for the compiled observers.

[Reading errors adaptively after seeing the noisy table](GSWOneCircular.md#reading-errors-adaptively-after-seeing-the-noisy-table)
permits adaptive disclosure of actual errors after the
full auxiliary table is given to the observer.

[A growing set of exact responses in auxiliary LWE](GSWOneCircular.md#a-growing-set-of-exact-responses-in-auxiliary-lwe)
proves ordinary auxiliary LWE privacy with exact responses
on any set up to a growing threshold.

[Keeping the true product at each exact position](GSWOneCircular.md#keeping-the-true-product-at-each-exact-position)
keeps each genuine quadratic tag while setting the
errors at chosen positions to zero.

[One exact response versus the full uniform table](GSWOneCircular.md#one-exact-response-versus-the-full-uniform-table)
compares an entire table with one exact ordinary position
against uniform and identifies the remaining hint assumption.

[An additional exact low residue with the full table](GSWOneCircular.md#an-additional-exact-low-residue-with-the-full-table)
controls exact low digits in the presence of an
entire private table, with a different reader for each residue and mask.

[High bits of an exact sample with the other hints](GSWOneCircular.md#high-bits-of-an-exact-sample-with-the-other-hints)
equates triangular privacy with a high-bit test on
one exact sample given the other quadratic hints.

[The stored game via one fresh ordinary challenge](GSWOneCircular.md#the-stored-game-via-one-fresh-ordinary-challenge)
reduces Full in both directions to one ordinary
sample given the other triangular columns.

[A reserved first response for the stored observers](GSWOneCircular.md#a-reserved-first-response-for-the-stored-observers)
gives an exact security criterion for replacing one
short-table response by a uniform word.

[Privacy of the table from one ordinary sample](GSWOneCircular.md#privacy-of-the-table-from-one-ordinary-sample)
isolates a fresh ordinary LWE sample against uniform
in the stronger triangular game.

[A vanishing fraction of quadratic hints](GSWOneCircular.md#a-vanishing-fraction-of-quadratic-hints)
reduces the comparison to a fresh ordinary sample
with only a vanishing fraction of quadratic columns.

[Average rank on one mask and error draw](GSWOneCircular.md#average-rank-on-one-mask-and-error-draw)
gives a sufficient mean rank bound on the paired
evaluations of a circuit.

[The independent-set test is necessary and sufficient](GSWOneCircular.md#the-independent-set-test-is-necessary-and-sufficient)
gives two exact criteria using a public set chosen
independently of the key.

[Absolute gaps at fixed secrets and second moments](GSWOneCircular.md#absolute-gaps-at-fixed-secrets-and-second-moments)
equates table privacy with bounding a second moment
on the same sampled table.

[One public addition on an independent uniform set](GSWOneCircular.md#one-public-addition-on-an-independent-uniform-set)
leaves a simultaneous public addition on an
independent set of secret positions.

[Checking only high digits inside the selected sets](GSWOneCircular.md#checking-only-high-digits-inside-the-selected-sets)
allows the ordered tests to concern only high
internal products while all other inputs remain available.

[Ordering the response digits before comparison](GSWOneCircular.md#ordering-the-response-digits-before-comparison)
gives a statistical comparison along any suitable
order of the response digits.

[Alternating changes to the stored responses](GSWOneCircular.md#alternating-changes-to-the-stored-responses)
bounds alternating response tests for arbitrary noise
with no computational assumption.

[A fresh ordinary sample after the other triangular columns](GSWOneCircular.md#a-fresh-ordinary-sample-after-the-other-triangular-columns)
turns the first short response into an ordinary LWE
challenge after preparing the other columns.

[Parity and pseudorandomness of the entire table](GSWOneCircular.md#parity-and-pseudorandomness-of-the-entire-table)
proves parity hiding for the ordinary table and identifies
the exact remaining property of the quadratic table.

[A random parity on the small table](GSWOneCircular.md#a-random-parity-on-the-small-table)
isolates the bias in predicting a single random
parity of the auxiliary key from the small table.

[One public mask bit in the short table](GSWOneCircular.md#one-public-mask-bit-in-the-short-table)
gives an equivalent compiled comparison at the first
mask digit of interest on the small triangular table.

[One fixed addition to the first short response](GSWOneCircular.md#one-fixed-addition-to-the-first-short-response)
reduces the full interval problem to a single public
addition on the polylogarithmic input.

[Changing one unordered pair across all levels](GSWOneCircular.md#changing-one-unordered-pair-across-all-levels)
moves both orientations of one unordered pair together
in the real interval-key comparison.

[A common ordinary binary table before the product shifts](GSWOneCircular.md#a-common-ordinary-binary-table-before-the-product-shifts)
compares the short triangular table directly with ordinary
binary LWE on the same samples.

[The interval game on a polylogarithmic triangular table](GSWOneCircular.md#the-interval-game-on-a-polylogarithmic-triangular-table)
gives an explicit bound on the number of input bits in
the remaining triangular comparison for all degrees.

[Keeping only the high bits of every stored word](GSWOneCircular.md#keeping-only-the-high-bits-of-every-stored-word)
proves an unconditional equivalence for the interval game
and allows the low digits to select the parity block.

[Choosing measurements with the exterior mask rows visible](GSWOneCircular.md#choosing-measurements-with-the-exterior-mask-rows-visible)
adds the exterior mask rows of every affected column
to the initial observation on the interval key.

[Selecting the measurements after seeing all unaffected columns](GSWOneCircular.md#selecting-the-measurements-after-seeing-all-unaffected-columns)
allows the extra measurements to depend on every
unaffected column, including all same-key public rows.

[One projection for jointly selected observers and translations](GSWOneCircular.md#one-projection-for-jointly-selected-observers-and-translations)
uses one projected distribution for all randomized
observers in a budget and all fixed translations.

[Additional full additive observations of the stored responses](GSWOneCircular.md#additional-full-additive-observations-of-the-stored-responses)
allows 64r² extra modular measurements involving
arbitrary positions at both explicit parity depths.

[Explicit depth for the parity comparison on a local block](GSWOneCircular.md#explicit-depth-for-the-parity-comparison-on-a-local-block)
gives two explicit growing level counts for arbitrary
polynomial degree on the interval family.

[One high response in the genuine interval key](GSWOneCircular.md#one-high-response-in-the-genuine-interval-key)
reduces full interval security to a single high
response change and allows circuit-dependent exceptions.

[Changing at most m²w high product responses](GSWOneCircular.md#changing-at-most-m²w-high-product-responses)
limits the remaining all-degree interval comparison
to at most m²w stored product responses.

[Removing products on a few uniformly chosen one bits](GSWOneCircular.md#removing-products-on-a-few-uniformly-chosen-one-bits)
reduces the all-degree interval question to restoring
products on randomly selected active positions.

[Adaptive reads below degree fifteen for the interval distribution](GSWOneCircular.md#adaptive-reads-below-degree-fifteen-for-the-interval-distribution)
bounds adaptive reads near degree fifteen in the interval
game under the native binary LWE assumption.

[Many short transversals for larger stored tests](GSWOneCircular.md#many-short-transversals-for-larger-stored-tests)
allows arbitrary polynomial gates with many usable sets,
including a transversal criterion and signed combinations.

[Reusable security through degree fifteen](GSWOneCircular.md#reusable-security-through-degree-fifteen)
proves reusable correctness and stored security through
degree fifteen for the interval sampler under outer-index binary LWE.

[Averaging translated batches over many sets](GSWOneCircular.md#averaging-translated-batches-over-many-sets)
proves the translated comparison for arbitrary fresh
noise given the projection estimate and overlap bound.

[The auxiliary binary LWE game for the interval sampler](GSWOneCircular.md#the-auxiliary-binary-lwe-game-for-the-interval-sampler)
builds the projected experiment from two batches of
ordinary binary LWE at an explicit auxiliary dimension.

[Many choices of positions for a single observer](GSWOneCircular.md#many-choices-of-positions-for-a-single-observer)
proves the combinatorial estimate for all fixed multiples
of the fifteenth power of the shifted parameter.

[Modular and rounded products in one correction](GSWOneCircular.md#modular-and-rounded-products-in-one-correction)
also handles full modular products with unrestricted
weights on terms involving a selected exact column.

[Five exact responses with no ambiguity about the inner key](GSWOneCircular.md#five-exact-responses-with-no-ambiguity-about-the-inner-key)
conditions on simultaneous injectivity of the
five-response projections used for the corrections.

[Exact inner products in the ordinary input](GSWOneCircular.md#exact-inner-products-in-the-ordinary-input)
permits a fixed number of exact inner products
in the calculation of the quadratic correction.

[Quadratic corrections from high product words](GSWOneCircular.md#quadratic-corrections-from-high-product-words)
bounds the entire quadratic correction using high
words of products of ordinary samples.

[Comparing the outer product with ordinary binary LWE](GSWOneCircular.md#comparing-the-outer-product-with-ordinary-binary-lwe)
removes the uniform reference batch using binary
LWE at the selected dimension.

[A single outer product in a square of wide responses](GSWOneCircular.md#a-single-outer-product-in-a-square-of-wide-responses)
gives an explicit packing using at most 64d²/(k+1)
wide responses and two packed linear forms.

[A packed game at the original LWE modulus](GSWOneCircular.md#a-packed-game-at-the-original-lwe-modulus)
proves the packed comparison at the original modulus
with the exact narrow error sampler.

[Packing many pair equations in one wide response](GSWOneCircular.md#packing-many-pair-equations-in-one-wide-response)
proves a dimension-dependent carry estimate for every
selected digit of a wide LWE equation.

[Keeping low residues in a subset of the columns](GSWOneCircular.md#keeping-low-residues-in-a-subset-of-the-columns)
preserves both statistical bounds using just a subset
of the columns under signed additive transformations.

[Choosing new high bits of both lower and upper rows](GSWOneCircular.md#choosing-new-high-bits-of-both-lower-and-upper-rows)
allows changes to an additional e bits of every mask
and response and gives an averaged cost criterion.

[Completing ordinary lower rows on a fraction of samples](GSWOneCircular.md#completing-ordinary-lower-rows-on-a-fraction-of-samples)
bounds the advantage using the probability of satisfying
the upper phase equations on ordinary inputs.

[Choosing a new upper table after reading both halves](GSWOneCircular.md#choosing-a-new-upper-table-after-reading-both-halves)
bounds the absolute error of the compiled observer even
with a constant upper table.

[Mixing the upper columns after reading the lower table](GSWOneCircular.md#mixing-the-upper-columns-after-reading-the-lower-table)
proves conditional security for invertible combinations
of the hidden carries and affine corrections.

[A unit change in the carry between the two halves](GSWOneCircular.md#a-unit-change-in-the-carry-between-the-two-halves)
gives an exact split into a common lower table and
an upper table with a one-unit change in its carry.

[Ordinary rounded equations for all polynomial tests](GSWOneCircular.md#ordinary-rounded-equations-for-all-polynomial-tests)
proves the ordinary rounded law under binary LWE and
leaves a comparison differing only by the pair term.

[One rounded equation per pair with a shorter response](GSWOneCircular.md#one-rounded-equation-per-pair-with-a-shorter-response)
moves the compiler cutoff and reduces the remaining
game to one rounded response per pair with no auxiliary samples.

[Noiseless quadratic corrections from the ordinary samples](GSWOneCircular.md#noiseless-quadratic-corrections-from-the-ordinary-samples)
proves a security bound for exact quadratic phases
whose coefficients use the ordinary random masks.

[Choosing a correction after reading the ordinary samples](GSWOneCircular.md#choosing-a-correction-after-reading-the-ordinary-samples)
handles corrections chosen after seeing the whole ordinary batch.
Only the score must match in the remaining comparison.

[Which hidden matrix responses admit an affine simulation](GSWOneCircular.md#which-hidden-matrix-responses-admit-an-affine-simulation)
characterizes the affine restriction of a matrix response.
Polynomial lists of these approximations miss almost all full pair phases.

[One noisy linear vector per pair without side inputs](GSWOneCircular.md#one-noisy-linear-vector-per-pair-without-side-inputs)
eliminates the separate ordinary samples from the linear
observation game and proves its unshifted case.

[Restoring the changes outside a hidden block](GSWOneCircular.md#restoring-the-changes-outside-a-hidden-block)
permits all alternating changes outside a hidden block
and leaves one entry per internal pair to compare.

[A full polynomial guarantee with one fixed coordinate](GSWOneCircular.md#a-full-polynomial-guarantee-with-one-fixed-coordinate)
proves the unshifted comparison for all polynomial-size tests
when the auxiliary key has one fixed leading bit.

[Ordinary LWE with noisy linear observations of the same key](GSWOneCircular.md#ordinary-lwe-with-noisy-linear-observations-of-the-same-key)
proves the alternating case for compiled tests and
isolates one coefficient change per auxiliary matrix.

[One bound for every different second key](GSWOneCircular.md#one-bound-for-every-different-second-key)
bounds the compiled score for every unequal pair
using a common error for each first key.

[Two tables with unchanged individual laws](GSWOneCircular.md#two-tables-with-unchanged-individual-laws)
keeps both individual input laws fixed when comparing
one shared secret with two independent secrets.

[Splitting the ordinary samples from the quadratic hints](GSWOneCircular.md#splitting-the-ordinary-samples-from-the-quadratic-hints)
proves the decoupled comparison under binary LWE
and bounds the cost of a second input table.

[A common response for all choices of upper mask digits](GSWOneCircular.md#a-common-response-for-all-choices-of-upper-mask-digits)
keeps all responses fixed during a change to the upper
mask digits, including secret-dependent choices.

[A fixed mask for every inner secret and error tape](GSWOneCircular.md#a-fixed-mask-for-every-inner-secret-and-error-tape)
proves one common mask estimate for every secret,
bounded error tape and stored observer.

[One conditioned bit on the smaller triangular table](GSWOneCircular.md#one-conditioned-bit-on-the-smaller-triangular-table)
reduces arbitrary polynomial observers of the full
key to two genuine tables differing in one secret bit.

[Conditioning the fresh key on one binary coordinate](GSWOneCircular.md#conditioning-the-fresh-key-on-one-binary-coordinate)
equates the goal with indistinguishability after
fixing a single secret coordinate to zero or one.

[Occasional long discussions about upper mask bits](GSWOneCircular.md#occasional-long-discussions-about-upper-mask-bits)
allows exceptions marked by a polynomial test
that rarely accepts an independent uniform key.

[A single test on a full uniform stored key](GSWOneCircular.md#a-single-test-on-a-full-uniform-stored-key)
reduces the exterior allowance to one test of
a full independent uniform stored input.

[A variable allowance for each exterior input](GSWOneCircular.md#a-variable-allowance-for-each-exterior-input)
moves a variable upper bound through the binary
compression together with the observer.

[Mean width on uniform data](GSWOneCircular.md#mean-width-on-uniform-data)
permits a uniform mean error between two tests
with bounded group discussions.

[Adaptive questions only about the top mask digits](GSWOneCircular.md#adaptive-questions-only-about-the-top-mask-digits)
makes the low parts of the selected masks free
in the adaptive group theorem.

[Resampling all low bits of the masks](GSWOneCircular.md#resampling-all-low-bits-of-the-masks)
checks a simultaneous exchange of every low mask
part and the associated error estimate.

[A short list of rows with visible responses](GSWOneCircular.md#a-short-list-of-rows-with-visible-responses)
allows logarithmic groups after all responses
and exterior mask entries are given.

[Adaptive questions with the responses already visible](GSWOneCircular.md#adaptive-questions-with-the-responses-already-visible)
combines the answer limits with ordinary binary
LWE for the internal product columns.

[Fixing all responses before the group tests](GSWOneCircular.md#fixing-all-responses-before-the-group-tests)
fixes the responses in the comparison and
counts the secret bits left inside the mask.

[Adaptive discussions of whole mask and response columns](GSWOneCircular.md#adaptive-discussions-of-whole-mask-and-response-columns)
allows arbitrary questions about each whole column
with a separate bound on its Boolean answers.

[Omitting one group of answers in a decision tree](GSWOneCircular.md#omitting-one-group-of-answers-in-a-decision-tree)
proves the omitted-factor bound for a finite
interaction with a separate budget per group.

[Statistical security from products of complete group tests](GSWOneCircular.md#statistical-security-from-products-of-complete-group-tests)
bounds the original advantage for nonnegative
expansions over disjoint groups of whole columns.

[Counting possibilities when one factor is omitted](GSWOneCircular.md#counting-possibilities-when-one-factor-is-omitted)
bounds a sum of products using one omitted
factor per group.

[Tests of disjoint groups of whole columns](GSWOneCircular.md#tests-of-disjoint-groups-of-whole-columns)
controls the second moment of a joint mask
and response test on a group of columns.

[Adaptive records on high internal products in the original key](GSWOneCircular.md#adaptive-records-on-high-internal-products-in-the-original-key)
checks access only on upper off-diagonal columns
within the chosen set of secret positions.

[A short set for the internal comparison](GSWOneCircular.md#a-short-set-for-the-internal-comparison)
provides explicit lengths and column counts
for the internal comparison.

[Leaving the exterior of a set of positions unrestricted](GSWOneCircular.md#leaving-the-exterior-of-a-set-of-positions-unrestricted)
allows all public and control data outside
the selected internal products.

[A label selecting the observer and the complete columns](GSWOneCircular.md#a-label-selecting-the-observer-and-the-complete-columns)
bounds the error for adaptive column reports
chosen after an arbitrary secret label.

[Counting complete product columns in the stored key](GSWOneCircular.md#counting-complete-product-columns-in-the-stored-key)
counts unrestricted columns directly on the
fresh key, including every same-key public row for free.

[Full public rows and adaptive complete product columns](GSWOneCircular.md#full-public-rows-and-adaptive-complete-product-columns)
proves the adaptive column comparison after an
unrestricted same-key affine observation.

[Choosing the unused rows after seeing a projection of the key](GSWOneCircular.md#choosing-the-unused-rows-after-seeing-a-projection-of-the-key)
bounds missed mask rows selected using the auxiliary
projection of the same secret.

[Adaptive access to complete columns at the statistical cutoff](GSWOneCircular.md#adaptive-access-to-complete-columns-at-the-statistical-cutoff)
gives unconditional security with adaptively chosen
full columns and separate unread bits elsewhere.

[Choosing which columns can be read in full](GSWOneCircular.md#choosing-which-columns-can-be-read-in-full)
bounds the cost of retaining a choice of complete
columns in an adaptive record.

[Unread bits reported on a uniform stored input](GSWOneCircular.md#unread-bits-reported-on-a-uniform-stored-input)
bounds the gap for an adaptive choice of unread bits
with no computational assumption.

[Omitting complete mask rows from the stored key](GSWOneCircular.md#omitting-complete-mask-rows-from-the-stored-key)
reduces the full game to observers omitting prescribed
rows and quantifies the loss for that reduction.

[One changed bit and one product of acceptance probabilities](GSWOneCircular.md#one-changed-bit-and-one-product-of-acceptance-probabilities)
proves an exact equivalence involving one changed
top bit of the first public mask.

[A constant number of views of the first public mask](GSWOneCircular.md#a-constant-number-of-views-of-the-first-public-mask)
uses just the original key and two versions with
one top mask bit changed each.

[Changing one top mask bit in each of a few groups](GSWOneCircular.md#changing-one-top-mask-bit-in-each-of-a-few-groups)
proves an equivalence with one changed mask bit
per group, for arbitrarily slow growth of the group count.

[Selected patterns in the first public mask](GSWOneCircular.md#selected-patterns-in-the-first-public-mask)
retains an equivalence for all observers using
selected changes to one public mask.

[Counting exceptional stored mask patterns](GSWOneCircular.md#counting-exceptional-stored-mask-patterns)
checks the tail bound by counting a fraction
of private bit patterns at fixed remaining data.

[Occasional long conversations about disjoint key data](GSWOneCircular.md#occasional-long-conversations-about-disjoint-key-data)
permits long paths with negligible probability
on the comparison inputs and public coins.

[Averaged local estimates for the original stored key](GSWOneCircular.md#averaged-local-estimates-for-the-original-stored-key)
charges the mean error once per digit comparison
on the sampled compressed experiment.

[Charging an average error in a local estimate](GSWOneCircular.md#charging-an-average-error-in-a-local-estimate)
takes the error on the joint compressed distribution
without multiplying it by the label count.

[Separating selected mask bits from disjoint response products](GSWOneCircular.md#separating-selected-mask-bits-from-disjoint-response-products)
lets the two parties share every other mask bit
and the exposed responses of a disjoint block.

[Local response products against one mask digit](GSWOneCircular.md#local-response-products-against-one-mask-digit)
compares a single bit per selected mask row with
earlier response products internal to those rows.

[A digit estimate with the actual mask bits](GSWOneCircular.md#a-digit-estimate-with-the-actual-mask-bits)
gives the digit estimate with actual mask bits
for arbitrary translations.

[When the first stable block keeps its priority](GSWOneCircular.md#when-the-first-stable-block-keeps-its-priority)
allows a variable number of stable blocks when
resampling the first preserves its selection.

[A fixed count of blocks preserving acceptance](GSWOneCircular.md#a-fixed-count-of-blocks-preserving-acceptance)
uses repeated tests when the number of blocks
preserving acceptance is fixed.

[Moments of conditional block acceptance](GSWOneCircular.md#moments-of-conditional-block-acceptance)
proves a comparison for signed polynomials in
the conditional acceptance probabilities of tests.

[Comparing long mask and response labels](GSWOneCircular.md#comparing-long-mask-and-response-labels)
allows membership in response-dependent lists
of long mask labels for the original fresh family.

[Mask tests with signed response coefficients](GSWOneCircular.md#mask-tests-with-signed-response-coefficients)
handles signed factorizations into polynomial
mask tests without bounding the overall circuit.

[Summarizing a block chosen from the response](GSWOneCircular.md#summarizing-a-block-chosen-from-the-response)
proves security when an arbitrary function of the
full response chooses the block to be summarized.

[A fractional cover of response and secret pairs](GSWOneCircular.md#a-fractional-cover-of-response-and-secret-pairs)
allows incomplete coverage, with the deficit measured
at uniform responses and secrets.

[One truncated phase for many block choices](GSWOneCircular.md#one-truncated-phase-for-many-block-choices)
allows the cost of distinct block choices to be
averaged after undoing each block's own shift.

[Complete rows and scattered pair records](GSWOneCircular.md#complete-rows-and-scattered-pair-records)
gives constant-factor bounds on the number of
complete rows and scattered pairs in stable records.

[Stating the record condition on the original observer](GSWOneCircular.md#stating-the-record-condition-on-the-original-observer)
moves the record condition to the stored observer
and proves the additional gate bound.

[All labels and a constant fraction of the blocks](GSWOneCircular.md#all-labels-and-a-constant-fraction-of-the-blocks)
proves fresh security for a fixed fraction below
half of the blocks in a stable access record.

[Adaptive records for nonzero values](GSWOneCircular.md#adaptive-records-for-nonzero-values)
derives the geometric bound from stable records
and handles mixtures with private coins.

[A fixed probability below one half](GSWOneCircular.md#a-fixed-probability-below-one-half)
uses a weighted sum of differences to handle a fixed
probability of touching each term below one half.

[All block labels and additional complete blocks](GSWOneCircular.md#all-block-labels-and-additional-complete-blocks)
proves security for the original fresh sampler with
one response label per block and certificates for
additional complete blocks.

[Paying once for a whole block of pairs](GSWOneCircular.md#paying-once-for-a-whole-block-of-pairs)
charges one unit per inspected block, with all pairs
outside the packing freely available.

[Packing many blocks of the required size](GSWOneCircular.md#packing-many-blocks-of-the-required-size)
counts pairs in a family of blocks constructed
from affine lines over a prime field.

[A response summary together with selected pair information](GSWOneCircular.md#a-response-summary-together-with-selected-pair-information)
combines short global labels with fractional pair
certificates or bounded signed sums in the fresh game.

[Keeping a response summary fixed during a block average](GSWOneCircular.md#keeping-a-response-summary-fixed-during-a-block-average)
bounds the block average even with a separate
summary computed on the original responses.

[Rare exceptions in the fresh and interval games](GSWOneCircular.md#rare-exceptions-in-the-fresh-and-interval-games)
proves security with certificates on typical inputs
for both reusable samplers.

[Charging exceptions only in the two original games](GSWOneCircular.md#charging-exceptions-only-in-the-two-original-games)
uses the same block comparison on an exception flag
to bound its cost after translations.

[Local certificates restricted to a set of inputs](GSWOneCircular.md#local-certificates-restricted-to-a-set-of-inputs)
bounds mixed differences when certificates need only
work within a prescribed set of inputs.

[Fractional certificates with the reusable interval sampler](GSWOneCircular.md#fractional-certificates-with-the-reusable-interval-sampler)
gives the interval analogue with a separate fractional
certificate at every mask and response.

[Pointwise certificates on the original fresh GSW key](GSWOneCircular.md#pointwise-certificates-on-the-original-fresh-gsw-key)
applies the fractional certificate estimate to the
full fresh GSW key with its same-key public rows.

[Transferring difference bounds through the stored key](GSWOneCircular.md#transferring-difference-bounds-through-the-stored-key)
applies the fresh comparison to signed sums whose
pair sets and error allowances can depend on the mask.

[A certificate using free data and a few extra pairs](GSWOneCircular.md#a-certificate-using-free-data-and-a-few-extra-pairs)
converts a bound on the total pair weight of each
certificate into negligible repeated differences.

[Fractional certificates that can change with the input](GSWOneCircular.md#fractional-certificates-that-can-change-with-the-input)
bounds repeated differences by local fractional
certificates with no requirement to preserve a record.

[Sampling fresh blocks and counting touched pairs](GSWOneCircular.md#sampling-fresh-blocks-and-counting-touched-pairs)
derives a sufficient pair count for each term with
the fresh sampler under two ordinary LWE dimensions.

[Block averages with the original fresh GSW sampler](GSWOneCircular.md#block-averages-with-the-original-fresh-gsw-sampler)
uses the original sampler to transfer security from a
block average to profiles satisfying a rare shift condition.

[A random shift that rarely affects any fixed term](GSWOneCircular.md#a-random-shift-that-rarely-affects-any-fixed-term)
uses repeated averages to bound the effect of one
random shift on a sum of locally invariant functions.

[Adaptive reads approaching the full pair count in the exponent](GSWOneCircular.md#adaptive-reads-approaching-the-full-pair-count-in-the-exponent)
proves the interval comparison after unrestricted mask
reads and adaptive reads of nearly n² pairs in the
exponent.

[Bounded sums computed from the stored key](GSWOneCircular.md#bounded-sums-computed-from-the-stored-key)
allows the approximation error and the sum of
magnitudes to be bounded on average over uniform masks.

[Almost quadratic pair counts with bounded total magnitude](GSWOneCircular.md#almost-quadratic-pair-counts-with-bounded-total-magnitude)
reaches pair counts O(k^(10−c)) for each positive c
with a pointwise polynomial bound on the sum of
absolute values.

[Contraction using two block randomization rates](GSWOneCircular.md#contraction-using-two-block-randomization-rates)
proves an iterated estimate for a pointwise bound on
summand magnitudes, including disjoint cases.

[Choosing the expansion after reading every mask](GSWOneCircular.md#choosing-the-expansion-after-reading-every-mask)
lets the support and coefficients of the expansion
depend arbitrarily on the entire mask matrix.

[Security from limited dependence on pairs in each summand](GSWOneCircular.md#security-from-limited-dependence-on-pairs-in-each-summand)
proves the interval comparison for a profile uniformly
approximated by an unrestricted sum of functions with
limited dependence on pairs.

[Independent randomization at a common rate](GSWOneCircular.md#independent-randomization-at-a-common-rate)
proves that randomizing blocks independently gives
a polynomial whose degree counts the affected blocks.

[Packing the key with blocks that share no pair](GSWOneCircular.md#packing-the-key-with-blocks-that-share-no-pair)
counts how many separate block averages can change
a term involving a prescribed set of pairs.

[Uniform comparison over all other response offsets](GSWOneCircular.md#uniform-comparison-over-all-other-response-offsets)
applies one negligible error to arbitrary response offsets
and every nonempty collection of randomized blocks.

[Testing only the change at a response bit](GSWOneCircular.md#testing-only-the-change-at-a-response-bit)
permits a local rank or communication condition on
the response contrast and a separate test at each
position.

[One reference column per unordered pair](GSWOneCircular.md#one-reference-column-per-unordered-pair)
bounds a simultaneous correction for all levels and
both orientations of each pair using a single
reference column.

[Complete top levels with few omitted response bits](GSWOneCircular.md#complete-top-levels-with-few-omitted-response-bits)
keeps increasingly many top levels and all but a
subpolynomial number of raw response bits in the same
interval-noise game.

[Local parity tables in a complete GSW key](GSWOneCircular.md#local-parity-tables-in-a-complete-gsw-key)
allows the affine comparison to use a parity table
confined to a small block of the original secret.

[An increasing number of complete gadget levels](GSWOneCircular.md#an-increasing-number-of-complete-gadget-levels)
keeps an unbounded number of complete gadget levels
using one fixed reusable interval-noise family.

[Interval noise and affine secret classes](GSWOneCircular.md#interval-noise-and-affine-secret-classes)
extends the comparison for affine messages on classes
of binary secrets to the reusable interval sampler.

[Window summaries in the full fresh game](GSWOneCircular.md#window-summaries-in-the-full-fresh-game)
uses summaries of windows of mask bits under binary
LWE and allows exceptional masks.

[A summary of several mask bits per row](GSWOneCircular.md#a-summary-of-several-mask-bits-per-row)
gives a finite estimate for jointly summarized digits
with an explicit bound on the required savings.

[Summarizing actual bits across a mask column](GSWOneCircular.md#summarizing-actual-bits-across-a-mask-column)
uses rank, communication, or a summary of the actual
mask bits across a column at each affected position.

[Bounding changes in a fully read row](GSWOneCircular.md#bounding-changes-in-a-fully-read-row)
compares two bounds on the decision under mask shifts.
Their mean gap is evaluated on a uniform stored key.

[A separate unused mask row for each block](GSWOneCircular.md#a-separate-unused-mask-row-for-each-block)
uses one designated mask row per block and proves
that disjoint blocks fit the original parameters.

[Selecting one block by disjoint tests](GSWOneCircular.md#selecting-one-block-by-disjoint-tests)
uses efficient disjoint events to select a block. The
probability of selecting none is measured on a uniform input.

[Different hidden blocks for different decisions](GSWOneCircular.md#different-hidden-blocks-for-different-decisions)
separately bounds acceptance and rejection by sums
whose terms can use different hidden blocks.

[Changing the unread rows from bit to bit](GSWOneCircular.md#changing-the-unread-rows-from-bit-to-bit)
lets the unread rows vary with the bit position as
well as the stored input and the column.

[Unread mask entries in individual control columns](GSWOneCircular.md#unread-mask-entries-in-individual-control-columns)
proves security when each relevant column has sufficiently
many unused mask entries, chosen by polynomial circuits.

[Checking for failures using an independent uniform input](GSWOneCircular.md#checking-for-failures-using-an-independent-uniform-input)
moves a collection of checks on the affine experiment
to the uniform input using binary LWE.

[An input-dependent change to the mask](GSWOneCircular.md#an-input-dependent-change-to-the-mask)
constructs a partial injection of mask draws and
charges only the failures under the initial distribution.

[Adaptive mask reads with all responses available](GSWOneCircular.md#adaptive-mask-reads-with-all-responses-available)
averages the row exchanges, removes the failed
decisions and proves negligible advantage for the original
game with all responses accessible.

[Exchanging a mask row and the responses](GSWOneCircular.md#exchanging-a-mask-row-and-the-responses)
transfers the response bound to a mask row
on the part of the secret space where its bit is one.

[A ninth-power allowance for adaptive pair responses](GSWOneCircular.md#a-ninth-power-allowance-for-adaptive-pair-responses)
applies the endpoint estimate at a linear internal
read cutoff and proves negligible advantage for the
original adaptive decision.

[Recording only the endpoints of active reads](GSWOneCircular.md#recording-only-the-endpoints-of-active-reads)
expands the truncated decision by endpoint sets
and proves a Walsh estimate using the two subset tests.

[Testing for a pair with exponentially small error](GSWOneCircular.md#testing-for-a-pair-with-exponentially-small-error)
uses signed subset tests on the rows and columns of
a varying relation, leaving many positions unobserved.

[Security for adaptive reads of pair responses](GSWOneCircular.md#security-for-adaptive-reads-of-pair-responses)
chooses the walk parameters, controls the number
of records and proves negligible advantage for the original
observer with the stated response budget.

[Circuit cost of checking the records](GSWOneCircular.md#circuit-cost-of-checking-the-records)
compiles successive filters by counting the read flags
and applies the projection comparison at a common gate bound.

[Removing a bound on the number of internal reads](GSWOneCircular.md#removing-a-bound-on-the-number-of-internal-reads)
counts internal reads on accepting inputs and
restores the original decision by induction on the filters.

[Truncated decisions in both native games](GSWOneCircular.md#truncated-decisions-in-both-native-games)
transfers the read estimate to both branches and
charges the computational error before expanding the record.

[Recording the GSW pair responses](GSWOneCircular.md#recording-the-gsw-pair-responses)
identifies the genuine GSW view through recorded pair
corrections and proves consistency of its adaptive decisions.

[Walsh coefficients for truncated adaptive reads](GSWOneCircular.md#walsh-coefficients-for-truncated-adaptive-reads)
uses the projection label, selected cells and a
membership bit to bound the truncated Walsh test.

[Consistency of adaptive pair records](GSWOneCircular.md#consistency-of-adaptive-pair-records)
decomposes a truncated adaptive decision into disjoint
records and bounds each consistency test by the walk.

[How many positions the walk needs](GSWOneCircular.md#how-many-positions-the-walk-needs)
proves a locality estimate for the walk using its
recurrence and one newly read position per step.

[Detecting a pair by a walk on lists](GSWOneCircular.md#detecting-a-pair-by-a-walk-on-lists)
proves the contraction estimate from a single marked
pair and applies the finite averaging theorem.

[An averaging estimate for detecting queried pairs](GSWOneCircular.md#an-averaging-estimate-for-detecting-queried-pairs)
bounds an accelerated averaging recurrence using a
quadratic invariant on finite spaces.

[A uniform set with protected pairs](GSWOneCircular.md#a-uniform-set-with-protected-pairs)
averages over permutations to obtain a uniform set
of positions and an exact circular-security criterion.

[Protected pairs in the full stored key](GSWOneCircular.md#protected-pairs-in-the-full-stored-key)
transfers the cover argument to fresh GSW with all
public samples and allows graph selection by the nearby key.

[An arbitrary sparse graph of table changes](GSWOneCircular.md#an-arbitrary-sparse-graph-of-table-changes)
counts disjoint selected pairs and proves a uniform
security bound for arbitrary sparse graphs of changes.

[Changes incident to selected cells](GSWOneCircular.md#changes-incident-to-selected-cells)
bounds changes incident to an adaptive set of selected
cells, and charges the uncovered probability for a fixed graph.

[Affine changes to a table chosen by short advice](GSWOneCircular.md#affine-changes-to-a-table-chosen-by-short-advice)
controls affine changes in the upper digits with
a short label selecting the observer and the change.

[One changed response per pair of independent symbols](GSWOneCircular.md#one-changed-response-per-pair-of-independent-symbols)
writes the smaller table as a sum of selected entries
with exactly one marked cell per block pair.

[A smaller table against ordinary equations on the same key](GSWOneCircular.md#a-smaller-table-against-ordinary-equations-on-the-same-key)
transfers security from a signed table comparison
with no auxiliary samples, allowing hidden sparse keys.

[Independent choices in disjoint blocks](GSWOneCircular.md#independent-choices-in-disjoint-blocks)
proves the transfer for a product distribution with
one secret position per block.

[The original fresh key with a uniform sparse secret](GSWOneCircular.md#the-original-fresh-key-with-a-uniform-sparse-secret)
proves sparse zero pseudorandomness and gives a
sufficient uniform sparse instance of the original game.

[Public randomization of a fixed fresh key](GSWOneCircular.md#public-randomization-of-a-fixed-fresh-key)
uses public bit flips to compare any fixed fresh
self-encryption with the uniform-secret average.

[Signed response changes on a smaller random set](GSWOneCircular.md#signed-response-changes-on-a-smaller-random-set)
uses sign corrections and projected counts to reduce
the random set to the next even size at least 3(k+1).

[Fresh messages at distance twice the scale](GSWOneCircular.md#fresh-messages-at-distance-twice-the-scale)
reduces the number of random flips in the nearby-key
comparison to 2(k+1) while increasing the advice budget.

[A projected energy bound for general labels](GSWOneCircular.md#a-projected-energy-bound-for-general-labels)
prices arbitrary labeled fresh comparisons by a
projected sum of squares and a mean decoding error.

[Shorter prefixes from the low-bit estimate](GSWOneCircular.md#shorter-prefixes-from-the-low-bit-estimate)
uses concentration during compression to shorten
the prefix for the modular comparison.

[Low bits suffice for the overlap comparison](GSWOneCircular.md#low-bits-suffice-for-the-overlap-comparison)
proves a simultaneous tail bound and replaces each
count by a shorter modular linear form.

[A signed comparison on the short secret alone](GSWOneCircular.md#a-signed-comparison-on-the-short-secret-alone)
reduces the remaining signed comparison to a
uniform h-bit secret with d counts on its own positions.

[One smaller column per unordered pair in the prefix](GSWOneCircular.md#one-smaller-column-per-unordered-pair-in-the-prefix)
uses one lower-modulus column per unordered pair,
with a common compressed base in the two branches.

[Retaining only the internal upper pairs with overlap counts](GSWOneCircular.md#retaining-only-the-internal-upper-pairs-with-overlap-counts)
leaves a comparison on the high off-diagonal columns
in a prefix with d overlap counts and exterior bits.

[Replacing the same-key public rows by overlap counts](GSWOneCircular.md#replacing-the-same-key-public-rows-by-overlap-counts)
uses the joint batch estimate to reduce the full game
to the original controls with count-dependent public input.

[Keeping a whole batch during a second comparison](GSWOneCircular.md#keeping-a-whole-batch-during-a-second-comparison)
bounds a joint comparison by the side experiment with
one binary overlap count per compressed coordinate.

[Uniform comparison at a fixed translation](GSWOneCircular.md#uniform-comparison-at-a-fixed-translation)
proves the independent-word comparison at every fixed
translation and isolates its remaining gap on genuine keys.

[Independent residue words for the upper changes](GSWOneCircular.md#independent-residue-words-for-the-upper-changes)
proves an additive equivalence with independent words of
explicit lengths indexed by the seed subsets.

[Exact shifts from higher seed moments](GSWOneCircular.md#exact-shifts-from-higher-seed-moments)
characterizes the full group of grid shifts by freely
prescribed integer moments on the larger subsets.

[The fourth level up to one bit per five-element subset](GSWOneCircular.md#the-fourth-level-up-to-one-bit-per-five-element-subset)
retains the fourth level modulo a shared set of bits and
proves an exact reconstruction bound for that level.

[Local ranks after removing small pair signals](GSWOneCircular.md#local-ranks-after-removing-small-pair-signals)
keeps every low-level word while localizing the rank
condition to the integer relations of a translated class.

[Integer relations on a translated parity grid](GSWOneCircular.md#integer-relations-on-a-translated-parity-grid)
identifies the moments of a translated parity grid and
proves a common formula for the first unresolved digit.

[Local ranks on secret classes](GSWOneCircular.md#local-ranks-on-secret-classes)
bounds the original advantage when local ranks and
conditional collision probabilities have a small weighted sum.

[Uniform shifts from the relations on a secret class](GSWOneCircular.md#uniform-shifts-from-the-relations-on-a-secret-class)
proves the shifted game secure for unrestricted polynomial
tests and identifies the gap to the original key.

[Integer relations on arbitrary secret classes](GSWOneCircular.md#integer-relations-on-arbitrary-secret-classes)
lifts additive observations on arbitrary secret classes and
bounds the cost of rounding using the existing fresh errors.

[Hamming distance in the translated pair](GSWOneCircular.md#hamming-distance-in-the-translated-pair)
proves the paired comparison for polynomial advice and
Hamming distances from (k+1)² to n−(k+1)².

[Conditioning the fresh key on a Hamming sphere](GSWOneCircular.md#conditioning-the-fresh-key-on-a-hamming-sphere)
uses the middle layer of a random block for fresh GSW with
a known nearby message and for a change on internal pairs.

[Two correlated binary keys on transposed masks](GSWOneCircular.md#two-correlated-binary-keys-on-transposed-masks)
proves the exact transpose result for any coupling of uniform
keys and the translated result with separate entropy bounds.

[Paired LWE with prior information on the common binary secret](GSWOneCircular.md#paired-lwe-with-prior-information-on-the-common-binary-secret)
bounds the absolute conditional error for paired transposes
with arbitrary prior information subject to a collision bound.

[Approximations on individual keys and absolute conditional error](GSWOneCircular.md#approximations-on-individual-keys-and-absolute-conditional-error)
handles polynomial approximations on individual transcripts
and bounds the absolute gap before averaging over binary keys.

[Extrapolation from signed changes on internal pairs](GSWOneCircular.md#extrapolation-from-signed-changes-on-internal-pairs)
extends the signed shifts through one quarter of the indices.
A low-degree approximation to the resulting curve suffices for
the unmodified key.

[Changing only responses on a small random set of pairs](GSWOneCircular.md#changing-only-responses-on-a-small-random-set-of-pairs)
bounds the full fresh game with one random shift on internal
pairs and identifies the remaining comparison to the exact game.

[A fresh GSW message within a linear number of flips](GSWOneCircular.md#a-fresh-gsw-message-within-a-linear-number-of-flips)
bounds the fresh GSW gap after a sparse change of the control
message and isolates the exact effect of that change.

[Lists of control messages for each secret](GSWOneCircular.md#lists-of-control-messages-for-each-secret)
derives stored GSW message security with a guessing bound
and reduces the original game to high products within a block.

[Fresh LWE with average conditional collision entropy](GSWOneCircular.md#fresh-lwe-with-average-conditional-collision-entropy)
uses a weighted Walsh estimate to allow arbitrary noisy advice
about a binary secret in the stored LWE game.

[Shared relative words on a sublinear block](GSWOneCircular.md#shared-relative-words-on-a-sublinear-block)
combines reusable correctness with a security criterion that
only limits interaction between selected mask rows and a small
block of high product columns.

[One row bit for each unordered pair](GSWOneCircular.md#one-row-bit-for-each-unordered-pair)
groups the high columns by a common reference and sets the
other columns first.

[A separate block at each column digit](GSWOneCircular.md#a-separate-block-at-each-column-digit)
moves all exterior terms into an affine mask change and
counts the exterior strings in a squared Walsh estimate.

[A separate communication bound for each selected mask row](GSWOneCircular.md#a-separate-communication-bound-for-each-selected-mask-row)
splits off one row at a time and charges one bit for the
intersection with the changing column.

[Choosing the pivotal row independently of the product](GSWOneCircular.md#choosing-the-pivotal-row-independently-of-the-product)
bounds the probability that every candidate bit is zero
and sums the individual row estimates.

[A disjoint row and column in the original mask](GSWOneCircular.md#a-disjoint-row-and-column-in-the-original-mask)
isolates the interaction between one row of earlier offsets
and a single digit increment in a different column.

[A pivotal mask row and one column increment](GSWOneCircular.md#a-pivotal-mask-row-and-one-column-increment)
uses one mask row to handle the other offsets in a
single-column comparison while the entire response stays fixed.

[Interaction with three fully visible levels](GSWOneCircular.md#interaction-with-three-fully-visible-levels)
combines the three-level theorem with communication about
the remaining changes to both mask rows and responses.

[Rank bounds inside an injectively encoded class](GSWOneCircular.md#rank-bounds-inside-an-injectively-encoded-class)
compares shifts on any injective encoding of t free bits and
allows the two shifts to differ even at the all-zero secret.

[A count vector for each fixed secret](GSWOneCircular.md#a-count-vector-for-each-fixed-secret)
bounds the size of a common auxiliary observation by
counting overlaps with d binary vectors.

[Interactive access after fixing relative words in every mask row](GSWOneCircular.md#interactive-access-after-fixing-relative-words-in-every-mask-row)
varies both the mask rows and the responses within the kernel
of the existing map that retains all relative words.

[A rank estimate with both kinds of shifts restricted](GSWOneCircular.md#a-rank-estimate-with-both-kinds-of-shifts-restricted)
bounds the sum over secrets by four times the real rank
on one restricted set of mask and response inputs.

[Choosing dense queries after all affine columns](GSWOneCircular.md#choosing-dense-queries-after-all-affine-columns)
charges the first observation once and retains a library of
up to 2^k measurements at the full quartic depth.

[Quartic adaptive queries of dense response words](GSWOneCircular.md#quartic-adaptive-queries-of-dense-response-words)
extends the statistical quartic-depth bound from individual
coordinates to arbitrary adaptive additive measurements.

[Noise retained by arbitrary additive measurements](GSWOneCircular.md#noise-retained-by-arbitrary-additive-measurements)
identifies a generating set among the original columns and
uses the error distribution on just those coordinates.

[How many shifts can have large advantage](GSWOneCircular.md#how-many-shifts-can-have-large-advantage)
allows an arbitrary set of common translations and preserves
the additive approximation error at the original point.

[A common shift of the real and zero responses](GSWOneCircular.md#a-common-shift-of-the-real-and-zero-responses)
combines the real and zero response profiles before measuring
how many linearly independent translates remain.

[Conditional response ranks with a same-secret hint](GSWOneCircular.md#conditional-response-ranks-with-a-same-secret-hint)
combines the statistical profile estimate with binary LWE for
a genuine same-secret observation before the quadratic columns.

[A statistical bound at both fresh phases](GSWOneCircular.md#a-statistical-bound-at-both-fresh-phases)
bounds the exact full advantage at its two target shifts by
mean real rank after averaging all masks and fresh errors.

[Orthogonal averages over every row assignment](GSWOneCircular.md#orthogonal-averages-over-every-row-assignment)
bounds mean square over a uniform shift for every test using
orthogonal conditional expectations over mask rows.

[A polynomial observer separating the row criteria](GSWOneCircular.md#a-polynomial-observer-separating-the-row-criteria)
separates the two row criteria with a concrete polynomial
observer of exactly zero advantage.

[Exact balance of the two response coordinates](GSWOneCircular.md#exact-balance-of-the-two-response-coordinates)
proves exact cancellation for balanced response tables and a
statistical error estimate for imperfect balance.

[Two conditional means at a single row](GSWOneCircular.md#two-conditional-means-at-a-single-row)
uses random shifts on one prescribed row to reduce the test
to its two conditional means.

[Signed mixtures before the rank estimate](GSWOneCircular.md#signed-mixtures-before-the-rank-estimate)
controls signed mixtures of translated tests with a single
rank bound on the result.

[Two directions at one prescribed mask row](GSWOneCircular.md#two-directions-at-one-prescribed-mask-row)
allows a prescribed mask row and charges separately for two
translation directions according to its secret bit.

[An absolute comparison for two independent keys](GSWOneCircular.md#an-absolute-comparison-for-two-independent-keys)
bounds the absolute error for each choice from an exponential
menu of translated tests using two independent secrets.

[Real rank under single mask-row translations](GSWOneCircular.md#real-rank-under-single-mask-row-translations)
reverses the order of the projection comparison to prove a rank
criterion under single mask-row translations.

[A hard threshold across all response words](GSWOneCircular.md#a-hard-threshold-across-all-response-words)
uses the endpoint tests to cover a high bit of a sum across
all responses, including mask-selected weights and an offset.

[Two endpoint tests for a cyclic high bit](GSWOneCircular.md#two-endpoint-tests-for-a-cyclic-high-bit)
establishes an elementary cyclic smoothing lemma for
an arbitrary Boolean function of a high bit.

[Smooth linear measurements chosen by the mask](GSWOneCircular.md#smooth-linear-measurements-chosen-by-the-mask)
constructs polynomial covers for smooth measurements of
all response words with arbitrary dependence on invariant data.

[A polynomial cover of linked shifts](GSWOneCircular.md#a-polynomial-cover-of-linked-shifts)
obtains reconstruction from a large class of shifts and
allows the number of classes to vary over masks.

[Approximating the linked-shift matrices](GSWOneCircular.md#approximating-the-linked-shift-matrices)
derives signed reconstruction from entrywise matrix
approximation, with an explicit square-root rank cost.

[Signed reconstruction to polynomial accuracy](GSWOneCircular.md#signed-reconstruction-to-polynomial-accuracy)
replaces exact translation rank by approximate reconstruction
from a signed average of the observer’s own linked shifts.

[An observer criterion along linked shifts](GSWOneCircular.md#an-observer-criterion-along-linked-shifts)
bounds the needed translation rank by a matrix of observer
acceptances under linked shifts to off-diagonal high levels.

[Variance confined to the high quadratic shifts](GSWOneCircular.md#variance-confined-to-the-high-quadratic-shifts)
bounds the conditional variance on doubled shifts and
reduces the real-versus-zero goal to the value at zero within
this smaller group.

[Balancing correlated quadratic shifts](GSWOneCircular.md#balancing-correlated-quadratic-shifts)
proves a two-evaluation comparison for opposite changes in the
linked quadratic shifts, with selection by the sum of the secrets.

[Shifts confined to distinct quadratic pairs](GSWOneCircular.md#shifts-confined-to-distinct-quadratic-pairs)
separates the high off-diagonal quadratic part from the other
responses and verifies the shared shift and fresh noise estimates.

[Translation rank averaged over masks](GSWOneCircular.md#translation-rank-averaged-over-masks)
recovers the original game under a mean rank bound on
response translations, allowing the observer to depend on
the entire mask.

[Mean square over all response shifts](GSWOneCircular.md#mean-square-over-all-response-shifts)
proves a conditional variance bound for every polynomial
circuit on the original stored format, with the original
decision problem recovered at zero shift.

[Two fresh responses at one common mask](GSWOneCircular.md#two-fresh-responses-at-one-common-mask)
establishes binary LWE security for the difference
of two independently keyed responses to one mask, including
public columns. The two keys are auxiliary to the single-key game.

[Binary LWE conditioned on the sum of two secrets](GSWOneCircular.md#binary-lwe-conditioned-on-the-sum-of-two-secrets)
bounds the average absolute conditional gap for ordinary
LWE when a circuit is chosen from the coordinatewise sum
of the hidden secret and a fresh independent binary secret.

[Exceptions depending on the full zero mask](GSWOneCircular.md#exceptions-depending-on-the-full-zero-mask)
establishes a squared-error criterion on the ordinary
zero table, allowing high-rank errors
on exceptional sets that vary with the mask.

[Approximation by randomized protocols on zero samples](GSWOneCircular.md#approximation-by-randomized-protocols-on-zero-samples)
uses a separate rank bound after each fixing of shared
randomness. A negligible mean gap in the independent experiment
also suffices between upper and lower approximations.

[Rank and interaction on ordinary zero samples](GSWOneCircular.md#rank-and-interaction-on-ordinary-zero-samples)
proves negligible advantage for a polynomial observer
when its ordinary zero test has rank at most 2^(n−g−3k−1).
An interactive protocol with this many leaves suffices.

[One projection condition on an ordinary zero test](GSWOneCircular.md#one-projection-condition-on-an-ordinary-zero-test)
reduces the full fresh advantage to the change caused by
forcing one projection equality on the ordinary zero test table.

[Identical responses in both branches](GSWOneCircular.md#identical-responses-in-both-branches)
reduces the full fresh comparison under native binary LWE
to a change in one mask row. Every response agrees pointwise
and has a common honest zero opening with independent noise.

[Planting a second key from an arbitrary class](GSWOneCircular.md#planting-a-second-key-from-an-arbitrary-class)
bounds the effect of conditioning the second secret
on an arbitrary label before forcing projection equality.

[Fresh zero responses and a single translated mask row](GSWOneCircular.md#fresh-zero-responses-and-a-single-translated-mask-row)
proves an equivalence with a one-row comparison under
native binary LWE. Both branches sample the second secret uniformly
and use the same genuine fresh response law.

[A coupling to a uniform second secret](GSWOneCircular.md#a-coupling-to-a-uniform-second-secret)
gives the exact second-secret marginal and a quantitative
bound on conditioning the projection, even for short labels.

[A full stored key with simultaneous zero openings](GSWOneCircular.md#a-full-stored-key-with-simultaneous-zero-openings)
compares the genuine stored key with an experiment where
every output can be opened under its source secret and also as an
ordinary zero batch under at least 2^(n−g−2) other binary secrets.

[A common noise event for all candidate secrets](GSWOneCircular.md#a-common-noise-event-for-all-candidate-secrets)
uses two endpoint tests to control every bounded vector
shift of the same noise draw at once.

[Many projection collisions with the opposite bit](GSWOneCircular.md#many-projection-collisions-with-the-opposite-bit)
gives a high probability lower bound on the number of
alternative keys with the opposite bit at a chosen pivot
and exactly the same short projection.

[Interleaved queries on growing groups of orientation bits](GSWOneCircular.md#interleaved-queries-on-growing-groups-of-orientation-bits)
permits arbitrary Boolean predicates of a group of
orientation bits. Groups grow with the security parameter,
and the reader can return to them in any order.

[Adaptive reports with rectangular answer classes](GSWOneCircular.md#adaptive-reports-with-rectangular-answer-classes)
turns interleaved questions on separate words into
reports with few possible classes at each input.

[Nearly n adaptive answers from a linear number of questions](GSWOneCircular.md#nearly-n-adaptive-answers-from-a-linear-number-of-questions)
lets the observer ask nearly n questions adaptively from
a fixed multiple of n arbitrary Boolean questions about the
orientation bits. The functions need no independence.

[Report classes with variable numbers of completions](GSWOneCircular.md#report-classes-with-variable-numbers-of-completions)
handles arbitrary report classes in the projected
comparison, including classes whose sizes depend on the input.

[Adaptive queries after a nonlinear change of coordinates](GSWOneCircular.md#adaptive-queries-after-a-nonlinear-change-of-coordinates)
allows any reversible encoding of the orientation bits,
chosen from an exponential family, followed by adaptive reads
of all but a vanishing fraction of the encoded bits.

[Subset sums after an arbitrary injective encoding](GSWOneCircular.md#subset-sums-after-an-arbitrary-injective-encoding)
gives a high moment bound for all injections of u bits
into n bits, including nonlinear maps.

[An exact bound for biased Hamming levels](GSWOneCircular.md#an-exact-bound-for-biased-hamming-levels)
removes a factor of two per row from a counting estimate
for adaptive disclosure.

[Unrestricted report counts for actual marker bits](GSWOneCircular.md#unrestricted-report-counts-for-actual-marker-bits)
removes the report count condition for actual markers with
a larger, still vanishing, unread fraction.

[Adaptive shift requests without counting reports](GSWOneCircular.md#adaptive-shift-requests-without-counting-reports)
allows any number of reports if a threshold test on the
reported positions has polynomial-size circuits.

[Certificates only on accepting completions](GSWOneCircular.md#certificates-only-on-accepting-completions)
uses adaptive certificates on the support of the translated
acceptance function. Rejections need no certificate.

[Adaptive access to the actual marker bits](GSWOneCircular.md#adaptive-access-to-the-actual-marker-bits)
proves security with adaptive requests for the actual marker
bits, with polynomial average report count.

[Choosing the unread shift bits after seeing the batch](GSWOneCircular.md#choosing-the-unread-shift-bits-after-seeing-the-batch)
bounds observers choosing their unread positions after seeing
the full shifted key, subject to an average count of reports.

[Disclosing random shifts of the control masks](GSWOneCircular.md#disclosing-random-shifts-of-the-control-masks)
proves a two-way reduction to disclosing the actual shifts
versus an independent copy. It bounds adaptive partial
disclosure under binary LWE.

[One missing mask bit per selected control](GSWOneCircular.md#one-missing-mask-bit-per-selected-control)
allows all responses, the full public key and a polynomial-range
summary of the ⌊55k/2⌋ omitted control-mask bits.

[Leaving only the order of cross-pair gadget slots unresolved](GSWOneCircular.md#leaving-only-the-order-of-cross-pair-gadget-slots-unresolved)
keeps every slot in place except interactions between distinct
selected pairs. At most ⌊55k/2⌋ bits restore every position.

[Adaptive requests for names in a complete collection of controls](GSWOneCircular.md#adaptive-requests-for-names-in-a-complete-collection-of-controls)
allows arbitrary access to all public rows and the unordered
collection of complete control ciphertexts, then adaptive
requests for nearly n positions.

[Adaptive access with a linear number of positions left unread](GSWOneCircular.md#adaptive-access-with-a-linear-number-of-positions-left-unread)
permits efficient adaptive requests for all but 55k positions
under binary LWE at twice the word width. At the native LWE
dimension leave (k+1)³ unread. Both results include reusable
correctness.

[Circuit bounds for the adaptive assignment](GSWOneCircular.md#circuit-bounds-for-the-adaptive-assignment)
derives polynomial-size simulations on the original GSW
view from circuits for the reader and its addresses and
report.

[Assigning the rows as an adaptive reader requests them](GSWOneCircular.md#assigning-the-rows-as-an-adaptive-reader-requests-them)
covers adaptive requests for all but 6(u+k) positions given
efficient simulation and a report pairing unused positions.
The responses, public rows and unordered control rows remain
available throughout.

[Changing the row assignment separately for each secret](GSWOneCircular.md#changing-the-row-assignment-separately-for-each-secret)
lets the proof rearrange the whole input for each secret while
preserving the LWE residual. An ordered matching reported from
the actual input gives a way to bound the missed probability.

[Adaptive access to almost half the control row positions](GSWOneCircular.md#adaptive-access-to-almost-half-the-control-row-positions)
proves security from native binary LWE for adaptive queries of
any fixed fraction below half the row positions, on top of the
unordered rows, public samples and responses. The tree for the
order queries can vary with the unordered data.

[Exponential rank for permutations of the control rows](GSWOneCircular.md#exponential-rank-for-permutations-of-the-control-rows)
allows an exponential rank bound on the reaction to permuting
the control-mask rows. The ordering can use different permutations
in different columns, and the rank is measured after averaging
over an arbitrary distribution on admissible orders.

[Choosing row groups after seeing all responses](GSWOneCircular.md#choosing-row-groups-after-seeing-all-responses)
lets the mask groups and order summary depend on all the
responses. The bound permits a negligible fraction of exceptions
under the uniform law on response vectors.

[A nonlinear summary of all the missing order bits](GSWOneCircular.md#a-nonlinear-summary-of-all-the-missing-order-bits)
proves security with the exact order count of the mask
arrays. A polynomial number of possible labels can depend
on all the order bits, the public data and designated masks.

[One missing order bit per binary LWE coordinate](GSWOneCircular.md#one-missing-order-bit-per-binary-lwe-coordinate)
proves a binary LWE bound for groups of mask row pairs
that exchange together. At twice the word width the original
key can be recovered with at most 9k further bits. Which
orders remain unknown matters to this bound.

[One hidden exchange among all input bits](GSWOneCircular.md#one-hidden-exchange-among-all-input-bits)
shows that a single hidden exchange between uniform input
positions characterizes real-key pseudorandomness without
increasing gate count. This leaves the single exchange to prove.

[Exchanging two words or two bits in one column](GSWOneCircular.md#exchanging-two-words-or-two-bits-in-one-column)
proves that hiding a single swap of two specified mask entries
or their highest bits is equivalent to real-key pseudorandomness.
Under native binary LWE either swap criterion is equivalent
to circular security. The swap comparison remains open.

[A linear number of order bits for the entire key](GSWOneCircular.md#a-linear-number-of-order-bits-for-the-entire-key)
proves security when 30k disjoint pairs of control mask rows
have hidden order. The order is common to every control column.
This assumes binary LWE with secret length twice the word width
and leaves all public rows intact.

[Every mask value with a linear number of unordered pairs per column](GSWOneCircular.md#every-mask-value-with-a-linear-number-of-unordered-pairs-per-column)
proves statistical security after sorting 39k + 36 pairs
of mask words per control column. It also allows adaptive
questions about their order with a larger linear number of pairs.
This result has no computational assumption.

[The optimal error on a typical permutation orbit](GSWOneCircular.md#the-optimal-error-on-a-typical-permutation-orbit)
equates the advantage on the original fresh key to the optimal
joint approximation error on a typical orbit, up to a negligible
mean absolute difference. This gives an equivalent criterion for
any polynomial-size observer. The required approximations for
unrestricted observers remain open.

[Randomized bounds on each order of the upper rows](GSWOneCircular.md#randomized-bounds-on-each-order-of-the-upper-rows)
allows randomized upper and lower approximations for each
fixed batch. The finite error in the projected experiment is
at most 2^(−k) plus twice the uniform tolerance and the mean
width of the two bounds.

[Permuting the upper mask rows of one stored batch](GSWOneCircular.md#permuting-the-upper-mask-rows-of-one-stored-batch)
bounds the rank needed inside the permutations of a single batch.
A protocol sharing the unordered upper mask rows, all low digits
and all responses can exchange nearly n bits.

[Average response rank within row permutations](GSWOneCircular.md#average-response-rank-within-row-permutations)
allows a different response space at each target and each
multiset of projection rows within a partition. It suffices
to bound the average of their ranks.

[A shrinking band for the original stored observer](GSWOneCircular.md#a-shrinking-band-for-the-original-stored-observer)
gives an equivalent fresh-key goal under binary-secret LWE.
The averaged response can be restricted to Walsh coefficients
whose nth roots lie in an interval shrinking to exp(1/2)/2.
The contribution in that interval remains open.

[Orientation summaries with a separate rank bound for each batch](GSWOneCircular.md#orientation-summaries-with-a-separate-rank-bound-for-each-batch)
adds a rank test on each batch separately. A summary of the
orientations may depend on all the public samples and selected
controls. The final decision may also read the entire normalized
key.

[Coverage of an approximate affine table on a set of keys](GSWOneCircular.md#coverage-of-an-approximate-affine-table-on-a-set-of-keys)
proves that a simultaneous fit to all pair products within the
fresh noise radius at one specified level has negligible probability
for encodings of polynomial projection cost. This is a limit on the
affine proof method.

[Three complete levels for every pair in the same observation](GSWOneCircular.md#three-complete-levels-for-every-pair-in-the-same-observation)
adds simultaneous access to the highest three levels of every
ordered pair. It also gives an equivalent remaining comparison
for unrestricted observers, involving one correction per unordered
pair.

[Concentration of the conditional gap for every observer](GSWOneCircular.md#concentration-of-the-conditional-gap-for-every-observer)
proves concentration around the actual advantage for every
polynomial-size observer. It suffices to find enough projection
values with a small conditional gap. The size of this gap in
general remains open.

[Choosing a compatible secret after reporting the projection](GSWOneCircular.md#choosing-a-compatible-secret-after-reporting-the-projection)
allows a public matrix and target to be fixed first in both
branches. It gives a sufficient estimate at compatible secrets
for observers of the original key.

[The signed projection and rare long protocols](GSWOneCircular.md#the-signed-projection-and-rare-long-protocols)
gives an equivalent comparison for all polynomial observers.
A bound on the probability of long conversations under independent
inputs suffices for one class of these observers.

[Grouping all orientation bits after seeing the key](GSWOneCircular.md#grouping-all-orientation-bits-after-seeing-the-key)
proves security for observers using the entire normalized key
and exact counts of orientation bits in groups chosen by that
key. The general theorem permits interactive queries.

[Varying the LWE dimension in the orientation comparison](GSWOneCircular.md#varying-the-lwe-dimension-in-the-orientation-comparison)
makes the projection length depend on the assumed binary LWE
dimension while retaining the complete fresh-key distribution.

[A sharper bound for biased Hamming levels](GSWOneCircular.md#a-sharper-bound-for-biased-hamming-levels)
sharpens the Hamming-level estimate used for interactive
communication. It permits a larger cost per orientation bit
at the same moment size.

[Two logarithmic factors in the read bound](GSWOneCircular.md#two-logarithmic-factors-in-the-read-bound)
proves adaptive read bounds of order κᵐ log² κ under binary
LWE, with m equal to 10, 12 or 13 depending on the assumed
secret dimension. These are restrictions on the observer.

[Adaptive word queries with exceptions](GSWOneCircular.md#adaptive-word-queries-with-exceptions)
bounds the advantage under binary LWE when each accepting
query path has few exceptions to the column budget. Each
query can ask an arbitrary function of one mask word.

[Selecting a block after reading the key](GSWOneCircular.md#selecting-a-block-after-reading-the-key)
proves an adaptive selection bound under binary LWE.
Only accepting inputs need a suitable block. A separate
local comparison is required for each selected test.

[Finding a block after discarding flagged pairs](GSWOneCircular.md#finding-a-block-after-discarding-flagged-pairs)
constructs polynomially many candidate blocks for the
LWE comparison. A single list covers all graphs satisfying
a relaxed sparsity condition.

[Repeated queries about single mask words](GSWOneCircular.md#repeated-queries-about-single-mask-words)
proves statistical security for adaptive reads of any
function of one mask word at a time, with order n log k
answer bits per control column. This retains the original
key distribution without a computational assumption.

[Averaging two offsets in one response](GSWOneCircular.md#averaging-two-offsets-in-one-response)
connects word protocols to the one-column condition for
the full stored-key comparison. Two small offsets reduce
the cost of summing characters.

[Questions about individual mask words](GSWOneCircular.md#questions-about-individual-mask-words)
formalizes adaptive queries about mask words. A per-word
character estimate yields a bound on the signed response
of a transcript with a bit budget.

[Reading all orientations with arbitrary state updates](GSWOneCircular.md#reading-all-orientations-with-arbitrary-state-updates)
proves security under native binary LWE for arbitrary
read-once state updates on the orientation bits, up to
a state count growing as k^(3/8). The stronger theorem
allows the next group of bits to depend on earlier outcomes.

[Estimating the effect of an arbitrary state update](GSWOneCircular.md#estimating-the-effect-of-an-arbitrary-state-update)
proves a one-block estimate for w possible states with
arbitrary transitions. It controls the average over a row
by character orthogonality.

[Permutation programs reading every orientation](GSWOneCircular.md#permutation-programs-reading-every-orientation)
proves fresh-key security under native binary LWE for observers
whose dependence on orientations uses a read-once permutation
branching program. All orientations can be read and the
state bound tends to infinity.

[Choosing among many long parity lists](GSWOneCircular.md#choosing-among-many-long-parity-lists)
gives a security theorem for adaptive choices from a collection
of long parity lists. Under native binary LWE, a second theorem
reduces the unrestricted case to the contribution of the
uncovered Walsh coefficients.

[Counting adaptive mask reads only on acceptance](GSWOneCircular.md#counting-adaptive-mask-reads-only-on-acceptance)
gives security under binary LWE for adaptive reads counted only
on accepting paths. The count has a logarithmic gain over the
previous native total budget for direct reads. The decision
and each heavy-pair flag may have arbitrary polynomial size.

[A signed sum on every control column](GSWOneCircular.md#a-signed-sum-on-every-control-column)
extends the signed comparison from the half shift to the whole
stored key. It gives statistical security when each control
column satisfies the signed decomposition bound.

[Adding the response bounds over signed sums](GSWOneCircular.md#adding-the-response-bounds-over-signed-sums)
allows a different mask view for each term in the acceptance
probability. The cost depends on the total absolute weight at a
single input. Disjoint accepting events have weight at most one.

[Degree fourteen for the original fresh sampler](GSWOneCircular.md#degree-fourteen-for-the-original-fresh-sampler)
combines reusable correctness with a full stored-key comparison
under `Hard PrecisionGates.twoWidths`. The dimension 2(k+1)²
belongs to the LWE assumption. The encryption key retains its
original length 2(k+1)⁵. The comparison for arbitrary
polynomial gate counts remains open.

[A bit allowance for each mask column](GSWOneCircular.md#a-bit-allowance-for-each-mask-column)
gives a statistical comparison at the original fresh
parameters. The bit allowance applies to masks of control
columns and leaves the public rows and responses available.

[How unread mask bits smooth a response](GSWOneCircular.md#how-unread-mask-bits-smooth-a-response)
bounds a half-modulus change by 2⁻ᵏ when enough active rows
omit the same mask bit. This estimate holds at fixed secret
and fixed noise.

[Gate budget for the three-word test](GSWOneCircular.md#gate-budget-for-the-three-word-test)
bounds the full conversion by an explicit polynomial in k
and the original gate budget for all sufficiently large k.

[One auxiliary equation in two bits](GSWOneCircular.md#one-auxiliary-equation-in-two-bits)
gives a two-sided estimate for a specific observer on three
native words. Under binary LWE the remaining comparison is
equivalent to full fresh GSW security. It remains open.

[Using an independent offset for rounding](GSWOneCircular.md#using-an-independent-offset-for-rounding)
preserves the extraction estimate when a single random
column supplies the offset independently of the source.
The input may now consist of just one column.

[Mixing a short table with several bits per coefficient](GSWOneCircular.md#mixing-a-short-table-with-several-bits-per-coefficient)
gives a finite extraction and rounding bound at power-of-two
moduli. The comparison allows a further translation chosen
from the same public input table.

[Common bounds on individual Walsh amplitudes](GSWOneCircular.md#common-bounds-on-individual-walsh-amplitudes)
gives an observer criterion for the full fresh key under
`Hard dimension`. One can check the criterion using only the
paired acceptance probabilities on each normalized view.

[Matching amplitudes at a single frequency](GSWOneCircular.md#matching-amplitudes-at-a-single-frequency)
bounds a second truncation error for arbitrary observers.
Only a signed average over intermediate coefficients that match
the scale of the random character remains open.

[Adaptive parity queries up to half the dimension](GSWOneCircular.md#adaptive-parity-queries-up-to-half-the-dimension)
proves a bound for the original stored GSW key under
`Hard dimension` if each normalized response admits an adaptive
parity tree of depth at most (n − o(n))/2. Each tree may depend
on the entire normalized view.

[The middle range of orientation coefficients](GSWOneCircular.md#the-middle-range-of-orientation-coefficients)
identifies a single interval of Walsh coefficient magnitudes
whose signed contribution characterizes the open goal under
`Hard dimension`. The interval is used only in the proof.

[Choosing nearly n parities after normalization](GSWOneCircular.md#choosing-nearly-n-parities-after-normalization)
allows a list of n − o(n) binary linear measurements chosen by
the normalized view under `Hard dimension`. This holds at every
polynomial circuit budget, subject to the measurement condition.

[Rank across orientations of the stored key](GSWOneCircular.md#rank-across-orientations-of-the-stored-key)
uses binary LWE to cover low rank across orientations,
including tests whose Fourier coefficients vanish in the
middle layers. The rank is unrestricted in the full security goal.

[A parity observer with exponential translation rank](GSWOneCircular.md#a-parity-observer-with-exponential-translation-rank)
proves a separation between sufficient conditions for the
same fresh game. The observer is secure under `Hard dimension`
despite exceeding the previous joint response rank and both
polynomial block rank thresholds.

[Exponential rank after fixing the bodies](GSWOneCircular.md#exponential-rank-after-fixing-the-bodies)
bounds secret-dependent families of stored observers of
exponential rank. For the original GSW experiment under
`Hard dimension`, the rank constraint may depend on all
bodies. The proof leaves unrestricted observers open.

[When a binary approximation exists](GSWOneCircular.md#when-a-binary-approximation-exists)
shows that negligible mean absolute approximation error on
independent binary inputs is necessary and sufficient under
`Hard cubic`. This identifies a condition on all polynomial
observers. Its general proof remains open.

[Conditional security and arbitrary secret labels](GSWOneCircular.md#conditional-security-and-arbitrary-secret-labels)
proves that security against uniform for a fixed family of
translations already bounds the mean absolute conditional gap.
This holds for zero under binary-secret LWE. For the genuine
self-key distribution the condition is equivalent to circular
security under the same assumption.

[One parity bit for the projected vector](GSWOneCircular.md#one-parity-bit-for-the-projected-vector)
turns the projected comparison into an exact binary experiment.
The mean absolute discrepancy over individual secrets characterizes
when the binary test admits a good approximation. This leaves the
bound for arbitrary polynomial observers open.

[Averaging the linear hints before comparing the projections](GSWOneCircular.md#averaging-the-linear-hints-before-comparing-the-projections)
isolates a signed comparison after averaging the hidden matrices,
errors and observer coins. The new sufficient condition uses real
rank and variance under independent inputs. It includes the
pointwise short-label theorem. The comparison for arbitrary
polynomial observers remains open.

[Rank of the translated acceptance functions](GSWOneCircular.md#rank-of-the-translated-acceptance-functions)
proves security for observers whose translated acceptance functions
have polynomial rank outside a negligible fraction of uniform bodies.
The block may depend on the body. The example uses public samples to
choose a control and a coefficient. The general theorem for arbitrary
polynomial circuits remains open.

[Grouping control shifts after fixing all bodies](GSWOneCircular.md#grouping-control-shifts-after-fixing-all-bodies)
proves security when the shifts of a sufficiently large block act
in a bounded number of distinct ways on the acceptance function at
each fixed body. The block and the partition can depend on the body.
The claim for arbitrary polynomial observers remains open.

[Simultaneous shifts of selected GSW controls](GSWOneCircular.md#simultaneous-shifts-of-selected-gsw-controls)
transfers the paired-mask proof to tests of the original fresh GSW
key. It gives an explicit invariance condition involving only
off-diagonal product masks and a larger range under `Hard dimension`.
Security for all polynomial-size tests remains open.

[One secret and transposed public masks](GSWOneCircular.md#one-secret-and-transposed-public-masks)
proves that both vectors of responses look uniform under `Hard cubic`
when the two public interior masks are transposes and the secret
is shared. The extension to the original GSW key still needs a
short label for the effect of its gadget translation.

[Returning to the uniform paired masks](GSWOneCircular.md#returning-to-the-uniform-paired-masks)
shows how to apply the two-factor compression to the original
paired mask distribution. The finite bound uses ordinary binary
LWE for two sample lengths, plus a statistical term that requires
a short label for the effect of the translation.

[Separating the secrets in compressed masks](GSWOneCircular.md#separating-the-secrets-in-compressed-masks)
bounds a change to independent secrets for the entire paired
transcript on compressed masks. The proof includes the public masks,
the top responses, both error matrices and both response vectors.
Its label condition applies to the effect of the translation.

[Shared secret with a choice of response blocks](GSWOneCircular.md#shared-secret-with-a-choice-of-response-blocks)
proves security under binary LWE in dimension d for a choice of
response blocks in the paired experiment. The unrestricted comparison
remains equivalent to the original claim for converted observers,
assuming native binary LWE.

[One fresh sample given only linear LWE hints](GSWOneCircular.md#one-fresh-sample-given-only-linear-lwe-hints)
gives an equivalence for a public conversion followed by stored-key
observers. All prior responses are linear LWE samples with public
masks. Two sets of masks share transposed entries. The fresh challenge
has a new independent mask. The split-key version is proved under
`Hard dimension`. The same-secret version remains open.

[Chosen messages under the generated key](GSWOneCircular.md#chosen-messages-under-the-generated-key)
proves negligible winning bias in `GSWMasking.operationalGame`
with the same degree limits and assumptions. The adversary may use
the full stored key to select its messages. The proof also accounts
for the selector sums computed by the public encryption code.

[Local preprocessing of the stored key](GSWOneCircular.md#local-preprocessing-of-the-stored-key)
extends all three degree bounds to circuits with additional signals.
Each signal may use arbitrary polynomial computation on the public
key, all bodies and one row for one product pair. The final gates
retain their stated degree limits.

[Adaptive real comparisons on the stored key](GSWOneCircular.md#adaptive-real-comparisons-on-the-stored-key)
gives a bound without a computational assumption for c(k+1)⁴ adaptive
comparisons at any fixed c. The inputs may be sums over whole mask
rows, sums over whole mask columns, or arbitrary functions on two
halves of the mask. The observer can read every response in each case.

[Approximating tests on uniformly random public inputs](GSWOneCircular.md#approximating-tests-on-uniformly-random-public-inputs)
allows exceptional public inputs and approximation error on each digit
of a mask column. On all controls this gives an unconditional full-key
bound. Under `Hard dimension`, the condition on a block of internal
products suffices for a polynomial-size observer.

[A total budget for adaptive queries on accepting paths](GSWOneCircular.md#a-total-budget-for-adaptive-queries-on-accepting-paths)
permits concentrated and adaptive use of product masks under
`Hard dimension`. On accepting paths it charges request and reply
bits in total. The decision and each indicator of an expensive
pair need polynomial gate bounds. The available total grows almost
as (k+1)¹⁵ at the reusable interval radius.

[Adaptive column queries with unrestricted internal memory](GSWOneCircular.md#adaptive-column-queries-with-unrestricted-internal-memory)
removes the memory bound when access to each required column uses
a bounded exchange of messages. At most n−2k bits per column suffice
if only the querying party receives all responses. The comparison
with every control charged is unconditional.

[Different protocols and blocks for parts of an observer](GSWOneCircular.md#different-protocols-and-blocks-for-parts-of-an-observer)
proves the full-key comparison under `Hard dimension` for signed sums
of tests with different blocks. Each product digit can use either
endpoint row or the response vector. Tests with bounded visits need
the bound only inside their selected block.

[Adaptive access to whole mask columns](GSWOneCircular.md#adaptive-access-to-whole-mask-columns)
proves unconditional security for adaptive finite-state observers.
The observer can read whole mask columns and use every response.
With w bits of state and at most v visits per control column,
v w + (k+1)² ≤ (k+1)⁵ suffices.

[Public responses and one private mask row](GSWOneCircular.md#public-responses-and-one-private-mask-row)
gives an unconditional full-key theorem for protocols with at most
n−2k bits of interaction across a mask row and a binary column update.
The protocol knows all responses. A second version bounds the real
rank of the same tables. Both allow arbitrary independent identically
distributed noise and include the original fresh distribution.

[Communication on one digit of one mask column](GSWOneCircular.md#communication-on-one-digit-of-one-mask-column)
proves security of the original full fresh key under `Hard dimension`
for tests admitting low rank or at most n−2k bits of interaction on
each relevant mask digit. The base matrix is shared. The test still
has a polynomial gate bound.

[Adaptive access to the original stored bits](GSWOneCircular.md#adaptive-access-to-the-original-stored-bits)
proves security under `Hard dimension` with a subpolynomial number
of selected raw bits left unread. The theorem uses the reusable
interval law and allows any polynomial gate budget.

[One subpolynomial omission at the reusable interval radius](GSWOneCircular.md#one-subpolynomial-omission-at-the-reusable-interval-radius)
proves security under `Hard dimension` for a single projection
missing a subpolynomial number of bits, and for the entire key
through degree fourteen. Both results use the existing wider
`IntervalCover.noise` distribution with reusable NAND correctness.

[Joint measurements of all mask columns](GSWOneCircular.md#joint-measurements-of-all-mask-columns)
allows response-dependent additive measurements mixing all mask
columns under `Hard dimension`. Public masks are unrestricted and
the extra measurement budget eventually exceeds n²/4 bits.

[Full fresh keys for circuits through degree thirteen](GSWOneCircular.md#full-fresh-keys-for-circuits-through-degree-thirteen)
proves negligible advantage on the full unmodified key
for any fixed multiple of (k+1)¹³ gates under `Hard cubic`.
The degree restriction remains.

[Fewer response bits under cubic binary LWE](GSWOneCircular.md#fewer-response-bits-under-cubic-binary-lwe)
reduces the hidden response data to 2(2⌊√k⌋+3)³ bits
under `Hard cubic`, with a bound inside every set of
completions of a projected response.

[One missing bit per chosen GSW control](GSWOneCircular.md#one-missing-bit-per-chosen-gsw-control)
proves security for the projected view with all masks
and public rows. Exactly 2D bits complete the key.
The projection changes the internal product responses
using those same bits. Full disclosure remains open.

[Shorter intervals for internal products](GSWOneCircular.md#shorter-intervals-for-internal-products)
reduces the omitted interval to ⌊(log₂ t)/2⌋ + 3 bits
per pair in a block of t secret positions. All masks,
relative words and public rows remain visible.

[Choosing among approximations by a second moment](GSWOneCircular.md#choosing-among-approximations-by-a-second-moment)
transfers a weighted approximation of the conditional
response test to the stored key when the second moment
of the weights fits the number of available labels.

[One top bit anywhere in the original key](GSWOneCircular.md#one-top-bit-anywhere-in-the-original-key)
shows that changing the most significant bit in any one
fixed mask or response word gives an equivalent game under
`Hard dimension`. Indistinguishability remains open.

[One hidden pair on a genuine key](GSWOneCircular.md#one-hidden-pair-on-a-genuine-key)
gives an equivalent test on one hidden pair under
`Hard dimension`. The independent product subtraction used
to get this equivalence is secure under that assumption.

[High bits and nonlinear summaries on a reserved block](GSWOneCircular.md#high-bits-and-nonlinear-summaries-on-a-reserved-block)
confines all omissions to a reserved block under
`Hard dimension`. A logarithmic interval per internal pair
restores every original word.

[An average bound for nonlinear summaries](GSWOneCircular.md#an-average-bound-for-nonlinear-summaries)
permits a variable number of nonlinear summaries under
`Hard dimension`. Their mean count over the uniform base
body may be a polynomial times 2^(|T|−r).

[Nonlinear summaries of every response together](GSWOneCircular.md#nonlinear-summaries-of-every-response-together)
adds any n−r bits computed from the complete response vector
to all masks, public rows and exposed words under
`Hard dimension`. The reduction can choose a separate hint
at each fixed response vector.

[A logarithmic omission for the entire batch](GSWOneCircular.md#a-logarithmic-omission-for-the-entire-batch)
reduces the omitted interval above each gadget bit to
⌊log₂ M⌋+1 bits under `Hard cubic`, where M counts the columns
of the full batch.

[Lists of responses at a fixed body](GSWOneCircular.md#lists-of-responses-at-a-fixed-body)
proves security under `Hard cubic` when a polynomial number of
candidate bodies on average suffices to represent the observer
after the remaining correction.

[A short omitted interval above each gadget bit](GSWOneCircular.md#a-short-omitted-interval-above-each-gadget-bit)
also allows high response bits under `Hard cubic`. The proved
observation leaves a short interval just above each gadget bit
unavailable. One such interval per unordered pair suffices to
reconstruct the entire view.

[Simultaneous access through the gadget bit at every level](GSWOneCircular.md#simultaneous-access-through-the-gadget-bit-at-every-level)
proves the genuine comparison under `Hard cubic` for observers
using all masks, the public and affine rows and the response bits
up to and including every gadget bit. The unproved change for
unrestricted circuits is a signed correction shared across levels.

[All pairs at the highest gadget level](GSWOneCircular.md#all-pairs-at-the-highest-gadget-level)
covers the top level for all ordered pairs simultaneously under
`Hard cubic`. The GSW secret dimension, masks and error law are
unchanged. Lower levels for distinct pairs still require a proof.

[Denser coverage at the top gadget weight](GSWOneCircular.md#denser-coverage-at-the-top-gadget-weight)
uses the distance estimate with O(log² n) groups. The observer
can use all masks and same-key public rows together with all
the top gadget responses within each group. The full game with all
pairs at every level remains open.

[Fresh LWE with a distance condition on labels](GSWOneCircular.md#fresh-lwe-with-a-distance-condition-on-labels)
proves a label bound based on the distribution of pairwise
distances, with no separate bound on the number of labels.
This includes the original same-key public rows. Using the bound
for the whole unmodified quadratic signal remains open.

[Binary projections and pairwise distances](GSWOneCircular.md#binary-projections-and-pairwise-distances)
gives a second-moment bound for a binary projection. Its
multiplier depends on distances between two draws from the
secret distribution. The bound by itself does not settle
the quadratic shifts.

[Parity coordinates at the top gadget weight](GSWOneCircular.md#parity-coordinates-at-the-top-gadget-weight)
adds a secure projection of the original fresh key. It retains
every public response and every mask. It can keep the largest
weight within a group even when both secret bits are unknown.

[Ordinary rounded responses under binary LWE](GSWOneCircular.md#ordinary-rounded-responses-under-binary-lwe)
proves the ordinary rounded comparison for all polynomial-size
tests under native binary LWE. The unresolved decision experiment
adds the actual quadratic signal before rounding, on the same
masks and with the same secret in both branches.

[Decision security with deterministic rounding](GSWOneCircular.md#decision-security-with-deterministic-rounding)
gives a two-way reduction under `Hard dimension` to distinguishing
deterministically rounded quadratic responses from uniform grid
values. Each direction covers every polynomial-size decision test.
The quadratic case of that comparison remains open.

[A common block list for adaptive observers](GSWOneCircular.md#a-common-block-list-for-adaptive-observers)
proves the real versus zero comparison for adaptive randomized
observers that typically read almost every mask row for few pairs.
The proof chooses its own list of blocks, checks membership with
polynomially many gates and charges exceptions on ideal inputs.

[Choosing a block from adaptive mask reads](GSWOneCircular.md#choosing-a-block-from-adaptive-mask-reads)
proves the fresh-key comparison under `Hard dimension` for
polynomial deterministic observers with efficient tests for mask
reads and the chosen block. The list of blocks must have polynomial
length and work with overwhelming probability on the ideal input.

[A larger gate bound under native binary LWE](GSWOneCircular.md#a-larger-gate-bound-under-native-binary-lwe)
proves the full fresh-key comparison under `Hard dimension` for
any fixed constant times (k+1)¹² gates, and up to the explicit
cutoff ⌊√k/486⌋(k+1)¹² with strict inequality. The general
polynomial-size case remains open.

[Exact uniformity when one secret bit differs](GSWOneCircular.md#exact-uniformity-when-one-secret-bit-differs)
proves that the projected observation is exactly uniform for any
distinct pair of keys. This identifies the precise collision term
and reduces the original comparison to changing one designated bit
of the second key. Hiding that change remains open.

[The fresh GSW comparison from linear LWE responses](GSWOneCircular.md#the-fresh-gsw-comparison-from-linear-lwe-responses)
relates the full fresh GSW game to two public linear batches with
transposed masks. Under binary LWE the advantages agree up to
negligible error for the converted observers. The shared-secret
comparison remains open.

[Two public LWE masks with transposed entries](GSWOneCircular.md#two-public-lwe-masks-with-transposed-entries)
proves a joint comparison to uniform responses for
polynomial-size circuits with two independent binary secrets.
The two public matrices share transposed entries up to a
fixed translation. Their joint mask law is unchanged.

[More ordinary samples at intermediate noise](GSWOneCircular.md#more-ordinary-samples-at-intermediate-noise)
derives a polynomial number of ordinary binary LWE samples
under the original assumption by mixing columns and adding
interval errors. The bound permits polynomially many choices
of the test indexed by the secret.

[Two linear responses with transposed masks](GSWOneCircular.md#two-linear-responses-with-transposed-masks)
expresses the full problem as key reuse across two linear
responses. The independent-key case follows from binary LWE.
With one unmatched pad row hidden the difference is exactly
uniform. Proving the key reuse step remains open.

[Preprocessing the stored bits before polynomial tests](GSWOneCircular.md#preprocessing-the-stored-bits-before-polynomial-tests)
proves the full stored comparison for a polynomial number
of bounded-depth Boolean formulas followed by a randomized
tree of systems of binary polynomial equations. This result
uses no computational assumption. General polynomial-size
circuits remain open.

[Unconditional security for systems of polynomial equations](GSWOneCircular.md#unconditional-security-for-systems-of-polynomial-equations)
handles the unchanged fresh key and public rows for adaptive
randomized observers testing entire systems of binary polynomial
equations. Fixed degree permits depth proportional to the number
of secret bits. A growing degree also works with smaller depth.
This restricted result uses no LWE assumption.

[Choosing a secret after a uniform projection](GSWOneCircular.md#choosing-a-secret-after-a-uniform-projection)
reverses the sampling order using a second-moment bound.
With the same uniform C and the same row of H, the two
branches use uniform nonzero secrets satisfying sᵀC = e₀ᵀ
or sᵀC = e₁ᵀ. Hiding the choice in the complete stamp
of s is still required.

[Two fixed rows for the compressed responses](GSWOneCircular.md#two-fixed-rows-for-the-compressed-responses)
gives an equivalent game with the projection of each
nonzero secret fixed to the first basis vector. Row 1
gives a pseudorandom stored view under binary LWE. The
remaining comparison uses row 0 with exactly the same masks.

[The whole view with one projection bit changed](GSWOneCircular.md#the-whole-view-with-one-projection-bit-changed)
proves a statistical bound of 2(D+1)2⁻ᴰ at every fixed
secret for a changed projection versus an independent label.
Here D is the reduced dimension. The resulting one-bit comparison
uses the original decision observer. The case of the unchanged
true projection remains open.

[Changing one low bit in the projection](GSWOneCircular.md#changing-one-low-bit-in-the-projection)
shows that flipping a single chosen low bit of the reduced
linear image suffices for the squared response bound. Under
binary LWE the unrestricted theorem is equivalent to showing
that the same bound holds with that bit restored.

[An averaged diagonal equivalent to circular security](GSWOneCircular.md#an-averaged-diagonal-equivalent-to-circular-security)
makes the full original decision game equivalent to a
mean-square estimate under binary-secret LWE. The estimate
is proved with a fresh independent label. The missing step is
to keep that estimate when the projection chooses the label
using the same secret as the GSW stamp.

[One mask column against the rest of the key](GSWOneCircular.md#one-mask-column-against-the-rest-of-the-key)
gives a two-party sufficient condition directly on the observer
of the stored key, without changing its inputs. For every choice
of a mask column, interaction with the rest of the key may use
n − g − k − 2 bits, where g = O(k^(7/2)). The theorem does
not cover unrestricted polynomial-size observers.

[Questions after seeing the normalized key](GSWOneCircular.md#questions-after-seeing-the-normalized-key)
allows a linear-size question and a reply of n − o(n) bits.
The normalized key is still available for the final decision.
The two parties can also exchange messages in either order
within a bound on each path. This is a restricted observer result
for the original fresh key under binary LWE.

[Disclosing nearly all orientation bits](GSWOneCircular.md#disclosing-nearly-all-orientation-bits)
proves the original comparison for observers of the normalized
key with an arbitrary summary of the orientation bits at an
explicit rate approaching one. Alternatively one may retain
all but O(√n) orientations, plus any polynomial-range label.
The full joint comparison remains open.

[Separating one low bit per selected control](GSWOneCircular.md#separating-one-low-bit-per-selected-control)
proves security after a reversible transformation of the original
fresh key and withholding O(√n) bits. Any polynomial-range label
of the withheld bits may be retained. Replacing the full vector by
independent fair bits is equivalent to the original open goal under
binary LWE.

[One parity bit with the full key](GSWOneCircular.md#one-parity-bit-with-the-full-key)
isolates an equivalent single-bit game on the genuine stored
key. The selector may be uniform or any fixed nonempty subset.
The comparison is proved for zero messages under binary LWE.
Its extension to all self-key controls remains open.

[Unconditional security for bounded depth](GSWOneCircular.md#unconditional-security-for-bounded-depth)
proves the original game for randomized AC⁰ observers without
a computational assumption. The proof allows arbitrary processing
of the public rows and even secret-dependent observers under a
local condition on control masks. General circuits remain open.

[The highest bit of the first public response](GSWOneCircular.md#the-highest-bit-of-the-first-public-response)
gives a full equivalence for every polynomial-size stored test
under binary LWE. One branch adds q/2 to the first public response.
The entire remaining key is genuine. Proving security of this
one-bit game from binary LWE remains open.

[One fixed public response with every control retained](GSWOneCircular.md#one-fixed-public-response-with-every-control-retained)
reduces circular security to hiding one fixed public response
on the original stored key. The proof works for every choice of
public row. Security of that response in the presence of all
the genuine self-key controls remains open.

[Quadratic hints on a graph with a small vertex cover](GSWOneCircular.md#quadratic-hints-on-a-graph-with-a-small-vertex-cover)
uses the actual binary LWE parameters at a smaller index. The
fresh challenge is secure with genuine products on any graph
with a logarithmic vertex cover. Keeping every product remains
an equivalent open condition for the derived stored tests.

[One ordinary equation with quadratic hints](GSWOneCircular.md#one-ordinary-equation-with-quadratic-hints)
reduces the complete stored comparison to one fresh ordinary LWE
sample with one shifted equation for every other unordered pair.
The challenge position is uniform and public. Removing these
same-secret hints is still open.

[A quadratic table on linearly many bits](GSWOneCircular.md#a-quadratic-table-on-linearly-many-bits)
gives an equivalent comparison for the original polynomial-size
stored observer using a table with O(k) hidden bits and O(k²)
columns. Public processing reconstructs every stored row. The
quadratic table comparison itself is open.

[A smaller block under native binary LWE](GSWOneCircular.md#a-smaller-block-under-native-binary-lwe)
uses the native assumption at a smaller index to prove two bounds
with d = dimension(2(⌊√k⌋ + 1)). The fresh key is secure with d
controls set to zero. The stored challenge is secure after clearing
one middle bit in 2d + 3(k+1)² side responses. The public samples
remain under the same key. Full circular security remains open.

[Hiding one middle bit of selected noisy hints](GSWOneCircular.md#hiding-one-middle-bit-of-selected-noisy-hints)
proves a restricted form of the fresh-sample comparison at residual
binary LWE dimension d. With d = (k+1)³, withholding one middle bit
from 2(k+1)³ + 3(k+1)² other words suffices. All public samples are
retained. The version withholding no bits remains open.

[One fresh sample after preparing the other hints](GSWOneCircular.md#one-fresh-sample-after-preparing-the-other-hints)
gives an equivalent challenge under binary LWE. All but one
control encrypt the true secret bits. The remaining control
encrypts zero or one. Equivalently, a fresh ordinary noisy sample
under a helper key must look uniform after the other shifted hints
have been prepared. The latter comparison is open.

[A noisy linear hint under a second binary key](GSWOneCircular.md#a-noisy-linear-hint-under-a-second-binary-key)
gives `NativeNoisy.circular_iff` without assumptions and
`NativeNoisy.circular_iff_uniform` under binary LWE. The hint has
independent additive errors. The shifted branch with the marked
batch still needs a security bound.

[Guessing a parity with the marked batch](GSWOneCircular.md#guessing-a-parity-with-the-marked-batch)
gives `NativeReserve.first_secure` for the hidden-position test and
`NativeReserve.bit_secure` for direct access to the batch under a
communication bound. With zero additional omissions
`NativeReserve.circular_iff` recovers the open full game.

[One low bit of the linear hint](GSWOneCircular.md#one-low-bit-of-the-linear-hint)
gives `NativeBit.circular_iff_single` for a hidden position and
`NativeBit.circular_iff_game` with a choice of position and observer.
The guessing probability must be negligibly close to one half.
This remaining requirement is open.

[Adding a gadget to one hidden control](GSWOneCircular.md#adding-a-gadget-to-one-hidden-control)
gives `NativeUnit.circular_iff_incremented`. Adding one to one
hidden linear hint word is also equivalent for the converted tests.
Under binary LWE the experiment with independent fair additions at
3(g+2k+1) selected positions is secure against uniform. The single
hidden addition remains open.

[Omitting low bits of the linear hint](GSWOneCircular.md#omitting-low-bits-of-the-linear-hint)
gives `NativeDouble.omitted_secure` under binary LWE in the intermediate
experiment. The full key remains equivalent to the centered expectation
in `NativeDouble.circular_iff` without any omission condition.

[One linear hint on two binary strings](GSWOneCircular.md#one-linear-hint-on-two-binary-strings)
gives the unrestricted equivalence `NativePad.circular_iff_uniform`
for the specified test. The joint comparison without the secret
offset follows from binary LWE. The full offset remains open.

[Thresholds on the right factor](GSWOneCircular.md#thresholds-on-the-right-factor)
give a restricted positive result in `NativePath.step_secure`.
Theorem `average_secure` permits bounded mean variation along an
arbitrary common walk after projection.

[One product in a single sample](GSWOneCircular.md#one-product-in-a-single-sample)
gives an unrestricted equivalence in `NativeRadix.circular_iff`.
Theorem `ordinary` proves the unshifted comparison with uniform
under native binary LWE. The shifted comparison remains open.

[One private mask digit per selected row](GSWOneCircular.md#one-private-mask-digit-per-selected-row)
allows a separate two-way protocol for each unordered pair.
`NativePrivate.growing_secure` uses the original fresh GSW key
and native binary LWE. All public samples are shared. The bound
on communication remains a restriction on the observer.

[Two-way communication on the original stored key](GSWOneCircular.md#two-way-access-to-mask-and-body-data)
permits adaptive messages after the shared data are fixed.
`NativeSparse.growing_secure` gives an explicit tradeoff between the
two directions under `Hard dimension`.

[A summary of selected mask rows](GSWOneCircular.md#a-summary-of-selected-mask-rows)
allows arbitrary use of the shared data, the full masks on one
side and all bodies on the other. `NativeRows.summary_secure` gives
an explicit one-way communication budget under native binary LWE.

[Summaries of the normalized key](GSWOneCircular.md#summaries-of-the-normalized-key)
let polynomial-size tests of unrestricted depth process every supplied
bit with an O(n log k) summary of the normalized batch. The exact
budget is in `NativeAdvice.summary_secure`. The corresponding stored
circuit bound uses native binary LWE.

[Adaptive access to the supplied bits](GSWOneCircular.md#adaptive-access-to-orientation-bits)
is secure under native binary LWE after the entire normalized key
is visible. `NativeMoment.adaptive_secure` lets the test read all
but O(k^(9/2)) bits, a vanishing fraction of the n-bit vector left
unread. This result still requires a restriction on the test.

[One orientation bit per control](GSWOneCircular.md#one-orientation-bit-per-control)
gives an equivalent unrestricted game under native binary LWE.
`NativeOrientation.circular_iff_random` asks whether n low mask bits
XORed with the secret look jointly uniform given a normalized
ordinary LWE batch. The joint comparison remains open.

[Shared controls and short certificates](GSWOneCircular.md#shared-controls-and-short-certificates)
give a larger observer class for the native fresh GSW game.
`NativeWitness.group_original` permits polynomial-size features that
share all but a vanishing fraction of controls. Each can additionally
read k+1 reserved controls. The combining formula has fixed depth
and polynomial fan-in. Native binary LWE suffices.

[Polynomial processing of stored words](GSWOneCircular.md#polynomial-preprocessing-of-stored-words)
is allowed before a randomized AC⁰ computation in
`NativeShift.local_original`. Each feature circuit sees all same-key
public samples, one complete control and all words outside the gadget
positions of the other controls. The proof uses native binary LWE.

[Reversible preprocessing of the complement pattern](GSWOneCircular.md#reversible-preprocessing-of-the-pattern)
allows a batch-dependent choice from 2^((k+1)⁴) arbitrary permutations
before a bounded-depth response. `NativeCode.selected_original`
proves security under native binary LWE if a polynomial observer
admits this representation.

[Randomized constant-depth observers](GSWOneCircular.md#randomized-constant-depth-observers)
are covered by `BooleanRestriction.ac0_original` under native binary
LWE. The theorem uses the existing full fresh GSW key with its
same-key public rows. Each observer may have arbitrary input-independent
coins, fixed AND/OR depth, polynomial fan-in and arbitrary negations.
The gate count and random restriction bound are both proved in Lean.
General polynomial-size observers remain open.

[Random restrictions of complement patterns](GSWOneCircular.md#random-restrictions-of-a-response)
give sufficient conditions for security of the existing fresh key under
native binary LWE. The response may depend freely on n−O(k⁴) positions
and use (k+1)⁴ adaptive questions of any fixed binary polynomial degree
on the remaining positions. A negligible fraction of bad restrictions
per batch is allowed. This does not cover all polynomial circuits.

[Systems of polynomial equations](GSWOneCircular.md#systems-of-polynomial-equations)
can be queried at a cost independent of the number of equations.
`NativeHybrid.approximate_original` allows a negligible approximation
error and up to 2^(n−g−k) exceptions per batch. The more general
`combined_original` also allows an additive low-rank term. These are
sufficient conditions on responses to the genuine fresh GSW key.

[Adaptive polynomial disclosure](GSWOneCircular.md#adaptive-polynomial-questions)
is proved under native binary LWE. Each answer can evaluate an arbitrary
degree-r polynomial over the binary field on the complement pattern.
`NativeCube.quadratic_original` covers the original security game
for observers whose responses admit ⌊n/64⌋−g−k−1 adaptive quadratic
queries. `NativeCube.growing_original` allows an explicit logarithmically
growing degree with (k+1)⁴ queries. General observers remain open.

[Adaptive parity disclosure](GSWOneCircular.md#adaptive-parities-on-the-complement-pattern)
is proved for ⌊n/10⌋−g−k−1 answers under native binary LWE. The
observer sees all stored rows and may choose each queried subset using
the previous answers. `NativeBias.original_secure` gives a sufficient
Walsh norm bound for observers in the original GSW game. The proof
uses a transposed binary LWE comparison and a fourth-moment estimate.
It leaves the existing parameters and fresh key distribution unchanged.

[Interactive disclosure](GSWOneCircular.md#interactive-disclosure-of-a-complement-pattern)
is secure for two-way protocols with at most 2^(n−g−k) leaves
under native binary LWE. `NativeProtocol.robust_original` applies
to an observer on the original key if its responses to public
complements have such an approximation, with an explicit allowance
for exceptions. Revealing the full pattern without a restriction is
equivalent to the open goal.

[One hidden complement on a genuine key](GSWOneCircular.md#a-single-hidden-complement-under-native-binary-lwe)
is equivalent to the full game under native binary LWE by
`NativeFlip.circular_iff_hidden`. This accounts for the gate cost
of the public transformation and uses the original observer class.
[NativeSpan.tail_security](GSWOneCircular.md#exceptional-messages-for-each-encryption-secret)
bounds all but fewer than 2^(g+k) messages per encryption secret.
The behavior of the exact self-message inside that list remains open.

[The middle Walsh layers](GSWOneCircular.md#walsh-frequencies-in-the-middle-layers)
give an equivalent remaining problem for all polynomial observers.
Under native binary LWE, `NativeSpan.circular_iff_middle` reduces
the signed gap to frequencies within √(n(g+k+1)/2) of weight n/2,
where g is the bit length of the compressed linear image.
[Approximate rank and local responses](GSWOneCircular.md#approximate-rank-and-local-responses)
suffice for a stronger mean absolute gap bound. The restriction is
on the acceptance function as a function of the message for each
unshifted batch. Polynomial size alone has yet to supply this bound.

[Adaptively requested controls](GSWOneCircular.md#requesting-almost-all-self-key-controls-adaptively)
are secure under native binary LWE for t ≤ n − 2g − k − 1 requests,
where g is the bit length of the compressed linear image. The
observer can use all same-key public rows before the first request.
`NativeOracle.measured_controls_secure` permits further observations
of the remaining controls under an explicit bound.
`NativeOracle.circular_iff_residual` isolates the unrestricted case.

[Fresh GSW with bounded hints](GSWOneCircular.md#fresh-gsw-with-a-bounded-hint-about-the-secret)
is secure under native binary LWE when the hint selects both
messages and the observer. On the full self-key distribution,
[NativeHints.exposed_secure](GSWOneCircular.md#one-retained-reference-per-reserved-pair)
keeps all masks, same-key public rows and all but one short digit
per reserved pair after a linear change of coordinates.
`NativeHints.circular_iff_internal` isolates the remaining change
in acceptance for unrestricted observers.

[Adaptive measurements on the fresh key](GSWOneCircular.md#choosing-measurements-after-the-same-key-public-rows)
allow a polynomial-size observer to choose a pairing after seeing
all same-key public rows and affine columns. Under native binary
LWE, `NativeAux.adaptive_pairs` covers the transformed bodies
together with every center's sums of reference words for that
pairing. It leaves unrestricted use of the individual quadratic
reference words open.

[Adaptive block selection](GSWOneCircular.md#choosing-successive-blocks-from-a-fresh-key)
covers up to k successive choices with at least half the coordinates
left. `NativeRounds.half_scan_secure` permits all columns touching
the selected indices and additional linear observations of the
remaining products.

[Hiding a second opening with hints](GSWOneCircular.md#hiding-a-second-opening-with-hints)
handles the shared base batch under native binary LWE. The first
opening may be revealed. For bounded hints about the second,
`PlantedMasks.simulate` compares the shared observation to an
ordinary LWE batch. The full four-answer test has negligible
success on the ordinary comparison. The increase in success from
planting two rows remains open for unrestricted recovery circuits.

[Two prescribed rows at the original modulus](GSWOneCircular.md#two-prescribed-rows-at-the-original-modulus)
give an equivalent recovery criterion under native binary LWE.
`PlantedMasks.circular_iff_planted_masks` eliminates the short projection
from the [four-opening experiment](GSWOneCircular.md#four-related-openings-of-the-same-base-batch).
Start with a uniform mask, fill one row in each half and add independent
small mask noise. The four calls share the same linear body and fresh
errors. Each sees its own stored key. Proving negligible simultaneous
success remains open.

[A single hidden row under native binary LWE](GSWOneCircular.md#a-single-hidden-row-under-native-binary-lwe)
reduces the exact stored game to the change in recovery after a
standard basis shift of a short linear image. Recovery after the
shift is negligible. Bounding the drop in success in
`HelperEntropy.circular_iff_drop` remains open.

[Selective trials on fresh helper batches](GSWOneCircular.md#selective-trials-on-fresh-helper-batches)
satisfy α ≤ 4β + negl under native binary LWE. Here α measures acceptance
on uniform inputs and β measures accepted errors on fresh LWE. This
excludes the density, retry and two-secret interpolation criteria for
`nativeFlood`. The [full table bound](../FormalProof4FHE/LWE/GSWOneCircularHelperEntropyTable.lean)
also gives negligible success on ordinary fresh batches. The corresponding
narrow table construction and the same-key GSW theorem remain open.

[Approximate affine agreement](GSWOneCircular.md#approximate-affine-agreement-at-the-fresh-radius)
remains limited to at most (1+1/t)(r+1) hidden secrets eventually for
each fixed positive integer t. The count uses one gadget level and
allows a polynomial multiple of the fresh radius as tolerance. The
analogous bound holds for the reduced product equations.
`Approx.overlap_mass` applies the native bound to
supported errors on both sides of a simulation that preserves the
secret and mask term.

[Output certificates on genuine coarse samples](GSWOneCircular.md#output-certificates-on-genuine-coarse-samples)
give a necessary condition on successful whole-secret decoding. For
any fixed set of at least 64(k+1) output bits, more than a quarter
must individually require linearly many high-body entries, except
with negligible joint probability of success and a violation.
Excluding the resulting decoder families in
`Canon.circular_of_cost_bound` remains open.

[Agreement on subsets after a paired perturbation](GSWOneCircular.md#agreement-on-subsets-after-a-paired-perturbation)
concentrates around one half under binary LWE for at least eight
times the amplified dimension in pairs. The bound allows a polynomial
list of predictors with separate fixed subsets. Establishing enough
conditional agreement from a successful genuine decoder remains open
in `Canon.circular_of_discord_bound`.

[Approximate recovery after a paired perturbation](GSWOneCircular.md#approximate-recovery-after-a-paired-perturbation)
is negligible under binary LWE even for polynomial lists of circuits
and any fixed Hamming radius. The transfer of genuine decoding success
to one such list remains open in `Canon.circular_of_approximation`.

[Recovery from a coset representative](GSWOneCircular.md#recovery-from-a-coset-representative)
gives one decoder invariant under the full hidden subgroup H. For
every extension K of H, the same polynomial gate budget permits a
K-invariant decoder with success above 1/(lossFactor(k) · [K : H]).
The lower bound needed by `Canon.circular_of_family_bound` remains open.

[Prescribing a subgroup of offsets](GSWOneCircular.md#prescribing-a-subgroup-of-offsets)
excludes the trivial subgroup in the strengthened failure theorem.
For each polynomial M, the test and every candidate decoder can be
made invariant under more than M(k) shifts. The circuit budget can
depend on M. The unresolved lower bound is stated in
`Geometric.Rectangle.Joint.Orbit.circular_of_robust_bound`.

[Recovery under a common hidden offset](GSWOneCircular.md#recovery-under-a-common-hidden-offset)
gives a stronger necessary condition for failure. One subgroup of offsets
works across all large paired blocks. For each direction of order two
modulo the subgroup, a fixed circuit would recover the whole secret
with inverse-polynomial probability even after the direction is
independently toggled. The open step is
`Geometric.Rectangle.Joint.Orbit.circular_of_thin_bound`.

[Joint recovery from a balanced change](GSWOneCircular.md#joint-recovery-from-a-balanced-change)
strengthens the individual bit predictions to a polynomial list on one
genuine coarse transcript. Under native binary LWE, failure of circular
security would make the list contain the whole secret with inverse-polynomial
probability in every sufficiently large paired block. The circuit
compilation and selection of one fixed candidate are verified.
[Joint.compiled_failure](../FormalProof4FHE/LWE/GSWOneCircularStoredParityWorstPaddingCutJointFixedReader.lean)
gives inverse-polynomial whole-secret success for that candidate.
The remaining lower bound is stated in
`Geometric.Rectangle.Joint.circular_of_fixed_reader_bound`.

[Balanced changes and exact pair sums](GSWOneCircular.md#balanced-changes-and-exact-pair-sums)
preserve all incident high-body sums. Binary LWE suffices for the
perturbed comparison even with pair sums and exterior bits disclosed.
Failure of the original theorem would imply a common test admitting
one-call predictors for every bit on genuine coarse transcripts.
The open step is to exclude this behavior, for example by proving
`Geometric.Rectangle.Sparse`.

[Secret-independent high-body noise](GSWOneCircular.md#secret-independent-high-body-noise)
gives a comparison under native binary LWE. The new offsets can be
sampled without the secret. Failure of circular security would force
one test to respond to many deterministic single-row unit increments
with the same background noise distribution. The response can be
measured starting at acceptance at least 1/4. The open step is
`Geometric.Sparse`.

[Independent changes to high bodies](GSWOneCircular.md#independent-changes-to-high-bodies)
keep all masks and low rows fixed. Under native binary LWE, a failure
would require a single test and a common distribution where forcing
a change on any remaining row lowers acceptance by an inverse-polynomial
amount. Every block of H coordinates would contain many disjoint such
rows. The open condition `Quarter.Sparse` concerns this simultaneous
sensitivity.

[Opposite-bit pairs with fixed exterior](GSWOneCircular.md#opposite-bit-pairs-with-fixed-exterior)
give a comparison for every prescribed exterior assignment. Only H
pair orientations are random in the secret, and the Hamming weight
is fixed. Under native binary LWE, failure of circular security would
force one test to distinguish the genuine and shifted views for every
fixed reference on some H pairs inside each packing of 4H pairs.
Ruling out this behavior remains open.

[Paired hints for binary shifts](GSWOneCircular.md#paired-hints-for-binary-shifts)
allow the test to see the full XOR of the shift vector and secret,
their bits outside a chosen set of at least 12H shifted coordinates,
and both parities in each of up to H classes. Lean verifies this
comparison under native binary LWE. The sufficient condition
`Paired.Repairable` for the genuine game remains open.

[Binary shifts of high masks](GSWOneCircular.md#binary-shifts-of-high-masks)
give a second comparison under native binary LWE. On the intermediate
two-view transcript, adding independent hidden bits to any 4H mask
groups makes acceptance negligibly close to uniform, where H is the
[amplified dimension](GSWOneCircular.md#expanding-a-smaller-lwe-batch).
Every further group has negligible signed effect. The first 4H steps
remain open. Failure of circular security would require one efficient
test with a large early response for all but fewer than 4H groups.

[A public comparison on two high bodies](GSWOneCircular.md#a-public-comparison-on-two-high-bodies)
gives a sufficient condition under native binary LWE. A test uses four
evaluations on a reduced transcript. The two shifts are a unit at the
challenge pair and a random offset at a disjoint pair.
[Expanding a smaller LWE batch](GSWOneCircular.md#expanding-a-smaller-lwe-batch)
proves the affine bound with all but O(√N) secret bits disclosed.
[Ordering internal pairs last](GSWOneCircular.md#ordering-internal-pairs-last)
then leaves O(N) of the original N(N−1)/2 positions to control. The
signed sum over those remaining positions still needs an upper bound.

[Four explanations of one helper batch](GSWOneCircular.md#four-explanations-of-one-helper-batch)
rule out the two-secret interpolation criterion under binary LWE at
dimension n/2 − 1 for helper dimension n. Every polynomial-size circuit
that always answers for a fixed live pair has error at least 1/4 minus
a negligible term, even with full access to the batch. The smaller
dimension is an additional hardness hypothesis for this result across
all admissible helper flooding families. The fresh helper case above
uses the native assumption alone.

[How the output mask must change](GSWOneCircular.md#how-the-output-mask-must-change)
rules out a class of fixed-pair generators. Under binary LWE, a
polynomial-size generator whose active output mask depends only on the
input matrix has ordinary helper error at least 1/8 minus a negligible
term. Its scalar output can still use the full body. This restriction
on a proof method leaves fresh GSW security open.

[Interpolation at two planted secrets](GSWOneCircular.md#interpolation-at-two-planted-secrets)
reduces the remaining task to one equation at a fixed gadget coefficient.
The circuit receives a batch consistent with two planted secrets, and
its output must be accurate at both with high probability. This direct
reduction removes the tag, the random target vector and the acceptance
condition. The four-explanation bound above limits this approach.

[Two genuine helper bodies](GSWOneCircular.md#two-genuine-helper-bodies)
use independent binary secrets and independent errors on the same
matrix. Binary LWE bounds the increase in prediction error when the
second body is replaced by a uniform one. Constructing an accurate
predictor for the two genuine bodies remains open.

[Ordering the two bodies by one bit](GSWOneCircular.md#ordering-the-two-bodies-by-one-bit)
constructs complementary output masks and gives exactly one-half joint
acceptance. The construction takes any polynomial-size circuit returning
an equation on every input. Its remaining requirement is the stated
average accuracy bound, which is open.

[Random completions of exact subset sums](GSWOneCircular.md#random-completions-of-exact-subset-sums)
allow a predictor to use all input bits. Lean proves that a polynomial-size
permutation of the two bodies transfers average accuracy in this experiment
to the noisy helper distribution. An explicit inverse-polynomial error
bound suffices. The predictor itself remains to be constructed.

[An independent second body](GSWOneCircular.md#an-independent-second-body)
gives exact sampling laws for both paired-response experiments.
If the two output masks sum to the prescribed value away from one
coordinate, one linear accuracy check suffices. Constructing an
efficient predictor meeting the acceptance and error bounds remains open.

[Paired linear responses](GSWOneCircular.md#paired-linear-responses)
reduce the random product problem to two linear checks on the same
secret with one designated bit zero. The proof swaps candidate bodies,
bounds the error and compiles the circuit. Constructing a circuit with
sufficient joint acceptance and accuracy remains open.

[A random quadratic form](GSWOneCircular.md#a-random-quadratic-form)
allows the target to have independent uniform coefficients on every
active pair. The remaining construction must supply a polynomial-size
affine response with high accuracy when it accepts.

[One random product coefficient](GSWOneCircular.md#one-random-product-coefficient)
allows a trial to answer at a uniform scalar weight, with an arbitrary
common offset. The proof constructs the prescribed GSW weight from
differences of accepted answers and accounts for the full circuit cost.
Constructing the individual scalar responses remains open.

[Choosing the pair after seeing the input](GSWOneCircular.md#choosing-the-pair-after-seeing-the-input)
gives a separate criterion based on expected counts of answers and
mistakes. The proof transports a successful pair to every active pair.

[Exact rounded linear forms](GSWOneCircular.md#exact-rounded-linear-forms)
allow a trial to use the masks and high digits of exact inner products.
The proof bounds how often helper noise changes those digits. Constructing
the product equation from these inputs remains open.

[Two averages for one product equation](GSWOneCircular.md#two-averages-for-one-product-equation)
removes the worst-case error requirement on each trial. It suffices to
construct a circuit that accepts often on uniform batches and rarely
accepts an inaccurate answer on fresh binary LWE batches. The two
averages use different input distributions. The circuit remains open.

[Retrying one product equation](GSWOneCircular.md#retrying-one-product-equation)
gives another sufficient condition. A circuit for one pair may decline
to answer. The proof turns robust trials into a full table with success
probability at least 1/2. Constructing the trial remains open.

[A linear number of product equations](GSWOneCircular.md#a-linear-number-of-product-equations)
uses binary subset sums to supply the public rows. The auxiliary secret
has O(k^(5/2)) bits, so only O(N) product equations are required for
the original dimension N. Constructing those equations jointly from
ordinary binary LWE samples remains open.

[A subcubic secret for the product equations](GSWOneCircular.md#a-subcubic-secret-for-the-product-equations)
uses an ordinary binary LWE instance at a smaller index of the same
parameter family. A sufficient construction would supply one noisy
product equation per pair of the smaller secret, with joint
inverse-polynomial success. This construction remains open.

[A smaller block and one fixed secret](GSWOneCircular.md#a-smaller-block-and-one-fixed-secret)
reduces the active secret length in the auxiliary recovery problem
from 2(k+1)⁵ to 2(k+1)⁴. It suffices to find one nonzero secret for
each decoder with an inverse-polynomial probability of failure over
low masks, allowing high masks and errors to depend on the low masks.

[Simultaneous recovery for every high mask](GSWOneCircular.md#simultaneous-recovery-for-every-high-mask)
strengthens the two-view reduction. Outside a small exceptional set of
low masks and secrets, a decoder forced by failure would have to work
for every high mask and every bounded error at once.

[Recognizing possible exterior answers](GSWOneCircular.md#recognizing-possible-exterior-answers)
shows that failure would force the same accurate decoder to resist
both approximate recognition and adaptive search over the hidden shifts.
This result has no degree or rank hypothesis.

[Detecting one missing parity](GSWOneCircular.md#detecting-one-missing-parity)
compares the decoder's answer with a fresh uniform label on the same
adjusted input. A single missing parity suffices if the decoder's answer
rarely satisfies a parity that almost all shifted answers violate.

[Testing the span of decoder outputs](GSWOneCircular.md#testing-the-span-of-decoder-outputs)
bounds how often an arbitrary decoder's answer lies in the binary span
of its answers after prescribed mask shifts. The shifts start from a
transcript adjusted using the decoder's own answer. The proof identifies
an open condition for the original fresh game.

[A margin for one decoder bit](GSWOneCircular.md#a-margin-for-one-decoder-bit)
bounds whole-secret recovery error when even one output is a weighted
majority of efficient tests with separately chosen mask restrictions.
A weaker condition using an average score would suffice for fresh GSW.
It remains open for general decoders.

[Weighted votes comparing high bodies](GSWOneCircular.md#weighted-votes-comparing-high-bodies)
allows a threshold on local checks with a polynomial ratio of total
weight to margin. The threshold may depend on the whole candidate,
all low rows and high masks. A weaker average ranking property would
suffice for the full game and remains open.

[Necessary checks that omit different candidate bits](GSWOneCircular.md#necessary-checks-that-omit-different-candidate-bits)
rules out sparse separators whose shifted acceptance is a conjunction
of polynomially many efficient checks, each omitting its own block.
One-sided implications with a detectable rejection rate would suffice
for the full game. Their existence for arbitrary separators is open.

[Matching hidden offsets in independent batches](GSWOneCircular.md#matching-hidden-offsets-in-independent-batches)
recasts weak density as an error lower bound for a matching problem.
This applies to unrestricted polynomial tests. The lower bound remains open.

[Exact sums of mask entries](GSWOneCircular.md#exact-sums-of-mask-entries)
bounds genuine acceptance by the uniform density plus negligible error,
multiplied by r + 1 for a sum across r groups. This includes the low
bits of the sum and rules out sparse separators in this class.

[Shared offsets in the high masks](GSWOneCircular.md#shared-offsets-in-the-high-masks)
proves pseudorandomness of the unmodified two-view sample for tests
that retain high prefixes and all differences within each affected group.
For unrestricted tests, failure would require a large loss of acceptance
under small offsets shared by rows with the same right endpoint.

[A bounded second moment and a public prediction problem](GSWOneCircular.md#a-bounded-second-moment-and-a-public-prediction-problem)
constructs a score with second moment at most 5/4 on each affine slice.
Under binary LWE, predicting its threshold with inverse-polynomial
advantage suffices. A second version discloses all but a sublinear
number of secret bits. Efficient prediction remains open.

[Signed public mask shifts for all products](GSWOneCircular.md#signed-public-mask-shifts-for-all-products)
expresses genuine acceptance as the mean of a real score on affine
rows. The score preserves the uniform mean square. Transferring this
bound to affine inputs remains open. A separate four-query comparison
uses a common transcript and a single target parity across a matching.

[Many disjoint one-unit tests for one predictor](GSWOneCircular.md#many-disjoint-one-unit-tests-for-one-predictor)
shows that failure would force one predictor to respond to public
one-unit increments on many different high rows. The tests score
prediction of related parities on a common graph of products.

[Resampling a sublinear set of coordinates](GSWOneCircular.md#resampling-a-sublinear-set-of-coordinates)
strengthens the parity bound using the same binary LWE family at a
smaller index. Failure of circular security would force a predictor
of a single bit to be sensitive at almost every other coordinate.

[Resampling a block of products and predicting exterior bits](GSWOneCircular.md#resampling-a-block-of-products-and-predicting-exterior-bits)
proves an exterior parity bound directly from binary LWE and an exact
dimension projection law. Failure of fresh security would force a
prediction loss when adding one coordinate to a resampled block.

[Predicting parity with part of a challenge row erased](GSWOneCircular.md#predicting-parity-with-part-of-a-challenge-row-erased)
gives two sufficient conditions under binary LWE. One hard parity on
the reduced transcript suffices. An alternative uses random parities
after erasing the upper bits of one high row. Both leave the products
on disjoint pairs in the auxiliary input.

[A one-unit challenge with both endpoints removed from the products](GSWOneCircular.md#a-one-unit-challenge-with-both-endpoints-removed-from-the-products)
reduces the unrestricted proof goal under binary LWE to bounding the
effect of adding one to a single high body. Products on disjoint pairs
remain in both branches. The required bound remains open.

[Full access to selected high bodies](GSWOneCircular.md#full-access-to-selected-high-bodies)
extends the threshold result to unrestricted reads of rows touching
logarithmically many coordinates. Under smaller-dimension binary LWE,
only pairs internal to a chosen subset need the threshold restriction.
A necessary condition for failure holds simultaneously over all such subsets.

[Uniform comparison and high-body thresholds](GSWOneCircular.md#uniform-comparison-and-high-body-thresholds)
proves pseudorandomness of the affine comparisons for all efficient tests.
Genuine quadratic hints are pseudorandom for tests using polynomially many
linear thresholds on the high bodies. Unrestricted high-body access remains open.

[A public decision test with affine comparisons](GSWOneCircular.md#a-public-decision-test-with-affine-comparisons)
proves recovery hardness for affine corrections chosen from the complete
low transcript. For the genuine quadratic hints, it suffices to rule out
nearly perfect separation from every efficient affine comparison.

[Binary LWE with deterministic hints from leading mask bits](GSWOneCircular.md#binary-lwe-with-deterministic-hints-from-leading-mask-bits)
gives a sufficient recovery bound with one ordinary binary LWE sample
and one masked hint per pair. The hint depends on the secret and both
masks, using only the top ⌊√k⌋ bits of each low mask entry.

[Exponential error radius and a smaller product coefficient](GSWOneCircular.md#exponential-error-radius-and-a-smaller-product-coefficient)
reduces the remaining question to an inverse-polynomial recovery failure
bound for one explicit distribution of noisy, masked pair products.

[Two intervals of product coefficients on a common trial](GSWOneCircular.md#two-intervals-of-product-coefficients-on-a-common-trial)
shows that failure would give a decoder with exact recovery near the
genuine coefficient and agreement close to half near zero, simultaneously
for every offset in a polynomial interval.

[Joint tests and concentration after removing internal products](GSWOneCircular.md#joint-tests-and-concentration-after-removing-internal-products)
bounds the probability of atypical agreement on an entire block.
The comparison circuit may read every modified equation.

[One bit after removing internal products](GSWOneCircular.md#one-bit-after-removing-internal-products)
shows that failure under binary LWE would yield reliable decoders
whose answers change on half of each chosen block in expectation.
The decoders may read the entire input.

[Polynomially many adaptive vertex reads](GSWOneCircular.md#polynomially-many-adaptive-vertex-reads)
extends the window bound to 2(k+1)²ℓ choices when 2^ℓ is polynomial.
It assumes binary LWE at the smaller dimension (k+1)³.

[Adaptive reads of all bodies touching chosen vertices](GSWOneCircular.md#adaptive-reads-of-all-bodies-touching-chosen-vertices)
extends the window bound to logarithmically many adaptive vertex choices.
Each choice reveals every body touching that vertex in full.

[A logarithmic window in each genuine body](GSWOneCircular.md#a-logarithmic-window-in-each-genuine-body)
proves negligible list recovery for the auxiliary equations when the
answers depend on every mask and all but a logarithmic block of bits
in each body. The proof retains every carry visible above the block.

[Preserving all incident body sums](GSWOneCircular.md#preserving-all-incident-body-sums)
proves a recovery bound for genuine quadratic equations when the list of
answers depends only on all masks, all low digits and each vertex's body
sum. The proof also handles unrestricted lists after a random change
to the upper digits that preserves those sums.

[Recovery with hints on star labels](GSWOneCircular.md#recovery-with-hints-on-star-labels)
proves negligible average recovery under binary LWE for a polynomial
menu of single-coordinate label rules. The verifier works for all labels.
The distribution comparison still needs an extension to the full cut.

[Eliminating polynomial-range hints](GSWOneCircular.md#eliminating-polynomial-range-hints)
shows that the constant-error quadratic decoding lower bound is equivalent
to a bound on recovery with input-dependent hints. The radius changes
with the desired success bound and number of hints.

[Amplifying success over masks](GSWOneCircular.md#amplifying-success-over-masks)
turns a sound test exact on an inverse-polynomial fraction of masks
into one exact on almost all masks at a smaller noise radius.
The quadratic terms remain in the input.

[Exact membership and the limit of local consistency](GSWOneCircular.md#exact-membership-and-the-limit-of-local-consistency)
shows that even exhaustive consistency checking admits spurious
local answers under binary LWE. A proof using local answers must
exploit circuit size. Failure of security would give small tests exact
on all bodies and a polynomial range of radii for almost every mask.

[Local answers and global agreement](GSWOneCircular.md#local-answers-and-global-agreement)
shows that failure under binary LWE would give locally consistent
answers to bounded collections of questions even when no global
witness matches enough rows. Combining the local answers for
general circuits remains open.

[Partial agreement on selected rows](GSWOneCircular.md#partial-agreement-on-selected-rows)
bounds the chance that a uniform system has even 4(k+1)⁴ rows fitting
one secret in low residues. Applying this to general circuits still
requires a lower bound on the fraction of supported outputs.

[One-sided tests on uniform rows](GSWOneCircular.md#one-sided-tests-on-uniform-rows)
gives a polynomial-size construction that preserves all accepted
translations. Showing that it rejects enough uniform inputs for
arbitrary efficient sound tests remains open.

[Zero or one accepted cut translation](GSWOneCircular.md#zero-or-one-accepted-cut-translation)
reduces the remaining step to weak prediction of a bit on ordinary
LWE rows. Multiple matches have exponentially small probability.
Finding the predictor without enumerating the translations remains open.

[One predetermined even layer](GSWOneCircular.md#one-predetermined-even-layer)
isolates the single degree 2⌊N/4⌋. A counting argument bounds false
acceptance even on masks where decoding fails. The required upper
bound on the signed sum at this degree remains open.

[Grouping the full cut by degree](GSWOneCircular.md#grouping-the-full-cut-by-degree)
reduces the remaining comparison to N+1 signed sums. Binary LWE bounds
each sum by a negligible quantity times the square root of the number
of terms. Large layers remain open.

[Disclosed linear hints and the full cut](GSWOneCircular.md#disclosed-linear-hints-and-the-full-cut)
proves a binary LWE comparison when a linear statistic selects both the
labels and the circuit. This bounds each Walsh coefficient in an exact
decomposition of the full gap. Controlling their sum remains open.

[Limits of signed cut expansions](GSWOneCircular.md#limits-of-signed-cut-expansions)
bounds agreement with the full cut for a uniform secret at any fixed
transcript. The joint law of the secret and the real transcript remains open.

[Selecting vertices from the low residues](GSWOneCircular.md#selecting-vertices-from-the-low-residues)
proves binary LWE security for true two-endpoint labels on every edge
touching a selected set. Selection can depend on the sampled low bits.
The remaining edges still use one endpoint.

[Adding the second secret bit](GSWOneCircular.md#adding-the-second-secret-bit)
proves pseudorandomness for labels that XOR one hidden bit with a
publicly computed bit. Failure of fresh security would give a nearly
perfect test when both bits are hidden. Ruling out that test remains open.

[Decoupling the two blocks of cut errors](GSWOneCircular.md#decoupling-the-two-blocks-of-cut-errors)
compares two laws with identical marginals for each whole block. Binary
LWE handles independently chosen labels on native samples. Hiding the
dependence between the blocks remains open.

[One flipped bit in a binary cut code](GSWOneCircular.md#one-flipped-bit-in-a-binary-cut-code)
reduces fresh security to hiding a change in a binary linear code
inside the errors of an independent LWE secret. Every two coordinates
have identical joint distributions in both branches. Hardness for the
complete observation remains open.

[One unit of error in the leading block](GSWOneCircular.md#one-unit-of-error-in-the-leading-block)
reduces fresh security to hiding an additive change of one in one
LWE body. All quadratic errors are identical in the two experiments.
Deriving the required bound from binary LWE remains open.

[Combining short relations over the binary field](GSWOneCircular.md#combining-short-relations-over-the-binary-field)
bounds successful corrections using the common kernel of the rounded
equations. For cyclic differences the guessing cost drops from 2ᴱ to
at most two for E rows. General corrections remain open.

[Noisy corrections and relations between low mask rows](GSWOneCircular.md#noisy-corrections-and-relations-between-low-mask-rows)
extends the query bound to changes of the low digits. Binary LWE rules
out success explained by sufficiently short relations with a small
image modulo two. Arbitrary changes of low masks remain open.

[Adaptive completion queries under binary LWE](GSWOneCircular.md#adaptive-completion-queries-under-binary-lwe)
proves a limitation on searching by membership queries. Even an ideal
oracle that checks the proposed changes only modulo two almost always
returns an all-negative transcript. This bound uses ordinary binary
LWE alone. It leaves the security of the original game open.

[Finding an accepted completion](GSWOneCircular.md#finding-an-accepted-completion)
gives a publicly checkable search criterion using ordinary LWE inputs.
For each choice of high mask digits, a successful recognizer accepts
exactly one vector of high body digits on good masks. A reduction
would need to exploit more than membership in this graph.

[A public test for one displaced equation](GSWOneCircular.md#a-public-test-for-one-displaced-equation)
reduces fresh security to a lower bound on the errors of a Boolean circuit.
The test receives one masked system. The two cases differ by adding D to
one body. The lower bound from binary LWE remains open.

[Uniform modular preimage recovery](GSWOneCircular.md#uniform-modular-preimage-recovery)
gives a necessary consequence of failure of the original game under
binary LWE. A statistical argument based on discarding pair coordinates
faces a public invertibility test even if it mixes the coordinates first.
Computational hardness of the resulting search remains open.

[Counting compatible secrets with noise](GSWOneCircular.md#counting-compatible-secrets-with-noise)
bounds the number of solutions to any fixed product system by 2N+1
for polynomial errors and sufficiently large parameters. It rules
out the direct image-size argument that retains all product coordinates.
The bound gives no efficient method for finding a solution.

[Independent LWE secret and correlated errors](GSWOneCircular.md#independent-lwe-secret-and-correlated-errors)
moves the quadratic dependence to an error distribution sampled
independently of the new LWE secret. Hardness of this correlated
distribution under ordinary binary LWE remains open.

[Adaptive corrections on ordinary LWE](GSWOneCircular.md#adaptive-corrections-on-ordinary-lwe)
gives a sufficient condition for fresh security. A circuit given
ordinary narrow LWE may choose every coefficient and body of a system
of approximate product equations. The missing step is to construct
such a circuit with inverse-polynomial joint success.

[One equation per unordered pair](GSWOneCircular.md#one-equation-per-unordered-pair)
combines the public batch and the hint. Failure of fresh security
under binary-secret LWE would give a circuit recovering all secrets
under all polynomially bounded errors for almost every system of
uniform masks. Each equation still contains one secret product.

[Recovery at a smaller modulus](GSWOneCircular.md#recovery-at-a-smaller-modulus)
shows that failure would give a solver using only 2(k+1) bits per
word in both the public batch and the hint. It must tolerate every
polynomial error bound on an infinite subsequence.

[Recovery from one public batch](GSWOneCircular.md#recovery-from-one-public-batch)
reduces the ordinary samples needed for simultaneous recovery to the
native public sample count. The solver still receives a separate hint
that approximates the quadratic GSW signal.

[Simultaneous recovery from approximate hints](GSWOneCircular.md#simultaneous-recovery-from-approximate-hints)
shows that failure of fresh security would give one polynomial-size
circuit that works for every secret, bounded error and qualifying hint
on almost all pools of ordinary masks. This uses binary-secret LWE at
the original dimension. Ruling out such recovery remains open.

[One parity on ordinary LWE](GSWOneCircular.md#one-parity-on-ordinary-lwe)
uses binary-secret LWE at the original dimension. It suffices to
approximate the XOR of the verified fixed-point indicators with two
one-sided errors. Lean checks a circuit for affine systems whose
right-hand sides can be unknown.

[Third differences with sparse exceptions](GSWOneCircular.md#third-differences-with-sparse-exceptions)
allows arbitrary Boolean degree when efficiently computed vectors span
most third differences. The bound uses binary LWE at dimension
⌊√((k+1)⁵)⌋ and keeps the same-key public rows.

[Approximate responses across layouts](GSWOneCircular.md#approximate-responses-across-layouts)
allows a different approximation and a different hidden block on each
draw. For polynomially many prescribed layouts, even one qualifying
approximation is negligible under binary LWE at dimension ⌊√((k+1)⁵)⌋.

[Random parity probes for dense interactions](GSWOneCircular.md#random-parity-probes-for-dense-interactions)
also rule out successful recovery when the restricted feedback has
logarithmic Boolean degree and its third differences lie in a subspace
of dimension at most a quarter of the secret length. This uses the same
binary LWE assumption as the sparse case.

[A span test for sparse third differences](GSWOneCircular.md#a-span-test-for-sparse-third-differences)
rules out successful fresh recovery with few interacting triples of
guess bits under binary LWE at dimension ⌊√((k+1)⁵)⌋. The remaining
case requires many such interactions on the same successful draw.

[Deciding whether a successful completion exists](GSWOneCircular.md#deciding-whether-a-successful-completion-exists)
keeps the genuine GSW shift in a yes-or-no question. Under binary
LWE the planted matrix looks uniform even with (k+1)⁵+k²+1 disclosed
bits including the anchor. An efficient approximation to the decision
predicate with negligible error in the two specified cases would prove
fresh security.

[Joint hiding in the planted matrix](GSWOneCircular.md#joint-hiding-in-the-planted-matrix)
extends the subset-sum result to arbitrary assignments on (k+1)⁵+k²
non-anchor bits. Under binary LWE, fresh security is equivalent to
bounding genuine recovery when a replacement shift fails to preserve
a selected block of k bits.

[One bit of a public subset sum](GSWOneCircular.md#one-bit-of-a-public-subset-sum)
is hidden under binary LWE at dimension (k+1)³−1 even when the number
of secret bits is k² below the output bit length. The observer sees
all coefficients and the sum. The genuine GSW controls remain outside
this experiment.

[Parity with half the secret disclosed](GSWOneCircular.md#parity-with-half-the-secret-disclosed)
uses binary LWE at dimension (k+1)³−1. In the planted matrix experiment,
a random parity on a disjoint block of (k+1)² bits remains hard after
disclosing half the secret. The open case is successful recovery with
the genuine shift when substitutions fail to predict that parity.

[Predicting one parity of another opening](GSWOneCircular.md#predicting-one-parity-of-another-opening)
reduces even a weak correlation with any other opening to ternary
SIS under binary LWE at dimension k+1. The missing step is to obtain
such a correlation from successful fresh recovery.

[Simultaneous changes on disjoint blocks](GSWOneCircular.md#simultaneous-changes-on-disjoint-blocks)
gives a family of distinct correct answers in the packed experiment.
All inputs share the same bodies. Each mask column depends on at most
one selector bit. The probability of finding such a family around
the sampled secret remains to be bounded.

[Many correct extensions after every prefix](GSWOneCircular.md#many-correct-extensions-after-every-prefix)
shows that one common set of correct answers must branch at every
eligible prefix. A bound on adaptive column queries rules out some
successes. Ruling out these branching sets for general circuits remains open.

[Distinct partial secrets on typical draws](GSWOneCircular.md#distinct-partial-secrets-on-typical-draws)
replaces the weighted count by an ordinary event probability. The open
case requires exponentially many distinct correct partial secrets on
one draw, even though compatible substitutions are rare.

[Partial answers with a hidden LWE column](GSWOneCircular.md#partial-answers-with-a-hidden-lwe-column)
connects the fresh game to the partial recovery bound on a real LWE
column. Security now reduces to bounding the contribution of matrices
with few compatible substitutions relative to the number of correctly
decoded secrets. That bound remains open.

[One noisy matrix and a binary kernel vector](GSWOneCircular.md#one-noisy-matrix-and-a-binary-kernel-vector)
gives an equivalent search problem with no ciphertext bodies in the
solver input. The extra information about the kernel vector is a sparse
affine shift of the noisy matrix. Controlling this shift remains open.

[Correct answers with almost all mask entries fixed](GSWOneCircular.md#correct-answers-with-almost-all-mask-entries-fixed)
bounds fresh recovery when few supported secrets decode correctly after
varying only internal quadratic mask entries. An efficient filter may
discard exceptional inputs. Finding suitable filters for arbitrary
decoders remains open.

[Detecting many fixed points](GSWOneCircular.md#detecting-many-fixed-points)
reduces the original game to recognizing compressed inputs on which
many candidate secrets each decode to themselves. A test may miss
a negligible fraction of total successful probability. Constructing
such tests for general decoders remains open.

[Partial recovery under signal replacements](GSWOneCircular.md#partial-recovery-under-signal-replacements)
rules out successful runs where many other signal strings reproduce
the answer outside a prescribed set of coordinates. The case with few
such replacements remains open.

[A unique binary kernel vector in two uniform matrices](GSWOneCircular.md#a-unique-binary-kernel-vector-in-two-uniform-matrices)
gives an equivalent recovery game. A unique witness exists with
probability at least 1/4. Ordinary binary LWE rules out recovery from
the matrices alone. The open step concerns a transcript generated from
the witness.

[Upper bounds from half-length labels](GSWOneCircular.md#upper-bounds-from-half-length-labels)
gives an equivalent condition with an unscaled mean on independent inputs.
Binary LWE handles resampling within each class. Bounding the original
decoder using the class label alone remains open.

[Recovery at one fixed target](GSWOneCircular.md#recovery-at-one-fixed-target)
gives an equivalent sampler under binary-secret LWE. A sufficient rank
criterion now applies to the decoder's success probabilities alone,
before checking the modular relation.

[Approximation of exact paired recovery](GSWOneCircular.md#approximation-of-exact-paired-recovery)
bounds fresh recovery using the rank and mean squared error of a test
on ordinary matrices. The raw opening constraint alone has nearly full
rank. The decoder's joint success event is the object to approximate.

[Leakage and the rank of the paired verifier](GSWOneCircular.md#leakage-and-the-rank-of-the-paired-verifier)
allows one full secret and n/2 − k bits of leakage about the other
before planting. A separate bound on the actual verifier removes any
fixed real subspace of dimension at most 2^(n/2) times a polynomial.

[Planting two modular openings](GSWOneCircular.md#planting-two-modular-openings)
gives a direct sampler and public verifier for a game equivalent to
fresh circular security. Binary LWE rules out finding a short relation
even given one full opening. The two separate GSW observations remain
the open case.

[Uniform modular targets and quadratic offsets](GSWOneCircular.md#uniform-modular-targets-and-quadratic-offsets)
isolates the high quadratic offsets and proves hardness for polynomial
lists chosen independently of the uniform challenge.

[Successful answers on one modular fiber](GSWOneCircular.md#successful-answers-on-one-modular-fiber)
bounds the probability that a challenge-dependent list covers a genuine
successful answer. This restricts the remaining game to instances where
differences of valid answers span more than n/2 − k binary dimensions.

[Uniform SIS and binary preimages](GSWOneCircular.md#uniform-sis-and-binary-preimages)
uses binary LWE at dimension k+1. The compression seed packs bijectively
into a uniform (k+1) by n matrix. `uniform_hard` and `ordinary_hard`
prove hardness of ordinary ternary SIS and binary preimage search with
an independent uniform target. `assisted_transfer` compares fresh recovery
to binary preimage search using a correlated observation of a preimage.
Removing this observation remains open. `circular_iff_split` gives an
alternative two-view formulation with an exactly uniform SIS matrix.

[DigitResponse.circular_iff_openings](GSWOneCircular.md#two-public-openings)
equates circular security under binary LWE at dimension (k+1)³ with
hardness of producing two distinct openings of a public prefix in
separate calls on correlated views. A win gives a short kernel vector
of the public mask matrix with an identity block. `local_secure`
proves negligible success from one view even given its secret.
The two-view hardness statement remains open.

[DigitResponse.circular_iff_double](GSWOneCircular.md#two-supported-matrices-with-common-public-rows)
uses binary LWE at dimension (k+1)³ to equate circular security with
hardness of solving two correlated structured SIS instances separately.
A win requires two distinct matrices with common masks and public rows,
fresh support for the respective secrets, valid short relations and
correct secret parities. The hardness of this game remains open.

[DigitResponse.few_words_secure](GSWOneCircular.md#adaptive-reads-of-quadratic-bodies)
uses binary LWE at dimension d = (k+1)³. It proves negligible fresh
structured SIS success when the output parities on each common batch
require at most n − d (⌊log₂ n⌋ + 1) − k adaptive body reads.
The common batch includes all masks and public rows.

[DigitResponse.failure_iff](GSWOneCircular.md#high-digits-and-witness-parities)
restricts possible circular failures to structured SIS solvers producing
more than 2^(n−k) distinct valid parity vectors as high body digits vary,
with low list agreement when only high quadratic control digits change.
The first restriction is unconditional. It rules out unbounded modular
ring expressions for the mask coefficients. The second uses native
binary LWE. General Boolean circuits remain open.

[Orientation.auxiliary](GSWOneCircular.md#revealing-a-shuffled-plaintext)
proves security under binary LWE at d = (k+1)² for messages chosen from
the pairwise shuffled secret and a polynomial-valued label, both revealed
to the observer. [Limit.insufficient](GSWOneCircular.md#the-limit-of-the-order-estimates)
proves the high-order, permutation-average and fixed-list bounds alone
do not imply security for abstract acceptance tables.

[Orientation.depth_mixed](GSWOneCircular.md#high-orders-under-binary-lwe)
proves negligible unnormalized mixed differences for all polynomial
observers at orders m with 2^max(d−m,0) polynomially bounded, assuming
binary LWE at d = (k+1)². `Orientation.two_orders` gives a sufficient
smaller order under that same assumption. The gap between orders is open.

[Orientation.uniform_order](GSWOneCircular.md#disjoint-exchanges) gives
one growing order of disjoint exchanges per circuit budget and negligible
tolerance. Bounding all mixed differences at that order suffices for
circular security. This covers sums of terms depending on boundedly
many label positions. The general circuit case remains open.

[Orientation.circular_iff_pair](GSWOneCircular.md#exchanging-the-first-two-controls)
reduces the original game under native binary-secret LWE to exchanging
the first two stored control ciphertexts with the public rows unchanged.
`Orientation.pair_failure_iff_matrix` equates failure with solving
structured SIS on the full fresh key. The fixed exchange remains open.

[Lifted.matched_secure](GSWOneCircular.md#resampling-with-fixed-pair-parities-and-hamming-weight)
covers every polynomial observer when the message is resampled with
the same weight, the same XOR on d disjoint pairs and all other bits
unchanged. It assumes binary LWE at d = (k+1)². The probability of
resampling the exact secret is at most (n+1)·2⁻ᵈ. The remaining
four-term comparison in `Lifted.circular_iff_matched` is open.

[Lifted.failure_iff_matrix](GSWOneCircular.md#one-short-relation-on-the-entire-fresh-key)
equates failure under native binary LWE with finding any nonzero short
kernel vector of a structured matrix containing the entire original key.
The solver gets only the matrix. Binary LWE proves hardness for independent
messages. For the same masks and errors, uniqueness up to sign holds
simultaneously for all messages except with probability at most 2·2⁻ᵏ
for k ≥ 3. The cost of going from independent messages to self-encryption
remains unresolved.

[Adaptive.point_secure](GSWOneCircular.md#adaptive-coordinate-reads)
proves negligible whole-secret recovery with all public rows and bodies
visible when the transcript omits k coordinates per control mask.
This uses binary LWE at the smaller dimension (k+1)³. The omitted
coordinates may depend on the transcript.

[Isolated.circular_iff_uniform](GSWOneCircular.md#unique-completion-on-a-uniform-matrix)
compares circular security to polynomial proposals on a key restored
by finite search from a uniform SIS matrix and independent side
information. Revealing (k+1)² + 2k + 2 label bits permits unique
restoration with substantial probability. The search has no polynomial
bound. Efficiently simulating successful proposals remains open.

[BodyBit.circular_iff_full and BodyBit.secure](GSWOneCircular.md#one-hidden-bit-per-public-body)
use a projection of the public errors at the native dimension. Binary
LWE bounds assisted SIS success even given the secret, all masks, all
controls and all but one bit per public body. Transferring full-key
success to this experiment remains open. `BodyBit.list_bound` rules
out recovering the original error vector even with an exponential list
of the stated size.

[NativeSIS.sis_of_binary and Fine.log_bound](GSWOneCircular.md#native-sis-hardness-and-logarithmic-precision)
derive native uniform SIS hardness from the original binary LWE
assumption. For each inverse polynomial target, the assisted solver
can see all but logarithmically many low bits per public word.
`Fine.circular_of_log_transfer` still needs a proof of `LogTransfer`.

[NativeSIS.circular_iff_full and assisted_iff](GSWOneCircular.md#sis-at-the-native-dimension)
use a common projected SIS check at the native dimension. The full-key
experiment is equivalent to circular security under binary LWE. The
experiment with the projection, secret, controls and high public digits
is equivalent to ordinary SIS hardness. Transferring success between
the two experiments remains open.

[Spectrum.system_success_iff_rank_bias](GSWOneCircular.md#rank-and-structured-sis)
equates success on the structured short-relation problem under native
binary LWE with a biased public error predictor whose response changes
have high expected rank infinitely often. The solver receives the
correlated controls. [Transfer to ordinary SIS](GSWOneCircular.md#transfer-to-ordinary-sis)
remains conditional.

[SingleError.circular_iff_bit](GSWOneCircular.md#predicting-one-public-error-parity)
reduces the open problem to predicting the low bit of one public
error given the full stored key. The row may be fixed in advance.
Under native binary LWE, security is equivalent to negligible
absolute prediction bias for all polynomial-size Boolean circuits.

[Rigidity.unique_bound and ErrorBits.circular_iff_errors](GSWOneCircular.md#uniqueness-up-to-sign-and-public-error-parities)
show that the public system has only the planted short witness and
its negative except with probability at most 2·2⁻ᵏ for k ≥ 3. Under
native binary LWE the circular game is equivalent to hardness of
predicting all public error parities jointly. Kernel search is secure
if those output parities ignore control bodies, even when all other
output bits depend on them.

[PublicRelation.System.failure_iff_system](GSWOneCircular.md#short-relations-on-all-original-public-rows)
uses the original public masks A and bodies b directly. Under native
binary LWE, circular failure is equivalent to finding any nonzero short
kernel vector of [b | −Aᵀ | −I] given the full fresh key. Binary LWE
rules this out when the support of the mask coefficients ignores the
control bodies. Their unrestricted use remains open.

[PosteriorSpread.circular_iff_subset](GSWOneCircular.md#recovery-on-subsets-of-uniform-sis-matrices)
shows that one inverse-polynomial fraction of uniform SIS challenges
per high-bit circuit suffices. The subset may depend on the circuit.
Proving negligible conditional success on such a subset remains open.

[Posterior.circular_iff](GSWOneCircular.md#uniform-sis-with-the-conditional-stored-view)
gives an equivalent SIS game under native binary LWE with an exactly
uniform matrix and a correlated stored view. For k ≥ 3 the change in
success is at most (3/2) · 2⁻ᵏ. Removing the conditional view from
the solver's input remains open.

[Counts.circular_iff_changes](GSWOneCircular.md#how-many-output-bits-must-change-on-a-correct-recovery)
uses binary LWE at dimension D = (k+1)³. On the genuine full key, correct
recovery together with at most D changes in the answer for an inverse
polynomial fraction of tangent corrections has negligible probability.
The correction block may depend on the secret before the fresh draw.
Correct recoveries with larger output changes remain open.

[Counts.circular_iff_abundant](GSWOneCircular.md#checking-a-rounded-public-prefix-on-the-genuine-key)
uses binary LWE at dimension t² with t = k+1. A circuit sees the genuine
full key and wins by producing any passing string for a rounded check
of the first t² public columns, on instances with at least 2^(t⁵)
passing strings. Wrong passing answers have negligible probability.
Bounding correct answers remains open.

[Counts.proposal_test](GSWOneCircular.md#extracting-two-approximate-matches)
compiles two guesses into a binary-LWE test at dimension t². Its
advantage is at least half the square of the average probability of
reaching an approximate collision group after any one guess is removed.
Matching the leading t bits of each syndrome coordinate suffices for
peers. Producing proposals with nonnegligible probability from a
circular distinguisher remains open.

[Counts.circular_iff_syndrome](GSWOneCircular.md#an-independent-uniform-sis-matrix)
uses an independent uniform SIS matrix. Under binary LWE at dimension
t³ with t = k+1, failure of circular security implies nonnegligible
probability of simultaneous recoveries giving at least 2^(2t⁵−2t⁴)−1
distinct short solutions on that matrix. The conditional reduction to
uniform SIS still needs efficient second-secret extraction.

[Counts.circular_iff_blocks](GSWOneCircular.md#simultaneous-recoveries-and-sis-witnesses)
under binary LWE at dimension d = (k+1)³ leaves genuine recovery on
secrets with fewer than (4d+1)^d · 2^k effective mismatch sets.
In an equivalent compressed experiment, for each block in a polynomial
list there must be at least (k+1)^d simultaneous successful secrets
sharing counts, exterior bits and public rows. Their differences
give distinct short SIS vectors on the same structured matrix.
Efficient extraction on uniform SIS inputs remains open.

[Counts.compression_iff_oneWay](GSWOneCircular.md#direct-sis-with-secret-dependent-labels)
equates `LabelCompression` with whole-secret one-wayness without any
hardness assumption. Counting alone bounds the short public block
experiment by 2⁻³ᵏ for every decoder within the label budget.

[Counts.failure_iff_grid_sis](GSWOneCircular.md#rounded-keys-and-sis)
under native binary LWE equates circular failure with joint SIS success
using a deterministically rounded batch. The witness requires neither
the challenge generator's random offsets nor the original noise tape.
`grid_uniform` proves statistical closeness of the matrix marginal to
uniform. Removing the correlated rounded batch remains open.

[Counts.failure_iff_lifted](GSWOneCircular.md#smaller-modulus-with-an-exact-sis-witness)
under native binary LWE equates circular failure with joint SIS success
from a batch modulo 2^(2(k+1)) for k ≥ 1. A correct guess gives an
exact short witness at the original SIS modulus using only this batch.
The matrix marginal is statistically close to uniform. The transfer to
ordinary SIS via a matrix-only draft still assumes `RadixRetention`.

[Counts.separation_bound](GSWOneCircular.md#sis-with-the-secret-and-a-partially-visible-key)
compares the projected SIS challenge to an independent uniform matrix
even given the secret and every key bit except the low digits of the
projected public prefix. The statistical loss is negligible. A solver
using this information transfers to ordinary SIS by fixing advice.
Producing a short witness on successful high-bit recoveries remains open.

[Counts.high_joint_failure](GSWOneCircular.md#high-bits-suffice-for-the-projected-sis-guess)
under native binary LWE equates circular failure with projected joint SIS
success using only the top 2(k+1) bits of each word for the secret guess
for k ≥ 1. The residual uses the full public prefix. Transfer to ordinary
SIS still requires a completion satisfying `HighPreserves`.

[Counts.coarse_secure](GSWOneCircular.md#noise-tolerance-on-a-fixed-signed-sis-instance)
uses the fresh error distribution to tolerate path-dependent phase errors
up to B = t⁴ + 2^(t²−2t), with t = k+1 and k ≥ 1. Under binary LWE at
dimension t², outside negligible successful mass every line requires a
column distinguishing B+2 changes to its body and, separately, to each
active mask entry under the stated measurement condition.

[Counts.solver_sketch_secure](GSWOneCircular.md#joint-measurements-on-a-fixed-signed-sis-instance)
allows joint measurements of masks and bodies across the entire stored
view. Under binary LWE at dimension (k+1)², successful signed SIS
solutions have negligible mass when one line admits only polynomially
many measurement values after suitable matrix-preserving changes.
`Counts.failure_large` isolates the remaining successes for the same
solver simultaneously across all lines.

[Counts.low_secure](GSWOneCircular.md#adaptive-reads-of-active-mask-entries)
bounds genuine recovery under binary LWE at dimension (k+1)². Except
with negligible probability, a successful adaptive trace covers more
than (k+1)⁶ distinct unordered off-diagonal pairs. Coverage requires
one control column with every mask entry at a set secret bit marked.
Full-input circuits may cover all pairs.

[Worst.failure_cases](GSWOneCircular.md#when-does-failure-imply-an-ordinary-sis-solver)
isolates the remaining alternative to breaking native binary LWE or
uniform SIS. A single recovery circuit could succeed on genuine keys
and with exhaustive selection while every polynomial draft fails after
repair. Ruling this out would suffice for the ordinary SIS reduction.

[SignedSIS.failure_iff](GSWOneCircular.md#signed-short-vectors) extends
the equivalence under native binary LWE to arbitrary nonzero signed
vectors of infinity norm at most one on an augmented structured matrix.
`SignedSIS.matrix_only` proves hardness given only that matrix. The
solver in the equivalence also receives the correlated GSW view.
[SignedDensity.uniform](GSWOneCircular.md#solvability-of-the-signed-system)
bounds the probability of any signed solution on a uniform matrix of
the same shape by 2⁻ᵏ for k ≥ 1. A reduction to binary LWE or ordinary
SIS at suitable parameters remains open.

[Fragile.signed_secure](GSWOneCircular.md#predicting-selected-bits-and-balanced-functions)
allows the full view under binary LWE at dimension (k+1)² if, on every
batch, k selected prefix magnitudes on some line are determined by
the masks and bodies whose internal pairs have a logarithmic vertex
cover. On original keys, `Fragile.circular_iff_tags` isolates correct
inputs without a certificate for a balanced k-bit function.

[Fragile.repeatable_secure](GSWOneCircular.md#solving-the-same-matrix-after-correction)
removes the requirement for certificates on every input when bounding
the mass of repeatable solutions. The matrix stays identical. Under
binary LWE at dimension (k+1)², only negligible mass admits any solution
whose prefix enables efficient attempts to solve again on corrected
controls with inverse-polynomial probability. `circular_iff_isolated`
leaves open the mass of original successes outside this event.

[Fragile.list_hit_secure](GSWOneCircular.md#revealing-the-exterior-of-a-signed-solution)
allows every solution bit outside one line to select a prediction
circuit. Even with all masks, the public rows and controls outside
internal pairs, predicting a balanced k-bit word on that line for any
valid solution has negligible planted mass under binary LWE at dimension
(k+1)². A polynomial list of choices is allowed. Full-view successes
missed by the list remain open.

[Fragile.circular_iff_rare](GSWOneCircular.md#keeping-the-high-bits-of-every-pair-pivot)
isolates original successes with low probability of solving again
after refilling only O(log k) shifted bits per pair pivot. The retained
view preserves all combinations invariant under pair shifts and the
high digits of each shifted pivot. The signed SIS matrix stays identical.
The proof bounds frequent refill success under binary LWE at (k+1)².
It leaves the sparse case open.

[Fragile.circular_iff_trials](GSWOneCircular.md#restoring-products-from-a-single-trial-word)
uses one D-bit trial word for all internal pairs of a line, where
D = (k+1)². The true word restores the original view. Under binary LWE
at D, outside negligible mass, more than (D − √(D(k+1)))/2 positions
on every line have error above (1 − 1/kᵖ)/2 for uniform trials, for
each fixed p. Correct original answers with this property remain open.

[Fragile.failure_adaptive](GSWOneCircular.md#choosing-the-predicted-positions-after-correction)
shows that under depth-dimensional binary LWE, a failure would yield
one original-key recovery circuit retaining non-negligible success
outside every polynomial list of tests that select k+1 distinct hidden
positions and predict them after seeing corrected controls.

[Fragile.circular_iff_unstable](GSWOneCircular.md#rerunning-a-solver-on-the-same-signed-matrix)
reduces the remaining signed SIS case under binary LWE at dimension
(k+1)² to successes where rerunning the solver after correction changes
close to half of the prefix magnitudes on each of a polynomial list
of windows. The signed matrix stays fixed. The bound follows from
[an existence bound for every valid solution](GSWOneCircular.md#adaptive-tests-for-every-signed-solution).

[Worst.circular_iff and circular_kernel](GSWOneCircular.md#one-hard-secret-for-each-recovery-circuit)
show that it suffices to prove negligible conditional recovery for one
secret sequence per polynomial circuit family. Equivalently, failure
under binary LWE yields one family solving the normalized prefix
kernel equation with inverse-polynomial probability on every secret
at the same infinitely many parameters. The reduction uses one fresh
stored key, including its public rows. The remaining task is to prove
such a hard sequence exists for each family.

[Worst.circular_iff_face](GSWOneCircular.md#fixing-all-but-a-chosen-set-of-secret-bits)
lets us prescribe any hidden coordinates. Under native binary LWE it
suffices to prove negligible verification on one exterior assignment
per recovery family. With binary LWE at the hidden dimension,
`Worst.faces_of_circular_failure` forces a simultaneous gap against
all polynomial lists of affine replacements on every face. Bounding
the original internal quadratic terms remains open.

[Worst.shrink_average and circular_iff_prior](GSWOneCircular.md#recovering-a-smaller-hidden-secret)
reduce full recovery to recovery on an r-row batch containing only
internal quadratic terms, with all M columns and no exterior input.
Uniform average success transfers without loss. For each polynomial
budget it also suffices to find a single distribution on the hidden
bits that is hard for every decoder of that size.

[Worst.affine_mass and graph_mass](GSWOneCircular.md#exact-affine-agreement-on-hidden-pairs)
show that a polynomial list of fixed affine phases matches all hidden
unit-weight pair signals with negligible probability under a hard prior.
For selected pairs the sharp count per phase is the number of independent
sets of the corresponding graph. These bounds concern exact agreement
before noise. They leave acceptance after SIS repair open.

[Disclosure.grouped_statistical](GSWOneCircular.md#all-bodies-and-adaptive-groups-of-mask-rows)
proves statistical security for observations retaining all bodies and
up to n−k mask group sums per column, with partitions allowed to depend
on the observation as specified by `grouped`. Even a test given the
secret after observation has negligible advantage against uniform.
`Disclosure.circular_iff_remaining` removes full-view recovery successes
covered by lists from these observations under native binary LWE.
General circuits may retain every mask entry.

[Disclosure.probes_secure and circular_iff_changed](GSWOneCircular.md#adaptive-linear-measurements-followed-by-full-public-masks)
extend the result to arbitrary linear mask measurements over the
power-of-two modulus. Under native binary LWE, efficient recovery is
negligible even when all public masks are revealed after the measured
transcript. For unrestricted recovery the remaining event requires
a successful output that changes under a permitted mask translation
preserving the transcript, all bodies and every public mask.

[Selective.public_secure](GSWOneCircular.md#choosing-measurements-after-seeing-the-full-public-key)
allows the entire public key to guide measurements from the start.
This uses binary LWE in dimension (k+1)³ and r+k ≤ (k+1)⁵ for r
linear measurements per control column. `Selective.transfer` applies
to every efficient recovery circuit. `Selective.circular_iff_missed`
leaves recovery missed by a transcript predictor in the game with only
the public columns compressed.

[Selective.incident_secure](GSWOneCircular.md#fully-visible-controls-touching-a-fixed-set-of-bits)
adds full access to controls touching a fixed set S of secret bits,
under binary LWE in dimension (k+1)³ and |S|+r+k ≤ (k+1)⁵.
With h additional bits of slack, `Selective.circular_iff_diffuse`
reduces unrestricted security to bounding successful recovery in
the translated experiment on transcripts where every secret accounts
for less than a 2⁻ʰ fraction of the successful draws.

[Counts.entries_secure](GSWOneCircular.md#binary-compression-and-separate-measurement-budgets)
proves negligible recovery under binary LWE at dimension t³ with
t = k+1. A decoder may see all bodies and masks except k entries
per active control column internal to a fixed set of t⁴ secret indices.
The omitted positions may differ by column and are fixed before key
generation. Binary compression reduces the hash to t³ integer counts.
[Counts.circular_iff_redraw](GSWOneCircular.md#replacing-a-few-entries-per-remaining-mask)
leaves full-view successes where an independent replacement of those
entries rarely reproduces the original output.

[Selective.circular_iff_many](GSWOneCircular.md#recoverable-secrets-sharing-a-random-linear-code)
under the same binary LWE assumption and |S|+h+k ≤ (k+1)⁵ characterizes
circular failure by noticeable probability of at least 2ʰ recoverable
secrets sharing a code, including the sampled secret.
`Selective.alternatives` yields distinct short relations from the other
secrets. Producing a second secret efficiently from the uniform matrix
remains open.

[Selective.circular_iff_link](GSWOneCircular.md#checking-the-link-to-the-remaining-controls)
under binary LWE in dimension (k+1)² reduces the original goal to a
hash check after full-view recovery. Ordinary SIS rules out false
matches in both experiments. Acceptance is negligible when the remaining
controls use an independent secret. Bounding the change when those
controls use the same secret remains open.

[Selective.circular_iff_hash_prediction](GSWOneCircular.md#predicting-one-bit-omitted-from-the-residual-controls)
reduces the link comparison to prediction of a single secret bit under
binary LWE at dimension (k+1)². The residual controls use a fixed bit
at that position. They give exactly 1/2 prediction success by themselves.
The remaining question is whether checking a decoder output against
the true linear hash can give positive non-negligible prediction
advantage. Ordinary SIS bounds false matches only.

[Fragile.certified_secure](GSWOneCircular.md#how-many-distinct-secret-pairs-must-determine-a-correct-output)
under binary LWE at dimension (k+1)² rules out noticeable correct
recovery on inputs where all masks and bodies involving at most
(k+1)⁶ unordered pairs determine the output up to any fixed number
of bit errors. The bodies may be chosen separately at each input.
`Fragile.circular_iff_hard` leaves correct recovery without such
a certificate open.

[Fragile.covered_secure](GSWOneCircular.md#certificates-with-a-small-vertex-cover-on-one-line)
extends the certificate bound to (k+1)⁶(1+l) distinct pairs for
l = c floor(log₂(k+1)) and each fixed natural c. A certificate of
any size also qualifies if at most l bits touch all its internal
pairs on one grid line. `Fragile.circular_iff_uncovered` leaves
successful recovery requiring larger covers on every line open.

[Fragile.local_secure](GSWOneCircular.md#hamming-concentration-on-each-corrected-line)
allows a certificate to constrain only the output bits on one grid
line and tolerate errors on a quarter of those bits. Under binary
LWE at dimension (k+1)², `Fragile.simultaneous_secure` proves that
after affine correction on each line the error fraction is near one
half simultaneously. `Fragile.circular_iff_sensitive` leaves open
correct recovery when the decoder's own answer induces this sensitivity.

[Worst.uniform_of_failure](GSWOneCircular.md#transfer-to-ordinary-sis)
reduces circular failure under native binary LWE to solving uniform
SIS **conditional on** `Preserves`. [Worst.loss_small and search_bound](GSWOneCircular.md#repair-and-selection-on-a-uniform-sis-challenge)
bound inconsistent acceptance after repair by 2⁻ᵏ and prove a total
loss of at most (5/2) · 2⁻ᵏ for unrestricted selection, for k ≥ 3.
[Worst.circular_of_retention](GSWOneCircular.md#circuit-cost-of-the-sis-solver)
proves a polynomial gate bound for the composed SIS solver given
polynomial draft and recovery circuits. Finding drafts that retain
enough acceptance remains open.
[Worst.uniformSIS_of_binary](GSWOneCircular.md#binary-lwe-assumption-for-the-compiled-test)
derives the uniform SIS assumption from binary LWE in dimension (k+1)².
This smaller dimension also supplies native hardness via padding.
Under that assumption, `Worst.circular_iff_retention` shows that
`Retention` is equivalent to the original security goal.

[Worst.circular_of_isolated](GSWOneCircular.md#cancelling-residuals-from-two-repaired-views)
uses the short difference of two distinct repaired answers to solve
uniform SIS. Under `Hard depth`, projections of genuine keys where a
set of pairwise close answers retains inverse-polynomial probability
after removing any one answer are negligible for each polynomially
bounded draft family. Bounding success outside this event remains open.

[Worst.list_secure](GSWOneCircular.md#choosing-among-correlated-sis-observations)
proves negligible projected SIS success under `Hard depth` even when
an unrestricted selector sees the full fresh key and chooses among
polynomially many efficient proposals. Each proposal can use all masks
and its own additive observation of (k+1)³ body residues together with
the projected matrix. Outputs outside the list remain open.

[Cycle.lists_secure and circular_iff_orbit](GSWOneCircular.md#partial-agreement-along-feedback-iterations)
control unusually high or low agreement with the actual secret along
feedback iterations for a polynomial list of correction plans. On
successful keys this excludes even approximate descriptions by maps
of bounded binary degree and polynomial image size that fix the secret,
subject to the stated error budget.

[Cycle.visible_secure and circular_iff_hidden](GSWOneCircular.md#parity-lists-chosen-on-the-key)
allow (k+1)^(4d) extra parity terms chosen on each key for the d-th
power of the feedback score. This excludes recovery with a score
supported on at most (k+1)⁴ arbitrary parities per draw. The new
joint condition still concerns the structured binary kernel problem.

[Cycle.sparse_fitted and circular_iff_sparse](GSWOneCircular.md#projecting-the-feedback-score)
use ordinary binary LWE to exclude genuine recoveries whose feedback
agreement score lies in the span of a fixed polynomial list of parity
signs of arbitrary width. In particular, `Cycle.feature_secure` allows
each output its own logarithmic list of parities and a truth table
that can vary across draws. The joint condition also
retains the public kernel check and per-key rank and distance bounds.
The surviving probability for an unrestricted circuit remains open.

[Cycle.hamming_shift and circular_iff_hard_keys](GSWOneCircular.md#hamming-distance-on-accepted-keys)
show that arbitrary efficient helpers on random differences of unit
cycle walks agree with a publicly accepted original answer on close
to half the bits, except with negligible joint probability. This
forces high rank of the raw overlap matrix on individual successful
keys. Bounding genuine success among the remaining keys is open.

[Cycle.mean_secure and robust_reduction](GSWOneCircular.md#approximation-on-genuine-keys)
allow negligible mean error on genuine keys and random differences of
unit cycle walks. A circular security failure under binary LWE would
give one efficient family with nonnegligible recovery and an explicit
inverse polynomial lower bound on the error of every polynomial
translation model for any 2k output bits on its successful parameters.
Excluding these families remains open.

[Cycle.partial_secure and kernel_obstruction](GSWOneCircular.md#partial-recovery-with-polynomially-many-features)
prove negligible recovery of any fixed set of at least 2k secret bits
under native binary LWE when those outputs have polynomially many
shared translation features. The features can differ by bit. This
extends the constant bound in `Cycle.bitwise_secure`. A successful
kernel solver would have to retain nonnegligible success on parameters
where fewer than 2k bits meet the chosen polynomial bound.

[Cycle.covered_secure and obstruction](GSWOneCircular.md#rank-witnesses-on-genuine-keys)
prove negligible genuine success on inputs with a polynomial-rank
witness under native binary LWE. Failure would require one efficient
candidate whose success matrix contains sampled identity submatrices
of every polynomial size with nonnegligible probability. Excluding
this behavior for unrestricted polynomial-size circuits remains open.

[Cycle.circular_iff_fixed and circular_iff_endpoint](GSWOneCircular.md#a-fixed-polynomial-horizon)
reduce circular security under native binary LWE to a comparison at a
uniformly sampled step among the first 18n⁶+1 hidden unit cycles.
At that fixed horizon projected SIS success and the average absolute
distinguishing gap are negligible under binary LWE. Both SIS trials
use the same matrix and candidate circuit. Bounding the average decrease
in success starting from the genuine key remains open.

[Cycle.circular_iff_unit](GSWOneCircular.md#one-hidden-unit-cycle)
reduces the remaining comparison under native binary LWE to one
hidden four-cycle through a fixed edge on the genuine key. The signs
alternate and the scalar is fixed to one. The shift preserves every
vertex sum, the total pair sum and the projected SIS matrix.
`Cycle.verified_secure` makes the remaining stability condition explicit
for each joint SIS verification test.

[Leakage.circular_iff_difference](GSWOneCircular.md#predicting-one-fixed-secret-bit)
equates the game unconditionally with negligible change in the prediction
probability of one fixed secret bit between the real and zero views.
Under native binary LWE, `Leakage.circular_iff` reduces the goal to
prediction advantage over a fair coin in the real view. `star_secure`
proves the bound with all products involving that bit retained and
the other off-diagonal products removed. Restoring them is open.

[BinaryPublic.secure and BinaryAdaptive.secure](GSWOneCircular.md#what-the-controls-must-contribute)
prove hardness under native binary LWE for the matrix alone and for
solvers whose answer prefix is determined on each input by the masks,
ordinary bodies and products incident to O(log k) secret indices.
The indices can depend on the input.

[Feedback.Residual.circular_iff](GSWOneCircular.md#iterating-mask-corrections)
also removes successes for which iterating the recovery circuit with
corrected masks reaches the secret from an inverse-polynomial fraction
of initial guesses in polynomial time. Both bounds hold on the original
fresh key. [Feedback.Nonlinear.circular_iff](GSWOneCircular.md#eliminating-affine-feedback)
additionally removes successes with an affine map from guesses to
outputs over the binary field, even if that map has many fixed points
or iteration rarely reaches the secret. [SamplerResidual.obstruction](GSWOneCircular.md#sampling-fixed-points)
shows that a circular failure under binary LWE requires both a solver
for structured binary kernel search with auxiliary controls and
a single recovery family with nonnegligible success remaining for
every polynomial-size sampler and polynomial threshold. [DegreeBound.circular_iff](GSWOneCircular.md#low-degree-certificates-for-control-replacements)
also removes successes whenever the successful affine replacements
contain the support of a nonzero Boolean function of logarithmic
binary degree.
[InterpolationBound.nonlinear_success](GSWOneCircular.md#interpolating-nonlinear-feedback)
also removes responses consisting of an arbitrary affine map plus
a nonlinear correction on logarithmically many input coordinates.
These coordinates may vary with the draw.
[ParityBound.secure](GSWOneCircular.md#hidden-parities-of-the-guess)
extends this to arbitrary nonlinear functions of logarithmically many
unknown parities of the guess, with an unrestricted affine part.
[OutputBound.secure](GSWOneCircular.md#low-degree-output-deviations)
also bounds genuine successes when the deviation from the affine
interpolant has constant binary degree and polynomial image size.
[SplitMenu.circular_iff](GSWOneCircular.md#combining-two-responses)
combines both bounds for a polynomial list of helper circuits. On each
draw the parity and output conditions may hold for different components
of the response, and the qualifying split may vary across draws.
[CappedResidual.circular_iff](GSWOneCircular.md#nonuniform-sampling-of-fixed-points)
allows arbitrary sampler output probabilities and bounds successes
where many guesses reach fixed points with attraction basins comparable
to the secret's. The residual security estimate remains open.

[Full.sis and Full.binary](GSWOneCircular.md#full-sis-reconstruction-after-pivot-replacement)
transfer a solver using the entire stored view to uniform SIS and
explicit binary LWE tests after randomizing the hidden pair pivots.
The projected matrix stays fixed. For the original candidate with
all pairs randomized, `Full.native_secure` proves negligible prefix
success from native binary LWE alone. `Full.circular_iff_helpers`
isolates genuine successes that rarely survive even with a polynomial
list of helper circuits. Bounding those successes remains open.

[Point.circular_iff](GSWOneCircular.md#verified-responses-on-ordinary-lwe)
equates the game under binary LWE with negligible advantage for an
existence test on verified responses. The test can quantify over all
binary guesses. `Point.queries` proves that polynomially many adaptive
evaluations on ordinary LWE give the same final bit as zero replies
except with negligible probability when the zero-path guesses have
polynomial circuits. An efficient reduction for the existence test
remains open.

Under the same LWE assumption, `Digits.Planted.circular_iff` equates
circular security with the hardness of
[recovering a hidden binary solution for one uniform row](GSWOneCircular.md#a-uniform-equation-with-a-hidden-binary-solution)
modulo 2ᵏ given all remaining public rows and GSW controls generated
under that solution. `Digits.Planted.oneWay_iff` proves the equivalence
to full-key recovery unconditionally. The uniform row and binary
relation connect the problem to SIS. Ordinary SIS allows any short
solution and supplies no same-key GSW auxiliary input.

`Digits.Independent.circular_iff` reduces the target in both
directions to [distinguishing a shared secret from independent secrets](GSWOneCircular.md#one-secret-or-two-independent-secrets)
for the quadratic and ordinary blocks. `Digits.Marginal.factor` separates
this open comparison from projected ordinary LWE for the stronger
real-versus-uniform game. `Digits.Marginal.of_lwe` proves the projected
LWE part. A reduction of the shared-secret comparison to ordinary
LWE or SIS remains open.

[Guessing the secret from a summary](GSWOneCircular.md#guessing-the-secret-from-a-summary-of-the-remaining-key)
gives a finite bound for the public-bit game. With a randomized summary
of the other rows, the squared reader advantage is at most 2ᵏ times
the optimal probability of guessing the secret from that summary.
`Digits.Cover.circular_iff` reduces the full game under binary LWE to
a one-sided bound on candidate verification. Constructing summaries
with small guessing probability and the required acceptance bounds
remains open.

[Conditional responses](GSWOneCircular.md#conditional-responses-and-the-diagonal)
give a partial result under native binary LWE. `Digits.Conditional.uniform`
bounds the mean square for every fixed quadratic block.
`Digits.Trace.low_average` proves public-bit security when the response
matrix has polynomial expected rank over fresh masks and errors.
`Digits.Trace.circular_iff` leaves the signed average diagonal outside
spaces of polynomial expected dimension open for general circuits.

Under the same assumption, [one public LWE body](GSWOneCircular.md#one-public-lwe-body-given-the-remaining-stored-key)
suffices for an equivalent decision game. `Digits.PublicLWE.circular_iff`
compares the genuine first public body with an independent uniform
residue. `Digits.PublicBit.circular_iff` compares it with a q/2 shift.
The common open problem is to handle the same-secret controls and
remaining public rows as auxiliary input.

[One high-digit increment](GSWOneCircular.md#one-high-digit-increment-on-one-native-control-body)
isolates an open comparison for the full key. `Digits.Step.circular_iff`
asks whether adding a fixed 2R · 2^j to one quadratic control body
can cause a nonnegligible drop in whole-secret recovery. R is the
fresh radius and 0 ≤ j < k. Recovery after independently randomizing
the top k digits of all quadratic control bodies is proved negligible.
Public rows are unchanged. The earlier [subset sum comparison](GSWOneCircular.md#one-subset-sum-with-the-triangular-table-retained)
is another open route.

[Full stored-key recovery with a shorter linear term](GSWOneCircular.md#compressing-the-linear-term-with-the-entire-stored-key-retained)
keeps every public and control body. `Lossy.Gates.circular_iff` proves
the circuit bounds for both derived tests and uses one binary LWE
assumption at dimension (k+1)³, with 2M samples and narrow noise.

[One hidden row](GSWOneCircular.md#adding-one-hidden-row-to-the-full-stored-key)
suffices to make recovery negligible in the compressed game under
that assumption. `Lossy.Single.circular_iff` leaves the drop in
recovery probability when the row is added. Bounding this drop for
every polynomial-size candidate remains open.

[Uniform SIS to binary LWE](GSWOneCircular.md#from-uniform-sis-to-binary-lwe-distinguishing)
bounds uniform solver success by twice the advantage of an explicit
binary LWE test. `Projection.Dual.lifted` composes it with the reconstruction
below. This requires negligible advantage at dimension (k+1)², distinct
from the GSW dimension, and leaves unrestricted body access open.

[Reconstruction from a uniform SIS matrix](GSWOneCircular.md#reconstructing-masks-from-a-uniform-sis-matrix)
covers all masks and (k+1)³ additional additive body observations.
`Projection.Lift.concrete_transfer` uses an explicit pivot algorithm
and assumes negligible success of the resulting matrix-only solver.
The full bodies, the reduction's circuit cost and the hardness of
these SIS parameters remain open.

[Random projection of the SIS matrix](GSWOneCircular.md#a-statistically-uniform-projected-sis-matrix)
preserves the normalized witness and makes the matrix marginal
statistically close to uniform. `Projection.uniform` and
`Projection.transfer` apply to matrix-only tests and solvers.
`Projection.circular_iff_joint` still gives the candidate the
correlated native stored key. Removing that input remains open.

[Ordinary public rows suffice for verification](GSWOneCircular.md#a-short-kernel-witness-on-ordinary-public-rows).
Under `Hard dimension`, `Rows.circular_iff_kernel` equates circular
security with hardness of a normalized short kernel witness on a
prefix of the public LWE batch. The candidate receives all same-key
controls. The planted matrix law and this auxiliary input still need
a reduction to standard hardness.

[Public consistency and uniqueness](GSWOneCircular.md#public-consistency-and-uniqueness-of-the-binary-witness)
give a publicly checkable recovery criterion for the original game.
Under `Hard dimension`, `Public.circular_iff_verified` leaves the
probability that a polynomial candidate passes all native checks.
`Public.approximate` separately extends the affine coverage limit to
the public marginal using an exhaustive existence test.

[Limit on independent affine coverage](GSWOneCircular.md#how-much-mass-can-an-independent-affine-law-cover)
shows unconditionally that any exact joint affine coupling shares at
most B·2^(-k) mass with B times an independent correction law for k ≥ 4.
Even allowing different native noise tapes, `Affine.Rigidity.loss`
leaves the original recovery probability within that amount of the
excess. The open computational step cannot be discharged by increasing
polynomial B alone.

[Adaptive affine corrections](GSWOneCircular.md#adaptive-affine-corrections-for-whole-key-recovery)
extend the whole-key bound to arbitrary selection from polynomial lists
of secret-affine shifts. For randomized choices reproducing the native
joint law, `Affine.circular_iff_excess` isolates successful recovery
weighted by the excess over a polynomial multiple of an independent
reference law. Its negligibility remains open.

[Recovery after translations](GSWOneCircular.md#recovery-after-translations-of-the-ordinary-batch)
is negligible under `Hard dimension` for every independently sampled
translation of the ordinary batch. `Correction.isolate` leaves only
successful native draws where the same circuit rarely recovers the
secret under an independent translation. Bounding this joint event
for some translation distribution per circuit family remains open.

[Native stored-key circuit equivalences](GSWOneCircular.md#circuit-equivalences-on-the-native-key)
relate the original game to deterministic whole-secret recovery from
one fresh key. `StoredParity.Circuit.circular_iff_oneWay` uses ordinary
binary LWE (`Hard dimension`) for the zero branch.
`pseudorandom_iff_oneWay` proves the real-versus-uniform equivalence
without a hardness assumption. Deriving one-wayness from ordinary LWE
remains open.

[Distinct unordered pairs](GSWOneCircular.md#counting-distinct-unordered-pairs-across-gadget-weights)
can replace individual columns in the growing cutoff. Under `Hard cubic`,
a single a(k) tending to infinity removes terms involving at most
a(k)(k+1)² distinct pairs, regardless of how many gadget columns
represent them. The weighted sum above this cutoff remains open.

[One growing cutoff](GSWOneCircular.md#a-growing-cutoff-common-to-all-polynomial-budgets)
works for every polynomial observer budget under `Hard cubic`. The
signed gap is approximated by terms above g(k)(k+1)², where g tends
to infinity with no prescribed rate. Individual terms missed with
probability at least 1/g(k) receive negligible weights. Bounding the
aggregate above the cutoff remains open.

[Repeated interpolation](GSWOneCircular.md#removing-any-fixed-multiple-of-the-quadratic-order)
removes all retained-column orders through a(k+1)² for any fixed
positive integer a under `Hard cubic`. The new weights lie between
zero and one. The polynomial loss for this fixed-parameter estimate depends on a.

[Aggregate removal of sparse column sets](GSWOneCircular.md#removing-sparse-column-sets-in-aggregate)
uses `Hard cubic` and a polynomial observer budget. A square grid of
independent block erasures removes all retained-column orders through
floor((k+1)² / max(12, 1 + floor(log₂(2(M+1))))) for M stored columns.
No signed-sum hypothesis is needed for this range. The weighted sum
above the cutoff remains open.

[Independent random blocks](GSWOneCircular.md#independent-random-blocks-and-retained-column-weights)
give an equivalent weighted sum under binary LWE. Under `Hard cubic`,
every set of at most (k+1)³ individual columns receives a negligible
multiplier. Removing their aggregate requires a signed-sum estimate
that remains open, as does control of the more frequently hit sets.

[Disjoint secret blocks](GSWOneCircular.md#distinct-retained-columns-in-disjoint-secret-blocks)
give a direct equivalence under `Hard cubic`. In the retained-column
expansion of the original gap, only terms meeting at least k+1 disjoint
blocks of quadratic columns remain in the weighted sum. Its negligibility
for general observers remains open.

[Simultaneous one-bit changes](GSWOneCircular.md#simultaneous-changes-at-every-remaining-bit)
give a sufficient condition under binary LWE. After resampling any
set of fewer than d signal bits, one small mixed difference or two
opposite signs among the remaining bits suffice. The
[high-order reduction](GSWOneCircular.md#removing-low-order-terms-from-the-mixed-changes)
discharges the lower orders under the same assumption, including
arbitrary fixed offsets inside the hidden block. The high-order
condition on the original observer is open.

[Exact Hamming distances](../FormalProof4FHE/LWE/GSWOneCircularSwitchSphereFamily.lean)
give a second formulation under `Hard cubic`. For k ≥ 1 the mean
absolute response on any sphere of radius between ⌈(k+1)³/2⌉ and
n − ⌈(k+1)³/2⌉ is negligible uniformly. Writing J = ⌈(k+1)³/2⌉,
[the near-central estimate](../FormalProof4FHE/LWE/GSWOneCircularSwitchSphereBand.lean)
extends the lower endpoint to J − ⌊√(J/2)⌋ under the same assumption.
The signed changes from distance zero up to that endpoint still need a bound.

[Hadamard interpolation](GSWOneCircular.md#interpolation-on-a-hadamard-code)
uses a single affine table for up to 2^floor(log₂ n) related secret
assignments. Its rounding error is negligible for the existing fresh
noise. The resulting Walsh sum keeps fewer than a 2/n fraction of
frequencies. Their joint contribution remains open.

[Combining the code and a parity layer](GSWOneCircular.md#combining-the-code-and-a-parity-layer)
uses one affine table for more than n/3 related secrets. The combined
multiplier has mean square below 3/n for k ≥ 1. The signed sum still
depends on how the observer's coefficients align with that multiplier.

[Squaring the signed average](GSWOneCircular.md#squaring-the-signed-average-and-removing-nearby-pairs)
proves negligible total squared mass for the filtered coefficients.
The new reduction excludes nearby and nearly complementary pairs
and discards groups with small signed partner sums. Bounding the
remaining contribution is open.

[Limits of face averages](GSWOneCircular.md#limits-of-face-averages-for-the-tagged-reduction)
proves that the analytic face bounds alone allow retained sums of at
least 1/8. The witness is an abstract function on offsets. Security
of the genuine fresh GSW distribution remains open.

[Reindexing at a fixed encryption secret](GSWOneCircular.md#reindexing-at-a-fixed-encryption-secret)
ties the filtered sums for different layouts to a common response of
the original observer on their unreserved coordinates. Its value at
zero gives the circular advantage in absolute value.

[Sampling principal submatrices](GSWOneCircular.md#sampling-principal-submatrices-of-the-genuine-response)
reduces the outstanding estimate to samples with superpolynomially
many surviving indices. Their response matrices remain invertible
under the stated row errors. The general bound remains open.

[Polynomial samples and absolute margins](GSWOneCircular.md#polynomial-samples-and-absolute-margins)
gives an alternative sufficient condition for the same game. At each
precision it tests one polynomial order, allows exceptional samples
and uses a polynomial number of shared mask draws. Bounding the
probability of the specified submatrices remains open.

[Independent block summaries](GSWOneCircular.md#independent-summaries-of-the-secret-blocks)
allow arbitrary labels of all but k bits of capacity per block. The
binary LWE comparison preserves every within-block product and leaves
the quadratic error between blocks to control.

[Adaptive selection inside blocks](GSWOneCircular.md#adaptive-selection-inside-secret-blocks)
confines that error to one slot per block. The original game has
negligible advantage under binary LWE for observers invariant under
the specified sparse offsets. General circuits need a bound on the
average change in acceptance when those offsets are restored.

[One changed bit per block](GSWOneCircular.md#one-changed-bit-per-block)
bounds weighted averages for arbitrary polynomial-size observers
under binary LWE. Secrets where an inverse polynomial fraction of
these changes retains an inverse polynomial fraction of the genuine
gap contribute negligible absolute mass. The remaining contribution
to the original game is open.

[Deterministic location choices](GSWOneCircular.md#deterministic-choices-of-the-changed-bits)
allow a single correction per secret whenever each changed block
has at least two possible original strings under its local rule.
This removes the cost of one exponentially rare choice. Proving
that a polynomial list of such rules preserves enough of the original
gap for general observers remains open.

[Overlapping sets of secrets](GSWOneCircular.md#choosing-policies-on-overlapping-sets-of-secrets)
allow any finite number of policies with polynomial total cost.
Each policy pays only on its assigned secrets, with a factor of two
per block having a unique original string. The new estimate leaves
open whether these policies recover enough of the genuine response.

[A common secret shift](GSWOneCircular.md#preserving-cancellation-with-a-common-secret-shift)
preserves the signed average across secrets. Under binary LWE,
security is equivalent to a probability of at least one half of
being close to singular at every inverse polynomial precision.
The general probability bound remains open.

[A signed cancellation across neighboring secrets](GSWOneCircular.md#cancelling-a-walsh-layer-by-averaging-neighboring-secrets)
removes a chosen Walsh layer together with balls around a bounded
number of secret-dependent frequencies. It uses an affine table
matching the genuine key at each secret and its single-bit neighbors.
The remaining signed sum still needs a bound.

[A common threshold for every affine replacement](GSWOneCircular.md#a-common-threshold-for-every-affine-replacement)
leaves only secrets where every affine replacement reaches a fixed
fraction of the original conditional gap on very few assignments.
One table matches the original at the secret and all its single-bit
neighbors in any chosen block. [Counting exits across the full secret](GSWOneCircular.md#counting-exits-across-the-full-secret)
shows that any nonempty set of secrets meeting the threshold under
at most 2ᵃ affine tables has more than 2(k+1)²(l − a) exiting bit
flips per member on average for cubic hidden dimension and a ≤ l.
Bounding the signed mean of the retained gaps remains open.

[Adaptive hidden blocks](GSWOneCircular.md#choosing-a-hidden-block-from-the-full-secret)
allow the proof to select a binary LWE layout using the full secret.
There is no extra loss when the exterior bits determine selection of
each chosen block. [Choosing the strongest replacement](GSWOneCircular.md#choosing-the-strongest-affine-replacement)
costs at most R(k)(k+1)ᶜ after excluding rare wins from the charge.
The remaining signed gap covers small replacement responses and
unstable choices. Its bound is open.

[A uniform bound over all body shifts](GSWOneCircular.md#a-uniform-bound-over-all-body-shifts)
raises the body interaction cutoff to asymptotically 2(k+1)⁴. Even
maximizing each low-order contribution separately over all phases
for each secret, the sum of their magnitudes averages at most 2⁻ᵏ.
Under binary LWE the remaining signed sum uses only larger interactions
on secrets that also pass the overlapping block tests. Its bound is open.

[Simultaneous cancellation on overlapping blocks](GSWOneCircular.md#simultaneous-cancellation-on-overlapping-blocks)
works directly on the original fresh game under binary LWE. It
removes the contribution of secrets where any chosen high-order
estimate differs from the true conditional gap by more than half
its magnitude. Bounding the remaining signed average is open.

[Choosing a list after sampling the exterior](GSWOneCircular.md#choosing-a-list-after-sampling-the-exterior)
reduces the remaining sum to choose(w,2) steps for w = r − ⌊log₂(k+1)⌋
at the same binary LWE dimension r. When w ≥ 5(r−w), the proof also
establishes the exact list size needed for this pointwise approximation.
The remaining signed sum still requires a computational bound.

[An inner LWE block](GSWOneCircular.md#an-inner-lwe-block) gives a
dimension tradeoff. Under binary LWE at dimension r ≤ (k+1)³, only
choose(r,2) signed steps remain in the comparison. The reduction
keeps the public rows and the full stored view. Using a smaller r
requires hardness at that dimension. The signed sum remains open.

[Restoring one table entry at a time](GSWOneCircular.md#restoring-one-table-entry-at-a-time)
proves the comparison for a mixed table. All pairs touching a chosen
logarithmic set of vertices have genuine weight. Other pairs use the
sharp affine bound below. The open term is the signed sum of changes
as the remaining pairs return to genuine weight.

[Sharp affine approximation](GSWOneCircular.md#sharp-affine-approximation)
raises the intermediate table weight covered by binary LWE to
2^(r²−3r−h+2). Lean proves that no fixed affine reference satisfies
the current pointwise error allowance at the genuine weight.
The full-weight proof needs a different argument.

[Joint mask and body interactions](GSWOneCircular.md#joint-mask-and-body-interactions)
gives a separate statistical bound for observers reading all bodies
and adaptively querying fewer than (r⁵−2r³)(r⁴+1) distinct mask entries,
where r = k+1. An efficient observer can exceed this limit.

[Quartic cutoff using the fresh error distribution](GSWOneCircular.md#quartic-cutoff-using-the-fresh-error-distribution)
removes all interactions involving at most (k+1)⁴ bodies for every
observer, with total absolute cost at most 2^(−k) eventually. It also
proves statistical security through that many adaptive coordinate
queries with all masks visible. The signed contribution from larger
interactions in the original key remains open.

[Sensitivity across different exterior bodies](GSWOneCircular.md#sensitivity-across-different-exterior-bodies)
has squared sum at most q/2 over binary secrets for each fixed
background. The fresh game reduces under binary LWE to signed changes
on rows where the actual background has unusually high sensitivity
relative to the row's squared sum. Their contribution is open.

[Using the fresh noise](GSWOneCircular.md#using-the-fresh-noise-in-the-sensitivity-bound)
improves the squared sum bound to 2ᵏ for k ≥ 1. At negligible cost
the proof keeps only rows with fewer than 2^(k+2 floor(√k)+2) R²
backgrounds reaching a 1/R fraction of the diagonal sensitivity.
Controlling the aggregate contribution of these rows remains open.

[Large submatrices of one-column responses](GSWOneCircular.md#large-submatrices-of-one-column-responses)
shows that every remaining change belongs to a large submatrix of
rank at least two thirds of its order. The signed sum remains open
for general polynomial-size observers.

[Selecting mask interactions by secret support](GSWOneCircular.md#selecting-mask-interactions-by-secret-support)
removes all contributions outside a central range of mask-row counts
at cost at most 2⁻ᵏ per column. Under binary LWE it proves security
for observers whose mask-row choices depend on all bodies and satisfy
the stated count bound. Bounding the remaining central interactions
for general polynomial-size observers is open.

[Interactive access to one mask column at a time](GSWOneCircular.md#interactive-access-to-one-mask-column-at-a-time)
proves full-weight security under binary LWE for a class of interactive
observers. For general polynomial-size circuits the remaining term is
a signed sum of diagonal entries after a separate projection for each
mask column and setting of the other masks.

[A variable flooding allowance at full weight](GSWOneCircular.md#a-variable-flooding-allowance-at-full-weight)
raises the proved quadratic weight to 2^(r²−3r−h) for r = k+1,
t = floor(log₂ r)+1 and h = t floor(log₂ t). It also proves stability
under perturbations of this size around the genuine table. The gap to
the required weight 2^(r²−2r) remains open.

[Subset sums with an approximately affine phase](GSWOneCircular.md#subset-sums-with-an-approximately-affine-phase)
proves the comparison under binary LWE for ordinary tables, bounded
affine phases and same-secret quadratic products at reduced weight.
The initial fixed allowance covers weights through 2^(r²−4r−1).

[One subset sum with the triangular table retained](GSWOneCircular.md#one-subset-sum-with-the-triangular-table-retained)
gives an equivalent remaining condition under binary-secret LWE for
the original fresh GSW key including its public rows. Lean proves the
signed average negligible for a uniform table. The bound for a table
containing products of the same secret bits at full weight remains open.

[An ordinary column beside a disjoint quadratic block](GSWOneCircular.md#an-ordinary-column-beside-a-disjoint-quadratic-block)
reduces the full stored-key game to resampling one ordinary LWE body in
a smaller batch with quadratic signals confined to other columns.
The fixed-offset comparison is proved for affine signals. The quadratic
auxiliary input still shares the challenge secret.

[Binary LWE for weighted corrections and the later steps](GSWOneCircular.md#binary-lwe-for-weighted-corrections-and-the-later-steps)
proves security of every sufficiently late stage for polynomial-size
observers. The comparison still needed for the genuine key averages
over only the first 3m((k+1)³+k) steps, with m = (k+1)⁵.

[Restoring four products with zero row and column sums](GSWOneCircular.md#restoring-four-products-with-zero-row-and-column-sums)
reduces the original advantage under binary-secret LWE to a random
step changing at most four unordered products across all gadget levels.
Each step preserves their row and column sums. The remaining comparison
must account for the other products under the same secret.

[Synchronized labels and partitions of the full secret](GSWOneCircular.md#synchronized-labels-and-partitions-of-the-full-secret)
allows a separate affine phase on each cell of a partition into copies,
complements and fixed bits. The binary LWE comparison has no loss for
the number of cells. Products within synchronized groups can remain
genuine. Bounding the change between groups is open.

[What the partial-cut estimates can prove](GSWOneCircular.md#what-the-partial-cut-estimates-can-prove)
shows that binary-secret LWE bounds even the best translated cut average
for every polynomial-size observer. Converting this bound to the genuine
key using only boundedness of an abstract response function incurs
exponential loss. The missing step must use additional structure.

[Separate summaries of individual mask columns](GSWOneCircular.md#separate-summaries-of-individual-mask-columns)
covers observers that can read every mask row. Under binary-secret LWE,
the proof requires one block where each internal off-diagonal column
affects the response through at most n−k bits computed from the masks.
Security for unrestricted polynomial-size observers remains open.

[Absorbing body changes into unread mask entries](GSWOneCircular.md#absorbing-body-changes-into-unread-mask-entries)
extends the randomized circuit theorem under binary-secret LWE to gate
budgets eventually below (k+1)⁷ (2(k+1)⁵ − k). The same proof applies
to larger deterministic circuits with a suitable block of unread rows.
Security for unrestricted polynomial-size circuits is open.

[Security below a gate budget](GSWOneCircular.md#security-below-a-gate-budget)
proves security of the original stored GSW key under nonuniform binary
LWE for randomized two-input circuits with fewer than (k+1)⁷ gates
eventually. The proof needs no spectral condition. The theorem for
all polynomial gate budgets remains open.

[Removing large coefficients relative to their cost](GSWOneCircular.md#removing-large-coefficients-relative-to-their-cost)
gives an automatic cutoff and relaxes the exact cover condition.
The new bound accounts for coefficient magnitudes and allows cancellation
inside groups. Proving it for general efficient observers remains open.

[Combining parity classes with matching and endpoint bounds](GSWOneCircular.md#combining-parity-classes-with-matching-and-endpoint-bounds)
gives one approximation valid at every reflection of the stored key.
`Band.prune` discards subsets of a chosen parity class with polynomially
bounded mean price. `Band.security_of_cover` proves security when those
subsets cover the surviving coefficients. Establishing security for
arbitrary polynomial-size observers remains open.

[Balancing parity classes with a binary linear code](GSWOneCircular.md#balancing-parity-classes-with-a-binary-linear-code)
relates the genuine advantage to one scaled parity class chosen after
the random pair choices. The weighted version allows exponentially many
classes under a polynomial bound on the Fourier coefficients of the
weights. The magnitude of the resulting signed sum remains open.

[Choosing endpoint labels separately for every pair](GSWOneCircular.md#choosing-endpoint-labels-separately-for-every-pair)
groups graph coefficients by vertex parities and proves a cutoff for
the original advantage under nonuniform binary LWE. The reduction
allows averaging over which pairs count both endpoints. The remaining
weighted sum of parity groups is open.

[Grouping coefficients on selected pairs](GSWOneCircular.md#grouping-coefficients-on-selected-pairs)
allows all completions outside a chosen block to be summed before applying
the weighted square bound. The resulting approximation applies to the
original fresh stored key under nonuniform binary LWE. Bounding the
remaining signed sum inside the block is open.

[Active secret coordinates](GSWOneCircular.md#active-secret-coordinates)
adds an upper cutoff on distinct first endpoints to the matching and
lower cutoff estimates. [Weighted squared coefficients](GSWOneCircular.md#weighted-squared-coefficients)
proves negligible total squared mass with a factor of two for each
required secret bit under nonuniform binary LWE. The full signed sum
can still have too many terms for this estimate to establish security.

[Counting distinct assigned endpoints](GSWOneCircular.md#counting-distinct-assigned-endpoints)
combines the matching requirement with a cutoff on the number of
distinct endpoints assigned to differing edges. For r = k+1, taking
both reference graphs empty leaves only graphs with a matching of
size 2r and more than r ⌊log₂ r⌋ assigned endpoints. The weighted
sum over those graphs remains open.

[Averaging partitions around a reference graph](GSWOneCircular.md#averaging-partitions-around-a-reference-graph)
removes every term within c(k+1) edge changes of any chosen graph from
a weighted approximation to the original stored-key advantage, for each
fixed natural c. This holds for every polynomial-size observer under
nonuniform binary LWE. The weighted sum farther away remains open.

[Averaging subsets of parity checks](GSWOneCircular.md#averaging-subsets-of-parity-checks)
extends the stored-key estimate to polynomially many blocks with a
weighted remainder. [Matchings in the stored-key Walsh expansion](GSWOneCircular.md#matchings-in-the-stored-key-walsh-expansion)
shows that only graphs with at least 2(k+1) vertex-disjoint edges can
contribute to this remainder. The error is negligible under nonuniform
binary LWE. Bounding the remaining signed sum is open.

[Selecting the crossing pairs](GSWOneCircular.md#selecting-the-crossing-pairs)
allows arbitrary initial reflections and a separate choice for each
crossing pair. [Walsh coefficients indexed by graphs](GSWOneCircular.md#walsh-coefficients-indexed-by-graphs)
uses this to remove prescribed degree parities on logarithmically many
possibly overlapping blocks under nonuniform binary LWE. The original
advantage is approximated by the absolute signed sum of the surviving
coefficients. Bounding this sum for all efficient observers remains open.

[Simultaneous cutoffs and even weights](GSWOneCircular.md#simultaneous-cutoffs-and-even-weights)
extends the cutoff to any fixed number of centers. Under nonuniform
binary LWE, `Ball.Many.even_approximation` reduces the genuine stored-key
advantage to a weighted sum over even frequencies away from both ends
of the Hamming weight range. Negligibility of this sum remains open.

[A Walsh cutoff around any center](GSWOneCircular.md#a-walsh-cutoff-around-any-center)
applies to every polynomial-size stored-key observer under nonuniform
binary LWE. `Slice.Ball.approximation` approximates the original advantage
by the absolute value of a weighted sum outside a chosen Hamming ball.
Proving this remaining signed sum negligible is open.

[A uniform public matrix target](GSWOneCircular.md#a-uniform-public-matrix-target)
gives a simulation route for the full interval game. `Target.transfer`
converts approximate solutions for an independent uniform matrix target
to nonzero relations with the same success lower bound and n additional
units of budget. `Target.circular` requires a successful solver and the
binary LWE bounds for the induced tests. Efficient construction and
test complexity remain open.

[Sampling targets with a hidden binary solution](GSWOneCircular.md#sampling-targets-with-a-hidden-binary-solution)
gives short solutions for all targets except on a fraction at most 2⁻ᵏ
of first masks. `Planted.circular` permits testing the solver on targets
generated from hidden binary witnesses. The statistical cost is at most
2⁻ᵏ. Efficient search and the induced binary LWE test bounds remain open.

[Circuit cost of the real branch](GSWOneCircular.md#circuit-cost-of-the-real-branch)
accounts for the compiler interface, noise and secret randomization.
`IntervalCover.Circuit.Gates.circular` uses one binary LWE hardness
hypothesis at a polynomial sample count. The decoder result below
supplies its validator circuit bound.

[Checking every stored column and counting votes](GSWOneCircular.md#checking-every-stored-column-and-counting-votes)
derives the complete validator bound from a joint candidate decoder
bound. Lean checks the polynomial cost of the vote calculation.

[Joint distribution of the randomized decoder](GSWOneCircular.md#joint-distribution-of-the-randomized-decoder)
proves the decoder and validator bounds for every polynomial-size
stored-key observer. `Gates.Decode.circular` leaves two obligations
under binary LWE. The planted solver must succeed with inverse
polynomial probability, and its entire helper plan must have
polynomial circuit cost.

[From a single trial to the complete helper plan](GSWOneCircular.md#from-a-single-trial-to-the-complete-helper-plan)
proves the cost of trial selection, pair permutations, gadget
amplification and all output columns. `Gates.Plan.circular` reduces the
helper cost obligation to the acceptance and correction circuits for
one certificate trial.

[Computing high-digit corrections with modular circuits](GSWOneCircular.md#computing-high-digit-corrections-with-modular-circuits)
derives the correction bound from circuits for the high digits modulo q.
Lean verifies the exact integer acceptance inequality and the circuit
for each modular discrepancy entry.

[Acceptance from modular coefficients alone](GSWOneCircular.md#acceptance-from-modular-coefficients-alone)
proves the full acceptance and correction circuit bounds for centered
helper certificates. Every originally passing trial still passes.
`Gates.Accept.circular` requires planted solver success and polynomial
circuits for generating the modular coefficients. These requirements
jointly contradict the binary LWE assumption by
[`Barrier.exclude`](GSWOneCircular.md#why-the-public-coefficient-route-fails-under-binary-lwe).

[Circuit cost of row elimination and coefficient assembly](GSWOneCircular.md#circuit-cost-of-row-elimination-and-coefficient-assembly)
proves polynomial cost for choosing pivots, computing odd inverses,
forming the starting tensor and combining it with the matrix and
rounded coordinates. `Gates.Elimination.circular` requires planted
solver success and circuit bounds for the relation matrix and the
integer quotients reduced modulo q.

[Matching grouped rectangle sums](GSWOneCircular.md#matching-grouped-rectangle-sums)
gives a sufficient search problem on independent bits with ordinary
integer totals. Lean proves that a collision exists on every input for
k positive. `Rectangle.circular_of_counts` reduces the full interval
game to finding any bounded table matching supplied totals on a random
instance and to the induced binary LWE bounds. Efficient construction
and the complexity of those tests remain open.

[Approximate relations at a polynomial helper modulus](GSWOneCircular.md#approximate-relations-at-a-polynomial-helper-modulus)
allow a bounded residual and reduce the public search modulus to a
polynomial while keeping the original fresh GSW modulus. For the square
case `Divisor.every` proves that solutions exist for all inputs at an
explicit polynomial budget. Efficient construction and complexity bounds
for the induced binary LWE tests remain open.

[One relation on independent uniform masks](GSWOneCircular.md#one-relation-on-independent-uniform-masks)
now suffices for the full fresh stored-key reduction at the reusable
interval parameters. `Tensor.Frame.Uniform.circular` includes the transfer
to remixed masks, assembly with polynomial-size nonuniform advice and the
error budget. An efficient single-relation algorithm and efficiency of
the induced binary LWE tests remain open.

[Computing the starting tensor](GSWOneCircular.md#computing-the-starting-tensor)
reduces the public search to a matrix of short relations. The starting
coefficients are computed by modular elimination with at most 2⁻ᵏ loss.
[Lifting individual relations](GSWOneCircular.md#lifting-individual-relations)
shows how one successful relation search on remixed masks can produce a
relation outside a prescribed hyperplane with at most eightfold probability
loss under the stated coverage and sampling conditions.

[Rounding relations between mask products](GSWOneCircular.md#rounding-relations-between-mask-products)
gives a direct simulator for the fresh sampler with reusable interval
parameters, conditional on finding short public relations. Lean proves
that a single full-rank matrix of such relations exists for every target
on the same masks except with probability at most 2⁻ᵏ eventually.
Efficient construction and the induced binary LWE bounds remain open.

[Full-key cuts with partially random labels](GSWOneCircular.md#full-key-cuts-with-partially-random-labels)
allow any fixed labels outside the hidden block, including changes to
products crossing its boundary. Under nonuniform binary LWE,
`Slice.secure_of_projection` proves security when the Walsh spectrum of
the averaged cut response has polynomially many restrictions on one
block. Bounding the remaining signed sum for general circuits is open.

[Public reflections across a cut](GSWOneCircular.md#public-reflections-across-a-cut)
reduce the original advantage to an acceptance change on the genuine
stored key. The transformation uses public gadget entries and independent
random bits. Under nonuniform binary LWE, `Switch.secure_of_cover` proves
security when only polynomially many distinct observer functions arise
from the cuts. The unrestricted case remains open.

[One direction of a random cut](GSWOneCircular.md#one-direction-of-a-random-cut)
preserves all but at most d²/8 unordered hidden pairs on each draw.
Under nonuniform binary LWE, `Directed.approximation` reduces the full
advantage to the signed average change when restoring these pairs.
Bounding that change for unrestricted circuits remains open.

[Randomizing selected pairs](GSWOneCircular.md#randomizing-selected-pairs)
gives an exact affine simulation for an intermediate game. Under
nonuniform binary LWE, `PairSplit.adaptive` reduces the original game
to restoring the products selected by a rule from a polynomial list.
One rule affects only pairs with unequal hidden bits. Proving that
restoration has negligible effect for general circuits remains open.

[Local mask translation](GSWOneCircular.md#local-mask-translation)
combines the rounding argument with nonuniform binary LWE. For every
polynomial-size observer, only the change from a list of candidate shifts
to the true shift on high internal columns remains. The list may be
polynomial in size and its index may depend on the secret. Bounding this
change for general circuits remains open.

[Common mask translation](GSWOneCircular.md#common-mask-translation)
reduces the full game to a signed change on a homogeneous LWE batch.
Lean proves statistical security when the observer sees all bodies, all
public masks, all mask-row differences and the low bits of every mask.
For unrestricted circuits the translation depends on the hidden secret.
Bounding its effect from binary-secret LWE remains open.

[Alternating large totals](GSWOneCircular.md#alternating-large-totals-across-block-sizes)
sharpen the necessary condition for a non-negligible advantage. Under
nonuniform binary LWE, `Circuit.large_alternations` requires more than
(k+1)/24 distinct interaction orders with alternating signs and signed
magnitudes above 2ʲ at order j, for every replacement string infinitely
often. Ruling this out for general polynomial-size circuits remains open.

[Averaging blocks and cancelling exceptional orders](GSWOneCircular.md#averaging-blocks-and-cancelling-exceptional-orders)
allows a logarithmic number of arbitrarily large signed order totals.
Under nonuniform binary LWE, `Circuit.necessary_orders` proves that
non-negligible advantage would force many large totals simultaneously
for every replacement string infinitely often. Excluding this case
for general polynomial-size observers remains open.

[Chebyshev extrapolation](GSWOneCircular.md#chebyshev-cutoff-inside-any-chosen-block)
raises the full message cutoff to (k+1) floor(log₂(k+1)) under
nonuniform binary LWE. `Circuit.window_iff` gives a second choice
of studying interactions entirely within a smaller block while keeping
all exterior controls genuine. The retained signed sum remains open.

[Interactions between control messages](GSWOneCircular.md#explicit-cutoff-for-interactions-between-control-messages)
are reduced to orders above k by `Circuit.conditional_tail` under
nonuniform binary LWE. `Circuit.tail_iff` connects their signed average
to the original game. `secure_of_approximation` supplies a sufficient
condition whose proof for general polynomial-size circuits remains open.

[Fixed translations](GSWOneCircular.md#fixed-translations-under-a-shared-hidden-secret)
are covered by `Circuit.uniform_square` under nonuniform binary LWE.
The mean squared change in acceptance is negligible for each fixed shift.
[Secret-selected affine phases](GSWOneCircular.md#secret-selected-affine-phases-and-the-genuine-key)
extend this to a polynomial list. `Circuit.incident_secure` covers all
internal products touching a selected set of ℓ bits when 2^ℓ is polynomial.
`Circuit.uniform_remainder` relates the genuine key advantage to the
effect of restoring the remaining quadratic products. Bounding that
effect remains open.

[The Boolean circuit reduction](GSWOneCircular.md#boolean-circuit-reduction-for-the-existing-stored-key)
proves the gate bound for the fixed-advice block test, including storage
and both observer calls. Under polynomial-size nonuniform binary LWE
hardness, `Circuit.secure_iff` leaves the average residual diagonal for
deterministic polynomial-size observers open. The original uniform
sampler's running time is a separate question.

[Fixed advice for the narrow binary LWE test](GSWOneCircular.md#fixed-advice-for-the-narrow-binary-lwe-test)
reduces the randomized block test to two fixed translations and at most
two observer calls. Lean proves the coordinate wiring, polynomial advice
length and advantage comparison. This alternative uses a nonuniform LWE
hypothesis. The residual diagonal remains open.

[Local message restrictions](GSWOneCircular.md#cancelling-all-local-message-restrictions-together)
can be removed simultaneously up to a growing cutoff under the block
LWE test hypothesis. The remaining rows cancel exactly against adaptive
message queries up to this cutoff. Their average diagonal for unrestricted
observers remains open.

[Projecting the conditional acceptance matrix](GSWOneCircular.md#projecting-the-conditional-acceptance-matrix)
bounds the contribution of any subspaces of polynomial average dimension
under the existing binary LWE test hypothesis. The remaining diagonal
is open. [The density bound](GSWOneCircular.md#cost-of-preserving-every-hidden-bit)
has exponential second-moment cost when the shuffle must preserve every bit.

[Conditioning the block shuffle](GSWOneCircular.md#preserving-a-finite-summary-of-the-secret)
preserves any secret summary with polynomially many possible values,
including a logarithmic number of selected message bits. The same
binary LWE test controls the difference from zero. Bounding the
difference from the original order remains open.

[Reordering intact controls](GSWOneCircular.md#reordering-intact-controls)
reduces the shuffled-key comparison with zero to a binary LWE test.
The [block reduction](GSWOneCircular.md#shuffling-only-a-hidden-block)
keeps all but (k+1)³ of the 2(k+1)⁵ controls in their original places.
The [pair comparison](GSWOneCircular.md#holding-a-pair-in-place-while-shuffling-its-surroundings)
bounds the absolute swap effect with the surrounding block shuffled.
Equal bits cancel exactly. The remaining dependence on the surrounding
order remains open. The fresh GSW generator and correctness parameters
are unchanged.

[Rescaling alternative weights](GSWOneCircular.md#rescaling-alternative-weights)
adds a polynomial scalar search and compares two full proposals.
Lean verifies that the original threshold is preserved and gives a
sufficient score bound for other weights. The required hit probability
on uniform masks and the test efficiency proof remain open.

[Signed witnesses](GSWOneCircular.md#signed-witnesses-for-every-first-column)
exist simultaneously for every shared first mask and target pair
except on at most 2⁻ᵏ of uniform tails of length n log₂ q + 2k.
Lean connects approximation against signed single-row matrices to
the fresh-key game. Finding a competitive proposal efficiently and
justifying the running time of the LWE tests remain open.

[Fixed-pair shared-factor search](GSWOneCircular.md#fixed-pair-search-on-uniform-masks-with-a-shared-factor)
uses independent retries with a common first mask. Lean verifies an
exact columnwise optimizer for the linear charge given the effective
matrix. The open estimate is inverse-polynomial success for a fixed
pair conditional on all but 1/(2n²) of the first masks. Efficient
selection of effective matrices and product digits is unresolved.

[Shared-scalar simulation](GSWOneCircular.md#one-shared-scalar-across-the-entire-correction-table)
allows all linear correction matrices to contain a term a dᵀ with
one unrestricted a shared across the key. One polynomial grid of
guesses suffices. A finite example separates the certificate checks.
Efficient construction with inverse-polynomial joint success remains open.

[Two split-count cutoffs](GSWOneCircular.md#linear-cutoffs-at-both-ends-of-the-split-counts)
use a single binary LWE test at dimension m³ for m = k+1. Under
the test hypothesis, the fresh GSW game reduces to a weighted sum
over split counts from m to m⁵−floor(sqrt(m²/2)). Its negligibility
for efficient observers and the test's efficiency remain open.

[Exact split sets](GSWOneCircular.md#squared-sums-for-exact-split-sets)
can be grouped before applying Walsh Parseval. A doubled binary LWE
test at dimension (k+1)⁵ bounds the resulting second moment and
removes a growing range of nearly full split sets. Together with the
paired test, this leaves the signed sum over the middle split counts.
That sum remains open for general efficient observers.

[Paired disagreement](GSWOneCircular.md#shared-guesses-and-paired-disagreement)
adds a linear cutoff to both ends of the disagreement range. At
m = k+1 the paired reduction uses a single m³-dimensional binary LWE
test. A uniform negligible estimate on at most (m+1)²(m⁵+1) signed
class totals would suffice. That estimate is open.

[A growing cutoff on both guesses](GSWOneCircular.md#a-growing-cutoff-on-both-guesses)
uses one binary LWE test at dimension 2(k+1)³ and the original column
count. Only the weighted sum touching at least floor(sqrt(k+1)) row
groups on one guess and as many column groups on the other remains.
The estimate for unrestricted efficient observers is open.

[Two independent guesses](GSWOneCircular.md#two-independent-guesses-on-the-complete-stored-key)
give the exact GSW signal whenever either guess is correct. Under the
concrete doubled binary LWE test bound, `Rectangle.circular_iff` leaves
only the signed Walsh sum omitted on both sides. The remaining estimate
for general efficient observers is open.

[Random reversible plans](GSWOneCircular.md#random-plans-and-response-frequency)
reduce the fresh stored-key game to one doubled binary LWE test and
the squared GSW response on cases where too few seeds yield a comparable
absolute response. The efficiency and response frequency of a suitable
plan family remain open.

[A shared Hamming-weight guess](GSWOneCircular.md#a-shared-weight-guess-and-independent-fixed-pair-trials)
permits arbitrary row offsets in the mixed residual and cancels every
pair involving one pivot. `WeightTicket.circular_of_choice` needs an
efficient public search passing for one fixed pair with inverse-polynomial
probability at the reusable interval parameters, plus its binary LWE
tests. A finite example separates the check from `Mixed.Valid`.

[Public subset sums](GSWOneCircular.md#subset-sums-of-the-stored-public-rows)
give a degree-two update with bounded noise at the native parameters.
Even with every secret coordinate hidden, `Mix.unavailable_le` bounds
the probability of no passing subset collection by n M 2⁻ᵏ.
`Mix.circular` still needs efficient selection with negligible failure
on feasible tables and hardness for its induced binary LWE test.

[Automatic affine fitting](GSWOneCircular.md#fitting-all-layers-from-one-weight-two-table)
constructs the corrections for every Hamming weight from a single
public-row update. `Layer.Fit.circular_of_inner` leaves the weight-two
comparison for hidden pairs, the update noise bound and the doubled
binary LWE test. No efficient update satisfying all three is known here.

[Hamming-layer checks](GSWOneCircular.md#local-checks-on-a-hamming-layer)
reduce uniform control of a quadratic phase error on one layer to at
most (d²+1)² probes. `Layer.circular` gives a full-game bound under
the doubled LWE test and negligible average check failure. Constructing
efficient updates that pass on typical masks remains open.

[Post-update flooding](GSWOneCircular.md#flooding-after-a-reversible-update)
removes correlated narrow errors at negligible cost for simultaneous
body copies, including repeated use of one source. `Copies.circular_iff`
reduces the remaining comparison to fresh independent noise under a
concrete doubled binary LWE test. Matching the fixed gadget coefficients
with efficient simulations remains open.

[Reversible simulations](GSWOneCircular.md#reversible-simulations-with-fixed-complementary-masks)
can mix LWE masks and bodies. `Transport.Update.transform` preserves
the uniform mask law conditional on the secret and errors. The original
game still needs an efficient collection satisfying the acceptance
comparison in `Transport.of_bracket`.

[Exact affine simulation has a sharp agreement bound](GSWOneCircular.md#sharp-limits-of-exact-affine-simulation).
For each complementary assignment at most d+1 hidden strings match the
full phase. Tangent guesses attain this bound. The energy decomposition
also identifies the limitation of the single-bit argument. These are
limits on proof techniques. Security of the original game remains open.

[Two-bit corrections](GSWOneCircular.md#the-correction-for-two-incorrect-bits)
make the second reweighting exact before truncation. Under the same LWE
test, `Spectrum.circular_iff_two` leaves the signed difference between
the surviving Walsh sum and the explicit two-bit correction open.

[Single-bit cancellation](GSWOneCircular.md#cancellation-from-a-single-incorrect-bit)
gives one exact identity per hidden coordinate and secret. Under the
same narrow LWE test, `Spectrum.circular_iff_degree` removes one chosen
positive degree by reweighting the remaining terms. Their signed sum
is open for unrestricted efficient observers.

[A growing Walsh degree cutoff](GSWOneCircular.md#removing-a-growing-range-of-walsh-degrees)
removes every fixed degree eventually under one doubled narrow LWE test.
`Mask.Menu.Guess.Spectrum.cutoff` leaves the signed sum of intermediate
magnitudes above the degree cutoff open for general efficient observers.

[Uniform guesses conditioned on mismatch sets](GSWOneCircular.md#conditioning-uniform-guesses-on-mismatch-sets)
use one doubled narrow LWE batch. `Mask.Menu.Guess.circular_iff_middle`
isolates the signed change caused by perturbing products inside a
uniform set of half the hidden coordinates. This change is still open.

[Secret-dependent simulation choices](GSWOneCircular.md#choosing-a-simulation-separately-for-each-secret)
are covered by one narrow binary LWE test with twice the column count.
`Mask.Menu.of_bracket` leaves two one-sided inequalities for the real
acceptance probability. Establishing them in general remains open.

[Exact cancellation on translated bodies](GSWOneCircular.md#exact-cancellation-on-translated-bodies)
characterizes the kernel of the block differences. `Pool.of_approximation`
permits a separate approximation for each mask and secret without a rank
bound. The unrestricted efficient-observer case remains open.

[Product-specific block choices](GSWOneCircular.md#choosing-a-different-block-for-each-product)
are valid for a single pooled test by `Mask.Block.Pool.of_selected`.
The scaled statistical loss per pair cannot increase. Negligibility
for arbitrary efficient observers is still open.

[Pooling overlapping block simulations](GSWOneCircular.md#pooling-overlapping-block-simulations)
gives one narrow binary LWE test with polynomial loss for logarithmically
many blocks. `Mask.Block.Pool.circular_iff` leaves the mixed residual
open for general efficient observers. `Pool.of_pairs` applies the pair
bounds to the observer after all block differences.

`Mask.Block.PairRank.bound` controls the block residual by
[separate rank and mean-square estimates for individual products](GSWOneCircular.md#a-separate-rank-and-mean-square-for-each-product).
`PairRank.of_each` uses the same single narrow binary LWE test. The
local estimate for arbitrary efficient observers is still open.

`Mask.Block.finite` restricts the [rank calculation to the omitted products inside a block](GSWOneCircular.md#restricting-the-change-rank-to-one-block).
The binary LWE challenge has dimension d while the statistical bound
retains the full 2^n denominator. The weighted rank condition in
`Mask.Block.of_weight` is open for unrestricted efficient observers.

`Mask.Shear.weighted_bound` weights the change rank by the
[mean square of the quadratic changes](GSWOneCircular.md#weighting-changes-by-their-mean-square).
`Mask.Shear.circular_iff_middle` removes [both extreme ranges of directional power](GSWOneCircular.md#removing-both-extreme-ranges-of-directional-power)
without any rank hypothesis. The signed sum in the intermediate range
remains open under the single narrow binary LWE test bound.

`Mask.Shear.of_change_rank` combines [one narrow binary LWE test with the rank of quadratic changes](GSWOneCircular.md#combining-mask-translation-with-the-rank-of-quadratic-changes).
Components invariant under the quadratic shifts may have arbitrary
rank. The signed response to those shifts remains open for general
efficient observers.

`Mask.subspace_iff` removes [any fixed body subspace](GSWOneCircular.md#projection-onto-a-body-subspace)
of dimension r with r · 2^k ≤ 2^n eventually. `Mask.of_interactive`
proves statistical security for [interactive queries](GSWOneCircular.md#interactive-queries-to-masks-and-bodies)
satisfying the same bound on leaf count. The unrestricted orthogonal
component remains open.

`Mask.remove` proves [statistical cancellation over the actual masks](GSWOneCircular.md#orthogonality-over-the-actual-mask-matrix)
for any L-valued mask summary and all ciphertext bodies, with error
sqrt(L / 2^n). `Mask.of_compressed` proves security when the observer
factors through such a summary with L · 2^k ≤ 2^n eventually. The
unrestricted residual in `Mask.circular_iff` remains open.

`Tangent.Path.Block.Curve.finite` proves [polynomial cancellation on adaptive scalar paths](GSWOneCircular.md#adaptive-cancellation-on-the-scalar-path)
with the same projected binary LWE test. `Curve.mean_bound` allows
approximation after averaging. Bounding the remaining high-order
difference for general efficient observers is open.

`Tangent.Path.Block.Pooled.finite` gives a [finite stored-key bound](GSWOneCircular.md#a-finite-stored-key-bound-from-one-projected-test)
using one binary LWE test, a negligible statistical term and the adaptive
suffix residual. The test can project away logarithmically many more
coordinates at polynomial cost. The residual and uniform running time
remain open.

`Tangent.Path.Block.circular_iff` permits [adaptive stage selection](GSWOneCircular.md#sharing-a-sampled-prefix-across-both-trials)
through stage n−h with a linear loss on the squared gap under a
dimension-h binary LWE bound. The comparison for the hidden suffix
remains open.

`Tangent.Formula.realization` verifies a [polynomial-size modular arithmetic network](GSWOneCircular.md#arithmetic-cost-of-triangular-preprocessing)
for the triangular branch of the combined fair-bit test. This covers
the sampled offset's application, recycling, gadget corrections and
noise addition. Uniform bit complexity and the scalar gap remain open.

`Tangent.Fair.circular_iff_remaining` gives a [combined fair-bit test](GSWOneCircular.md#combined-fair-bit-test-for-the-logarithmic-prefix)
for the logarithmic prefix using at most two observer calls and
2M + 2N binary LWE samples at the original dimension. Its random-bit
overhead is polynomial. The remaining scalar comparison and deterministic
running time are open.

`Tangent.Fair.circular_iff` verifies [polynomial fair-bit budgets](GSWOneCircular.md#fair-bit-preprocessing-at-the-original-dimension)
for the two full-dimensional LWE tests in the shared-vector reduction.
The tests preserve the original advantages exactly. Deterministic
running time and the scale comparison remain open.

`Tangent.Calls.challenge_bound` verifies [at most four stored-key observer calls](GSWOneCircular.md#calls-to-the-stored-key-observer)
for the logarithmic-prefix test. Each remaining comparison branch uses
at most one. Local computation time remains unverified.

`Tangent.Path.Initial.circular_iff` removes [a logarithmic prefix of the scalar path](GSWOneCircular.md#a-logarithmic-prefix-at-the-original-dimension)
using a single full-dimensional binary LWE bound. The proof controls
squared gaps before averaging over the secret and shift. The remaining
averaged scalar comparison is open.

`Tangent.Path.circular_iff` uses [one comparison per shared scalar](GSWOneCircular.md#removing-one-scalar-at-a-time)
and one binary LWE test in dimension h, including the choice h = n.
The h−1 comparisons have a common averaged gap. Bounding that gap
with the correlated background intact remains open.

`Tangent.Digit.Suffix.circular_iff` [removes the first n−h comparisons](GSWOneCircular.md#simulating-the-first-digit-comparisons)
at scale zero under an additional binary LWE test in dimension h.
The final h comparisons there and all later scales remain open.

`Tangent.Digit.circular_iff` reduces the averaged scale gap to
[one binary digit of a shared random vector](GSWOneCircular.md#one-binary-digit-of-the-shared-vector).
Only product rows touching the chosen coordinate change. Bounding this
advantage in the presence of the correlated background remains open.

`Tangent.Joint.circular_iff` [combines both LWE tests](GSWOneCircular.md#one-binary-lwe-challenge-for-both-branches)
for the full stored key into one binary LWE challenge at the original
dimension. The joint advantage is exactly one quarter of the sum of
the squared advantages. The averaged consecutive-scale gap remains open.

`GridRecursion.recursion` and `Lines.suppressed` prove [exponential suppression of line weights](GSWOneCircular.md#positive-recursion-and-exponential-suppression).
`Lines.circular_iff_dense` isolates interactions above p²/(13t) lines
for t = (floor(log₂(k+1))+1)², conditional on the two LWE bounds
and a cumulative signed sum estimate. This estimate and the dense
contribution remain open.

`Lines.circular_iff_many_pairs` uses [finite-field lines](GSWOneCircular.md#blocks-from-lines-over-a-prime-field)
to eliminate every triangular interaction with fewer than p distinct
pairs, where p exceeds floor(sqrt((k+1)⁵)). The higher signed sum
remains open. With the same blocks, `Lines.circular_of_paths` proves
security for adaptive paths using at most (k+1)⁵ distinct pairs under
the indicated binary LWE bounds.

`BodyGrid.Cover.proper_mass` proves [simultaneous control over all proper block supports](GSWOneCircular.md#simultaneous-bounds-for-logarithmically-many-blocks)
when 2^N is polynomially bounded, under two narrow binary LWE bounds.
This discharges the lower-coverage estimate in that range. The remaining
signed contribution touches every candidate block.

`BodyGrid.Power.circular_of_coverage` proves a [repeated erasure reduction](GSWOneCircular.md#repeated-erasures-and-the-fraction-of-blocks-touched)
on the original stored key. For any fixed coverage threshold below one
it suffices to bound cumulative signed sums polynomially below the
threshold and negligibly above it, under the indicated binary LWE tests.
For general polynomial block counts both estimates remain open.

`BodyGrid.circular_iff_remainder` combines [block erasure and statistical truncation](GSWOneCircular.md#block-erasure-on-the-original-stored-bodies)
for the original fresh key. Under two narrow binary LWE bounds only
the signed sum involving more than (k+1)³ bodies and at least r touched
blocks remains open.

`Internal.Shuffle.circular_of_levels` proves a [signed threshold criterion](GSWOneCircular.md#cancellation-in-the-shuffle-weights)
for the full fresh GSW key. Every normalized shuffle weight is bounded
by the matching probability bound. The two remaining signed estimates
for efficient observers are open.

`Pair.Refresh.Block.Quartic.native_bound` and `relative_bound` reduce
the full stored-key game to [a fixed pair in dimension 2(k+1)⁴](GSWOneCircular.md#fixed-pair-approximation-on-a-smaller-secret-block).
The main LWE bound uses that smaller dimension. The fixed-pair solver
meeting the new error threshold remains open.

`Pair.Refresh.logarithmic` proves a [logarithmically relaxed fixed-pair threshold](GSWOneCircular.md#independent-trials-for-unobservable-pair-errors)
using disjoint helper blocks and public bit flips under one secret. The
solver meeting this threshold remains to be constructed.

`Corner.interval_bound` gives a [full fresh-key bound using two blocks](GSWOneCircular.md#counting-all-independent-mismatch-sets)
with the statistical noise loss outside the counting multiplier. The
squared-advantage term retains a factor 4 · 2^d / (d+1).

`Corner.vertex_cost` reduces the loss to 2^v for [a vertex cover of size v](GSWOneCircular.md#sharing-secret-coordinates-across-restored-pairs).
One coordinate can restore all its incident pairs with loss two.
Taking every pair still costs 2^(d−1) in this reduction.

`Corner.exact_cost` and `Corner.necessary` establish the sharp factor
2^m for [restoring m prescribed pivots](GSWOneCircular.md#restoring-a-prescribed-list-of-pivots)
by exact signed combinations of independent table laws at even modulus.
The full list incurs exponential loss.

`Corner.circular_iff_quarter` reduces the fresh stored-key game to
[an independent signed shift on each pivot with probability 1/4](GSWOneCircular.md#independent-signed-shifts-on-the-pivots)
under two explicit binary LWE bounds. The joint effect on an arbitrary
efficient observer remains open.

`Orbit.circular_iff_pivots` isolates the [remaining joint distribution claim](GSWOneCircular.md#separating-the-quadratic-terms) for the original fresh key under two explicit binary LWE bounds. Proving the pivot replacement from binary LWE remains open.

`Avoid.circular_of_sparse` reduces [adaptive runs with an untouched block](GSWOneCircular.md#adaptive-runs-with-an-untouched-block)
to explicit binary LWE tests. The observer can read all public rows and
can leave different blocks untouched on different paths. The gap on runs
touching every candidate block remains open.

`Sketch.low_mass` bounds the total absolute contribution of
[body interactions of order at most (k+1)³](GSWOneCircular.md#body-interactions-for-unrestricted-observers)
by 2^(−k) eventually for every observer. The higher-order signed sum
remains open. `Sketch.circular_adaptive` proves statistical security for
[adaptive body queries](GSWOneCircular.md#adaptive-body-observations)
up to the same depth from a fixed library of at most 2ᵏ additive maps.

`Sketch.circular` proves [statistical security for additive body observations](GSWOneCircular.md#statistical-security-for-additive-body-observations)
in the full fresh game. The observer may see every mask and up to (k+1)³
fixed additive combinations of all bodies. Unrestricted observers remain open.

`Sidon.short_batch` proves an [information-theoretic limit on simultaneous affine corrections](GSWOneCircular.md#how-many-secrets-can-share-one-correction-table).
For 2W ≤ q and 4T < W, at most n/5 − k bits of helper bodies give
success at most 2^(1−k). Larger helper batches and distributional
reductions remain open.

`Hint.Project.Weight.necessary` and `sufficient` characterize the
[residual constraints for a Hamming weight guess](GSWOneCircular.md#what-guessing-the-hamming-weight-buys)
up to a factor of six and one unit of rounding. These local lemmas leave
the efficient construction of mixed coefficients open.

`Hint.Project.circular_of_fits` [constructs all multipliers from three coordinates](GSWOneCircular.md#constructing-the-multipliers-from-three-coordinates)
for bounded projections with three unit entries equal to one.
The projection and mixed data must still admit a sufficiently accurate
joint fit with inverse-polynomial probability.

`Hint.Project.circular_of_projection` allows [one exact equation chosen
from the helper transcript](GSWOneCircular.md#choosing-an-exact-equation-from-the-helper-transcript).
The guessing cost is polynomial even for a large divisor. Constructing an
efficient search with inverse-polynomial joint success remains open.

`Hint.Blocks.circular_of_common_gram` allows [independent retries with a
shared exact column](GSWOneCircular.md#retrying-with-one-shared-exact-column).
On an inverse-polynomial fraction of common seeds, each pair needs
inverse-polynomial conditional success. Constructing the search remains open.

`Hint.Gram.Moment.circular` uses [a fourth-moment bound](GSWOneCircular.md#fourth-moments-for-public-mask-trials)
for mixed certificates selected from public masks. It allows a 1/n²
tail over secrets and a separate 1/n² probability of exhausting all
trials. An efficient search with inverse-polynomial pass probability
and the induced binary LWE hardness bounds remain open.

`Hint.Gram.Moment.Balance.circular` computes the
[optimal split for the fourth moment](GSWOneCircular.md#computing-the-optimal-split-for-the-fourth-moment)
from finite mixed coefficients. The remaining search needs to supply
only product and linear residues. The pass rate and efficiency required
for binary LWE security remain open.

`Hint.Gram.Moment.Divisor.circular` reduces the same stored-view game to
[a quadratic search at a polynomial modulus](GSWOneCircular.md#a-quadratic-search-at-a-polynomial-modulus).
The public masks project exactly to uniform, and every passing matrix
lifts to a fourth-moment certificate. The probability that some pair
or weight lacks a solution is at most 2⁻ᵏ eventually. Efficient selection
and the induced binary LWE bounds remain open.

`Hint.Gram.Moment.Divisor.Shear.circular` converts
[a qualifying diagonal entry into a prescribed product](GSWOneCircular.md#from-a-diagonal-entry-to-a-prescribed-product)
by enumerating row swaps and additions at the auxiliary modulus d.
It loses a factor of at most n d in success probability. The diagonal
search and efficiency of the induced tests remain open.

`Hint.Gram.Moment.Divisor.Row.circular` permits
[nonzero errors after a row correction](GSWOneCircular.md#allowing-errors-after-a-row-correction).
It includes the diagonal criterion and searches both positions,
a unit scale and an additive coefficient. The loss is at most n²d².
Finding efficient proposals with the required success rate remains open.

`Hint.Gram.Moment.Divisor.Row.Fixed.circular` uses
[one nonuniform correction per parameter](GSWOneCircular.md#one-correction-per-security-parameter)
and one proposal call per block with the same success guarantee.
`Fixed.efficient` proves polynomial Boolean gate overhead for preparing
the proposal input directly from binary LWE rows. The proposal itself
and the remaining test circuits still require efficiency proofs.

`IntervalCover.Circuit.proposal_circular` uses
[one binary LWE assumption for both branches](GSWOneCircular.md#one-binary-lwe-assumption-for-both-branches).
The zero branch and polynomial sample bound are proved. The real branch
still needs inverse-polynomial proposal success and a polynomial circuit
bound for the complete test.

`Hint.Gram.circular_of_gram` uses [a signed quadratic form bound](GSWOneCircular.md#bounding-the-signed-residual-as-a-quadratic-form)
after an affine adjustment to the simulated outputs. It preserves all
previously successful draws. Finding an efficient search with sufficient
joint success remains open.

`Hint.Equation.circular_of_column` permits [unrestricted multipliers
for one exact equation](GSWOneCircular.md#unrestricted-multipliers-for-an-exact-equation).
An explicit construction eliminates all pairs incident to a coordinate
with a unit entry. Meeting the full residual budget remains open.

`Hint.circular_of_equation` allows [one exact integer equation shared
across all pairs](GSWOneCircular.md#one-exact-integer-equation-shared-across-all-pairs).
A single randomized binary LWE test pays a polynomial guessing cost for
the whole key. An efficient fixed-pair solver given that equation and
the helper transcript remains open.

`Mixed.Normal.circular_of_approximation` reduces certificate search to
[a finite approximation problem](GSWOneCircular.md#a-finite-approximation-problem-on-uniform-masks).
An eventual approximation factor of 2^(k²) on an inverse-polynomial
fraction of masks suffices. The efficient approximation algorithm is open.

`Mixed.circular_of_certificates` allows [linear and quadratic corrections
on the same helper rows](GSWOneCircular.md#combining-linear-and-quadratic-corrections).
A checked finite example requires both terms. The efficient asymptotic
construction and security from binary LWE alone remain open.

`Tensor.simultaneous` proves [existence of public certificates](GSWOneCircular.md#existence-of-public-certificates)
for all pairs and weights on the same uniform masks, with failure at most
2⁻ᵏ for sufficiently large k. Efficient certificate search remains open.

`IntervalCover.circular_of_certificates` gives a [polynomial relative precision
target with public certificate trials](GSWOneCircular.md#polynomial-relative-precision-and-public-certificate-trials).
This family uses the same fresh GSW construction with a larger interval
radius. The key-draw bound and reusable NAND invariant are proved.
Under the specified binary LWE tests, an efficient two-digit certificate
procedure with inverse-polynomial success on uniform masks would suffice.
Constructing that procedure remains open.

`WeakCompiler.circular` shows that [inverse-polynomial joint success
suffices](GSWOneCircular.md#inverse-polynomial-joint-success-suffices)
for a public compiler under explicit narrow binary LWE tests.
`WeakCompiler.circular_of_pair` gives the sufficient fixed-pair failure
threshold 2/n². Finding an efficient construction remains open.

`StoredParity.circular_of_search` and `StoredParity.search_of_circular`
relate circular security to [one-wayness of the original stored key](GSWOneCircular.md#one-wayness-of-the-original-stored-key)
in both directions. Each uses narrow binary LWE for its zero-branch
observer. The forward reduction still needs a one-wayness bound for
the derived candidates on a single actual key.

`Direct.MaskCell.circular_iff_ordinary` reduces the original game to
[one ordinary LWE column with the remaining key as auxiliary input](GSWOneCircular.md#one-ordinary-lwe-column-with-the-remaining-key-as-auxiliary-input).
The signed auxiliary gap has coefficient 2 M². The separate endpoint
uses narrow binary LWE. Bounding the auxiliary gap with the remaining
same-secret controls present is still open.

`Direct.MaskCell.circular_iff_single` reduces the original fresh-key
game to [randomizing one mask entry](GSWOneCircular.md#randomizing-one-mask-entry)
under one narrow binary LWE bound. The exact factor is M² for M joint
columns. A zero selector bit gives identical distributions. Bounding
the remaining bias with the entire key present is open.

`Direct.MaskCell.Circuit.single_iff` and `ordinary_iff`
[discharge the ordinary endpoint](GSWOneCircular.md#discharging-the-ordinary-endpoint-with-boolean-circuits)
of both equivalences from deterministic binary LWE circuit hardness
for polynomial-size mixture observers. The same-key auxiliary gap
remains open.

`Direct.MaskCell.Star.circular_iff` and `Star.Pin.circular_iff`
[remove all products involving the selected coordinate](GSWOneCircular.md#removing-every-product-involving-the-selected-coordinate).
The second comparison uses only n−1 hidden bits, with a public row
addition and an exact factor of two. Bounding its gap with the
remaining quadratic products present is open.

`Direct.MaskCell.Block.circular_iff` extends this to
[any hidden dimension d below n](GSWOneCircular.md#removing-a-whole-block-from-the-single-column-comparison)
with the same factor of two. The selected column is ordinary LWE.
The other columns retain products internal to d bits.
`Block.Dimension.raise_dimension` also allows the endpoint to use
binary LWE hardness at d. Bounding the body change with those
internal products present remains open.

`Direct.MaskCell.Block.TableGame.circular_iff` reduces the comparison to
[one narrow LWE sample with a triangular table](GSWOneCircular.md#one-narrow-lwe-sample-with-a-triangular-table).
It proves exact cancellation for a uniform body and negligible simulation
error for a real body. The test still receives one same-key quadratic
sample for each unordered pair. Bounding its gap remains open.

`TableGame.Arithmetic.staged_bound` gives a
[polynomial circuit bound and binary LWE reduction](GSWOneCircular.md#circuit-bound-for-the-triangular-table-test)
for the body comparison with arbitrary fixed affine table phases.
The compiler coins and noise are averaged inside the theorem.
The secret-dependent quadratic table remains open.

`TableGame.Shared.adaptive_stars` extends the comparison to
[quadratic terms touching a small set of bits](GSWOneCircular.md#quadratic-terms-touching-a-small-set-of-bits).
The set may depend on the secret and the ordinary LWE table before
the challenge. The proof requires polynomially many choices of the
set and its bit values combined. Full fresh GSW security remains open.

`TableGame.Shared.Compose.full_response` gives a
[conditional bound for all quadratic terms](GSWOneCircular.md#composing-the-removal-of-quadratic-terms).
The outstanding condition is a negligible upper bound on one signed
gain at each reachable stage with more than logarithmically many bits.
`Compose.alternative` shows exactly what a failure would require at
a single common stage under binary LWE.

`TableGame.Shared.Bridge.circular_of_gain` carries this estimate
[through to the original stored-key advantage](GSWOneCircular.md#from-the-gain-bound-to-the-original-stored-key).
The theorem is conditional on `GainBound` in addition to binary LWE
hardness at the cubic dimension. The implication from binary LWE alone
remains open.

`TableGame.Shared.Suffix.cubic_early` uses a hidden block of dimension
n − 1 and [discharges the later gains using binary LWE](GSWOneCircular.md#binary-lwe-covers-the-later-elimination-stages).
Only stages with fewer than (k+1)³ removed indices still need a gain
estimate in this version of the reduction. The initial stage is open.

`TableGame.Shared.Relative.cubic_log` [bounds the first logarithmically many stages](GSWOneCircular.md#relative-loss-along-a-sequence-of-fixed-corrections)
by nonnegativity. In the middle range it suffices to preserve a fraction
(s+1)/(s+2) of the current second moment whenever it exceeds a negligible
threshold, where s counts removed coordinates. This condition is open.

`TableGame.Shared.Interior.cubic_local` [changes only the products inside a growing set](GSWOneCircular.md#changing-only-products-inside-a-growing-set).
It reduces the open middle comparison to s pairs per step. The terminal
bound with all exterior products intact follows from binary LWE.
The relative estimate for these smaller changes remains open.

`TableGame.Shared.Edges.cubic_edge` uses a
[weighted maximum over sets of quadratic pairs](GSWOneCircular.md#a-weighted-maximum-over-sets-of-quadratic-pairs).
Binary LWE bounds every graph with an independent set of the assumed
LWE dimension. For the remaining graphs the condition `SumBound`
on individual signed shifts is open.

`Edges.Density.sparse` [extends the binary LWE bound to all graphs with fewer than (k+1)⁷ edges](GSWOneCircular.md#density-and-disjoint-pairs-in-the-remaining-graphs)
and to graphs within a logarithmic shortfall of the independent set
size. `Density.cubic_matching` leaves a conditional bound on disjoint
pairs in the remaining graphs. Its `LossBound` hypothesis is open.

`Density.Balance.balanced` proves that
[one pair has nearly equal contributions from its four assignments](GSWOneCircular.md#balance-of-the-four-bit-assignments-on-one-pair)
under weighting by the observer's squared response. The theorem
`cubic_balanced` connects this to the stored-key game, conditional on
the open estimate `SmallCorner` for the change after an affine correction.

`Density.Balance.SingleCell.uniform` bounds the final squared response
after [randomized single-entry mask replacements](GSWOneCircular.md#replacing-one-mask-entry-with-a-fair-coin)
by a negligible function under cubic binary LWE whenever the remaining
graph meets the sparse criterion. The exact difference from the original
mean is a signed sum. Bounding this sum is the open hypothesis in
`SingleCell.circular`.

`SingleCell.Tilt.retained` proves a negligible mean squared response
under cubic binary LWE when each of m scheduled products is
[independently retained with probability r](GSWOneCircular.md#retaining-a-random-subset-of-the-genuine-products),
m r² ≤ 1 and deleting the list would meet the sparse criterion.
The unrestricted endpoint r = 1 remains open.

`Overlap.stars` gives a negligible squared response for
[shared guesses across incident pairs](GSWOneCircular.md#preserving-every-product-touching-a-random-set-of-coordinates)
when t² ≤ |V|. All products touching a uniform t-element subset
of V keep their genuine phases. The result assumes cubic binary LWE
and the sparse criterion after removing the scheduled pairs.
The full vertex cover case remains open.

`Circuit.StoredOverlap.window` extends the overlap estimate to the
[full stored key at exact mismatch counts](GSWOneCircular.md#a-shorter-initial-segment-for-the-stored-key).
For hidden dimension d, binary LWE covers the count
floor((d − floor(√d))/2). The theorem `circular_iff_early` leaves the
signed sum of the preceding star differences open.

`StoredOverlap.Window.reduction` gives an
[adaptive cutoff J for the same stored-key game](GSWOneCircular.md#an-adaptive-cutoff-for-the-stored-key).
Under binary LWE the mean absolute conditional gap is negligible
at all counts from J to d−J. Fewer than J mismatches have negligible
probability under fair guesses. The unweighted signed sum of the
earlier differences remains open.

`Layers.Quadratic.circular_iff` uses
[blocks defined by quadratic polynomials](GSWOneCircular.md#a-quadratic-cutoff-in-edge-distance)
to remove Walsh frequencies within floor((k+1)²/2) edges of any
one reference graph under cubic binary LWE. The weighted contribution
of the remaining frequencies is open for unrestricted observers.

`Direct.Complement.Single.circular_iff_single` reduces the original
fresh-key game to [complementing one hidden uniform control](GSWOneCircular.md#complementing-one-hidden-control-on-the-original-key).
One doubled narrow binary LWE bound controls the comparison after
floor(d/2) complements. The reduction to one complement has exact
factor 2 n². The single-control comparison remains open.

`Direct.Flip.Original.PrefixGame.Shared.Random.circular_iff_trial`
[skips a uniformly random set of prediction groups](GSWOneCircular.md#skipping-a-random-set-of-prediction-groups).
For fixed positive c, the skipped count is the smaller of d and
floor(sqrt(d c (1 + floor(log₂(k+1))))). One doubled narrow binary
LWE test suffices at the same dimension d. The combined bias of the
remaining predictions on the original key is open.

`Direct.Flip.Original.PrefixGame.Shared.logarithmic` moves the
[prediction cutoff below the LWE dimension](GSWOneCircular.md#moving-the-cutoff-below-the-lwe-dimension)
by any fixed multiple of floor(log₂(k+1)). One doubled narrow binary
LWE test controls the sum of squared conditional biases in that
interval. The cost of extending the estimate to the entire prefix
grows exponentially in d. The earlier predictions remain open.

`Direct.Flip.Original.PrefixGame.circular_iff_first` restricts the
[original-key prediction problem to the first d indices](GSWOneCircular.md#restricting-prediction-to-the-first-d-indices)
under one narrow d-dimensional binary LWE bound. With a separate doubled binary LWE
test, `PrefixGame.all_later` bounds the mean squared conditional bias of
every eventually later index.

`Direct.Flip.Original.circular_iff_clean_prediction` reduces the current
fresh-key game to [prediction from the original stored key](GSWOneCircular.md#predicting-a-bit-from-the-original-stored-key)
given negligible advantage for one full-dimension binary LWE test.
The bounded sampler contributes negligible error. Proving this prediction
bound from binary LWE alone remains open.

`Direct.Flip.circular_iff_predict` expresses the initial mismatch
comparison as [one averaged bit prediction bias](GSWOneCircular.md#a-public-transformation-for-the-added-vertex).
The public transformation preserves the current distribution on a
correct guess and adds one vertex on a wrong guess under exact interval
noise. Lean bounds the bounded-sampler discrepancy at the two endpoints.
The prediction bound with the other products intact remains open.

`Direct.Square.all_layers` bounds the conditional mean squared bias
for every mismatch count from ceil(d/2) to n−ceil(d/2) with one
binary LWE test on twice the original column count. At d = (k+1)³,
`Square.circular_iff_stars` leaves a signed sum of individual vertex
changes below ceil(d/2). The [small-count comparison](GSWOneCircular.md#squared-bias-at-every-central-mismatch-count)
is still open.

`Tangent.Clique.Direct.circular_iff_direct` gives a
[direct all-level comparison](GSWOneCircular.md#direct-polarization-at-every-gadget-level)
for the original fresh key with one narrow binary LWE test at dimension
(k+1)³. The signed test includes the zero branch. The finite comparison
is exact at the fresh noise law. Bounding the remaining signed grid
transform for efficient observers is open.

`Tangent.Clique.Fresh.circular_iff_fresh` transfers the mismatch grid
to fresh GSW rows with explicit control-body shifts. The public samples
stay unchanged and the empty set gives the original stored-key law.
`Fresh.circular_of_prefix` accepts a partial-sum bound directly on
these [fresh-row probabilities](GSWOneCircular.md#the-mismatch-comparison-on-fresh-rows).
Proving that bound for general efficient observers remains open.

`Tangent.Clique.Grid.circular_of_prefix` gives a weaker sufficient
hypothesis for the same two binary LWE tests. For t = k+1, the signed
partial sums of 4^(−u) L(u) from order t through n/2 may grow as a
polynomial times 2^floor(t/6). The grid supplies an extra factor
2^(−floor(t/3)). The [partial-sum bound](GSWOneCircular.md#signed-partial-sums-across-mismatch-orders)
for general efficient observers remains open.

`Tangent.Clique.Grid.circular_iff_grid` cancels all mismatch orders
below t = k+1 using the zero-branch binary LWE test at dimension 2t⁵
and a signed binary LWE test at t³. The remaining sum preserves
cancellation within and across orders. Bounding it for efficient
observers remains open. See the [growing cutoff](GSWOneCircular.md#cancelling-a-growing-range-of-mismatch-orders).

`Tangent.Clique.circular_iff_cliques` gives a second route from the
two-block test. Two adjacent mismatch sizes cancel the pair contribution.
Under the two binary LWE bounds the open quantity is a signed sum over
sets of 3 through d/2+1 mismatch vertices. See the
[central layer calculation](GSWOneCircular.md#two-central-layers-of-the-mismatch-clique).

`Tangent.Twin.circular_iff_exceptional` reduces the full fresh GSW
game under two binary LWE bounds to the signed clean bias on secrets
where the mean squared perturbed bias is too small to control it.
The two-block test shares both the secret and the shift. The remaining
signed mean is open. See the [conditional second moment](GSWOneCircular.md#keeping-the-secret-fixed-across-two-trials).

`Tangent.circular_iff_full` uses two original-dimension binary LWE tests.
A single uniform vector z adds the shared products 2^a zᵢ zⱼ to the
triangular bodies. The remaining comparison doubles z at a uniform
scale, with loss k+1. `Tangent.energy` also bounds the mean squared
signed gap across complementary assignments in a block version. The
consecutive-scale comparison for the compiled observer remains open.
See the [outer-product simulation](GSWOneCircular.md#adding-one-shared-outer-product-to-the-triangular-table).

`Internal.Shuffle.circular_iff_many_vertices` groups interactions by
their secret coordinates. Put r = k+1. For fixed c, the signed total
from interactions using at most cr coordinates after 2(12c+1) shuffles
is at most 2^(−r) in magnitude once r ≥ max(8,9c⁴). This includes
all pairs on those coordinates. The bound is unconditional. Under the
binary LWE test hypotheses the remaining security question is the
signed sum for interactions using more than cr coordinates.

`Internal.Shuffle.circular_iff_above` removes all interactions with
at most c(k+1) rows for any fixed natural c. The aggregate error is at
most 2^(-(k+1)) once k+1 ≥ max(8,c²), for every observer. The reduction
uses the full-dimensional zero test and 2(12c+1) explicit tests at
binary LWE dimension (k+1)³. The signed sum over larger interactions
with the repeated shuffle weights remains open.

`Internal.Shuffle.circular_iff_average` randomizes the balanced partition
in the fresh GSW triangle test. At r = k+1 and k ≥ 1, every interaction
with at most r³/3 rows has absolute weight at most (2r+1)²/4^r.
`Internal.Shuffle.circular_iff_dense` isolates larger interactions if
the sum of absolute coefficients below the cutoff is at most 2^r times
a polynomial. This condition and the remaining signed bound are open.

`Internal.circular_iff_survivors` keeps every cross-block pair exact
in the [fresh GSW triangle](GSWOneCircular.md) reduction. Its signed
remainder only involves row sets containing 2(k+1) vertex-disjoint
pairs. The triangle test uses dimension (k+1)³ and loss (4(k+1)+2)².
The zero test uses dimension 2(k+1)⁵. The remaining signed bound and
the sufficient class estimate in `Internal.circular_of_mass` are open.

`Sides.circular_iff_survivors` reduces fresh GSW one-circular security
to a signed sum over interactions with at least k+1 distinct lower and
k+1 distinct upper endpoints. The triangle test uses binary LWE at
dimension (k+1)³ with loss (4(k+1)+2)². The zero test retains dimension
2(k+1)⁵. `Sides.grouped` gives the exact sum and `Sides.circular_of_tail`
gives a sufficient absolute bound on class totals. Proving negligibility
from binary LWE alone remains open.

For the [fresh GSW triangle](GSWOneCircular.md),
`Compose.circular_iff_both` isolates interactions using more than r
distinct lower endpoints and more than r distinct upper endpoints, for
logarithmic r. The reduction uses a single explicit triangle test and
the zero-branch test, both at the full binary LWE dimension.
`Compose.identity` proves the exact triangle loss (1 + 2 · 16^r)² for
these two assignments without per-row advice. `Compose.circular_of_balances`
gives a sufficient polynomial bound on the sum of absolute class totals
weighted by 2 to the smaller endpoint count. Both this estimate and the
general signed remainder bound are open.

`Color.identity` uses one randomized full-dimensional binary LWE test to account for all
interactions occupying at most r of 2r random colors. This includes every
interaction on at most r rows. The exact loss is 2 · 16^r.
`Color.circular_iff_tail` isolates the remaining signed sum for logarithmic
r. `Color.circular_of_mass` gives a sufficient polynomial bound on
∑ 2^j |L(j)|, where L(j) sums all interaction coefficients at order j
before taking the absolute value. That bound is open.

For the fresh GSW triangle, `Half.cost_eq` proves an exact binary LWE
bound after independently randomizing each row's high digits with
probability one half. `Half.circular_iff_restored` allows keeping any
specified logarithmic number of rows exact under a uniform negligible
bound on the corresponding LWE tests. `Cover.circular_iff_full` keeps
every row touching the last l coordinates exact at a cost of 2^l
times a single full-dimensional binary LWE advantage. This allows
logarithmically many coordinates. The acceptance change on the
remaining rows is open.

The [fresh stored-key one-circular game](GSWOneCircular.md) has several
distributional reductions. `Star.circular_iff_bit` reduces it under the
zero-branch binary LWE bound to predicting any one chosen bit with
all products involving that bit erased. The loss against uniform is
exactly two. `Star.linear` proves the binary LWE baseline when all
other products are erased too. `Star.exterior_bias` keeps all products
except those internal to a chosen m-bit block. Under binary LWE at m and
n, `Star.circular_iff_interior` leaves the change in prediction success
from restoring those internal products open.

`Core.circular_iff_block` reduces the
triangular input to d hidden bits for any eventual 2t²+3 ≤ d ≤ 2t⁵,
where t = k+1. This range guarantees enough randomness for hashing.
`High.suffix_cost` simulates the table after the first binom(h,2)
rows have randomized high digits using h-dimensional binary LWE.
`High.circular_iff_digit` leaves the bias of predicting one added fair
bit in an earlier row, given the derived observer and the intact
same-key suffix. This bias remains open. The two binary LWE bounds
are at dimensions n and h, with h=d=n allowed.

`Overlap.circular_iff_overlap` handles all rows together. A rank-one
change of the masks cancels every wrong guess of an integer overlap.
`Overlap.finite` gives a factor d+1 on parity correlation and
`Overlap.circular_of_search` connects the new decoder to the stored-key
game. The required search bound on a quadratic table remains open.

`Query.circular_of_search` proves the same security conclusion given
those two bounds and negligible success of a specific family of solvers
on one triangular table. `Query.search_bound` gives the finite inequality
and `Query.query_count` bounds the number of oracle calls. The extra
search bound has yet to be derived from binary-secret LWE.
`SearchSpectrum.mass_negligible` bounds the expected absolute mass of
any polynomial number of conditional recovery coefficients with a single
binary LWE validation test per depth family. The remaining signed sum in
`SearchSpectrum.circular_of_tail` is open.
`SearchFiber.energy_negligible` bounds the expected sum of squares of
all groups of conditional coefficients by validating at a chosen hidden
dimension. `SearchFiber.circular_of_meanRatio` still needs a polynomial
bound on the expected ratio of true-shift squared success to mean squared
success over hidden-bit guesses.

`Exterior.rms_negligible` bounds parity correlation after public
processing of the triangle with only internal products removed from
a hidden block. Products involving sampled bits remain intact.
`Exterior.circular_iff_exceptional` leaves the signed contribution of
large true correlations relative to that processed distribution open.
`Exterior.circular_of_restrictions` gives a sufficient condition on
restrictions of the random hidden-bit guesses.

`Slot.adaptive_negligible` discharges each late row and digit on the
actual table, even under an index choice depending on the full draw.
At binary LWE dimension n, `Slot.circular_iff_band` leaves only rows
before binom(n − c floor(log₂(k+1)), 2) for any fixed c. The early
contribution is open.

`Triangle.circular_iff_table` reduces the
open question to a derived test on binom(n,2) noisy weighted products
against uniform. All ordinary rows are generated by binary subset sums
from that same table. The statistical losses are negligible, and the
comparison uses one narrow binary LWE bound for the zero branch.
Proving the quadratic table gap negligible remains open.

[`Triangle.MixedBasis.circular_iff_uniform`](GSWOneCircular.md#random-bases-for-the-quadratic-terms)
allows a public uniform invertible change of basis modulo 2^(2(k+1))
on the quadratic terms. The decoded noise fits the original tolerance
for k ≥ 22. The resulting joint test still needs a binary LWE bound.

[`Triangle.FreeMask.circular_iff_weighted`](GSWOneCircular.md#one-uniform-matrix-and-a-weighted-secret)
uses an independent uniform matrix in `embeddedBatchProblem` at a loss
of at most binom(n,2)+1. The secret consists of the binary bits and
their weighted pairwise products. Security for this derived test from
binary LWE alone remains open.

[`FreeMask.Extract.circular_iff_residual`](GSWOneCircular.md#extracting-a-shorter-secret-and-isolating-the-matrix-error)
proves extraction of a length-(k+1)³ uniform secret up to negligible
distance for the weighted embedding. With three binary LWE tests at
that dimension and the original zero-branch bound, the remaining
comparison removes the weighted matrix error from the bodies while
keeping that error in the public matrix. The comparison and the
derived circuit bounds are open.

[`Extract.Internal.circular_iff_internal`](GSWOneCircular.md#restricting-the-matrix-error-to-internal-pairs)
restricts this error comparison to h = (k+1)⁵ + 2k hidden bits and
their internal pairs. A reversible translation absorbs all mixed pairs.
The same LWE dimensions suffice with the new derived tests. The
internal error comparison remains open.

[`Extract.Pairs.circular_iff_pairs`](GSWOneCircular.md#removing-the-linear-matrix-error-and-the-separate-body-noise)
removes the linear error and separate narrow body noise from that
comparison at negligible cost. Only the weighted internal products
contribute to the body difference. The public matrix still contains
the entire error matrix. Bounding the remaining gap and the derived
circuit sizes remains open.

[`Extract.Copy.circular_iff_copy`](GSWOneCircular.md#secret-reuse-in-the-weighted-error)
compares reusing the hidden bits with sampling independent bits in the
weighted error. [`Projection.circular_iff_remainder`](GSWOneCircular.md#projecting-the-response-on-the-copied-secret)
removes any fixed subspace of responses on the copy with dimension at
most 2^k at cost at most 2^(−k/2). The remaining contribution and the
derived circuit costs are open.

[`Transfer.circular_iff_reused`](GSWOneCircular.md#direct-comparison-with-uniform-bodies)
reduces the stored-key game directly to the same-secret response
against uniform bodies under the zero-branch and two row bounds.
[`Transfer.independent_bound`](GSWOneCircular.md#average-response-for-independent-corrections)
controls the mean absolute response for an independent correction
using a two-batch binary LWE test. Bounding the same-secret response
and proving efficiency of the reductions remain open.

[`Row.circular_iff_row`](GSWOneCircular.md#shifting-the-body-by-one-hidden-row)
keeps the same secret in both terms. Adding a single hidden row to
the body gives a negligible mean squared response under the paired
LWE bound. The change from the unshifted body is still open.

[`Scaled.circular_iff_adjacent`](GSWOneCircular.md#doubling-a-scaled-hidden-row)
handles integer row multipliers up to 2^(t²−30t) using a scaled paired
LWE test, where t = k+1. The remaining goal is the absolute signed
average over the last 30t doublings, together with circuit bounds.

[`HighRow.circular_iff_bit`](GSWOneCircular.md#one-coefficient-bit-at-the-gadget-weight)
starts at the gadget weight using two row tests and a full-dimensional
binary LWE test in addition to the zero-branch bound. This leaves 2t
doublings expressed as one hidden coefficient bit shared by the batch.
The correlated bit gap and the short-dimension row circuit bounds
remain open on this route.

[`HighRow.External.circular_iff_bit`](GSWOneCircular.md#an-independent-shift-and-the-boolean-circuit-bounds)
uses an independent shift of the uniform weighted table. For a
polynomial-size stored-key observer, `Gates.zero` and `Gates.full`
discharge both LWE costs under `HardAt samples` at the original
dimension. No short-dimension test occurs in this theorem. The
remaining open estimate compares the two adjacent high-digit shifts
averaged over their common exponent.

[`ListShift.negligible_loss`](GSWOneCircular.md#secret-dependent-selection-from-a-list-of-affine-corrections)
proves a negligible mean absolute bias for secret-dependent choices
from polynomial-size lists of affine corrections under the same
`HardAt samples` assumption. [`Incident.circular_iff_outside`](GSWOneCircular.md#retaining-pairs-incident-to-a-logarithmic-block)
keeps all products touching a logarithmic set of coordinates chosen
from the bottom mask block. The contribution from pairs entirely
outside this set remains open.

[`Counts.circular_iff_counts`](GSWOneCircular.md#retaining-coefficients-described-by-subset-counts)
adds a constant number of possibly overlapping subset counts to the
list reduction. A separate direct simulator route,
[`Accept.Sampler.circular`](GSWOneCircular.md#testing-a-simulator-on-generated-helper-masks),
proves the complete stored-key implication from a public coefficient
circuit and a collision bound on successful witness seeds under binary
LWE. The circuit and coverage requirements are incompatible under
the same LWE assumption.

[`Third.circular_of_bank`](GSWOneCircular.md#shortening-the-starting-tensor-by-division-by-three)
verifies a polynomial circuit for shortening a starting tensor given
short representations of one third of each helper column product.
Such representations exist with probability at least 1 − 2⁻ᵏ over
uniform masks. `Barrier.no_thirds` excludes polynomial-size circuits
meeting the joint success requirement under binary LWE.

[`Grid.circular`](GSWOneCircular.md#four-calls-on-random-outer-products)
reduces the full stored-key game to one public algorithm producing a
short integer H with A H Aᵀ = x yᵀ modulo q on an inverse-polynomial
fraction of independent uniform triples A, x, y. The four-call
reduction, noise bound and circuit costs are proved. `Barrier.no_grid`
excludes the required public algorithm under binary LWE.

[`Grid.Low.circular` and `Structured.implication`](GSWOneCircular.md#the-structured-sis-problem-and-the-direction-of-the-reduction)
allow a polynomial helper modulus and identify the exact structured
inhomogeneous SIS equation. `Barrier.no_structured` rules out the required
efficient solver under binary LWE.

[`Barrier.negligible_rate`](GSWOneCircular.md#why-the-public-coefficient-route-fails-under-binary-lwe)
proves that all polynomial-size public coefficient generators for the
interval score have negligible acceptance probability under `HardAt a`.
The reduction gives a binary LWE advantage of exactly half the uniform
pass rate. It applies to general matrix rank and permits the score's
approximation error. It does not resolve the circular-security game.

`SingleScale.circular_iff_single_scale` gives
an equivalence under two explicit binary LWE bounds. Only one noisy
weighted product per unordered pair remains in the intermediate game,
alongside ordinary samples under the same secret. Showing its gap is
negligible is open.

`Parity.inversion` expresses the full advantage
as the absolute value of a sum of Walsh coefficients.
`Parity.coefficient_cost` reduces each coefficient to binary LWE at half
dimension. For t = k+1, `Parity.fiber_cost` groups the coefficients by
their first 2t³ bits in any fixed order. A single dimension-t³ binary LWE
test covers each signed group. `Parity.circular_iff_fiber_tail` removes
polynomially many groups given bounds for all selector sequences. The
combined contribution of the remaining groups is open.

Under explicit binary LWE bounds at the
original dimension, `Prediction.circular_iff_prediction` proves equivalence
to negligible average bias for an observer-induced predictor. The selected
control encrypts zero in the predictor input. Later controls still encrypt
secret bits. `Prefix.circular_iff_first` discharges the suffix using one
binary LWE bound at dimension d. Taking d = t⁴ leaves the average bias
over the first t⁴ of 2t⁵ indices open. The smaller dimension is an explicit
choice of LWE parameters. No change to the encryption algorithm is needed.
`Extrapolate.circular_of_difference` isolates a normalized order-2t
difference of the acceptance probabilities, using one binary LWE test
at dimension 2t³. Bounding this difference for general efficient observers
remains open.
`Interaction.cancel` removes every term involving fewer than t controls
after uniformly randomizing the replacement positions. At LWE dimension
t³, `Interaction.circular_of_mass` leaves a weighted sum over orders t
through n/2. Its required decay for efficient observers is unproved.
`Interaction.Unrank.uniform` verifies the explicit fixed-size subset
sampler used here. `Unrank.cost` bounds its count and decoding work in
arithmetic and set operations, with a primitive uniform finite draw.
`Restriction.circular_iff_adjacent` isolates a single random column change
under LWE bounds at two dimensions. These routes do not require a public
quadratic solver.

The alternative fixed-pair reduction bounds the
real-versus-zero advantage by two binary-secret LWE advantages, negligible
flooding loss, and a weighted-product failure probability. Constructing an
efficient public solver for the single fixed pair (0, 1) with negligible
failure remains open. `Security.circular_of_pair` proves that this pair
suffices for the full stored key under the two explicit LWE bounds.
`Validation.grid_obstruction` rules out scaling a public affine solver by
the target weight when its explicit held-out-row test satisfies binary
LWE hardness. General public solvers remain outside this obstruction.
`Carry.Interval.circular_of_projection` gives a sufficient public test
using hidden wrap counts.
`Carry.Interval.Block.interval_obstruction` rules out negligible rejection
for that test if eight explicit binary LWE advantages are negligible at
smaller dimension and noise. General wrap interpolation remains open.
`Fraction.circular_of_search` gives a different sufficient condition using
a quadratic correction computed from uniform helper masks. No efficient
search with negligible rejection has been established.

The requested ordinary-LWE-only, same-secret bootstrappable GSW security proof
is **unfinished**. The earlier triple-local compiler route remains unresolved. The current arguments do not
prove that a specified efficient public generator meets the reusable refresh
budget with the required probability on the actual asymptotic source masks.
The alternative production-sampler proof still retains the unproved
`deletedReplacementAdvantage`, and formal polynomial-time reduction closure
is also missing. No verified live computation or newly applicable theorem
resolves these gaps. Resuming the full proof requires a new mathematical
argument for that generator bound or another compatible proved construction;
this is not an impossibility claim or a weakening of the objective.

The latest generator review establishes a public key-list
weakness for the EXACT target-pair-only shortcut in `GSWTripleLocalCompiler.lean`.
With useful bounds, the resulting three-bit quadratic constraints leave at
most `1+n+choose(n,2)` compatible keys. A prefix version supports incremental
enumeration. The source-compiler bridge handles the actual `4*A*u=0` torsion
condition by scaling at a lower gadget weight; scaling at the top weight
would erase the target. This is a pointwise candidate-key theorem and checked
enumeration algorithm, not a completed formal LWE attack/reduction-class proof.
It does not exclude the dense compiler or generators with approximate cubic
equations. No successful efficient asymptotic generator is supplied.

The new standard-library checker covers fifteen synthetic local-constraint
cases up to n=64, with nine exhaustive small-dimension comparisons and sharp
529-candidate saturation at n=32. Separate source fixtures check 1,296 full
ambient phases and 1,296 scaled local phases. All full compiler error bounds
hold; the unscaled LOCAL projection fails in 432 cases, confirming why the
factor-of-four correction is necessary. These synthetic constraints are not
claimed to be ordinary-LWE-generated public views. See
`scripts/check-gsw-triple-local-keys.py` and
`docs/GSWTripleLocalKeyExploration.json`.

Both library roots build successfully (9,266 jobs). The focused audit checks
1,109 declarations using only propext, Classical.choice and Quot.sound, with
no sorryAx or added cryptographic axiom. All 490 authoritative Lean/config
inputs match the validated mirror. The full proof has not been completed.

The preceding character compiler is connected to the complete
original-bit gadget-control layout, actual stored key generation and reusable
same-key evaluation in `GSWLinearCharacterBootstrap.lean`.
`GSWLinearCharacterPolynomial.lean` proves a public coefficient bound for its
actual cubic discrepancy. Every constant, linear, repeated-index and genuine
cubic target is accounted for, including low gadget levels without division
by four. The bound is computed from the returned coefficients; no cancellation
or correct-control premise is assumed.

The actual key-generator support theorem derives both public-table and
completed-control noise bounds from scalar error support. These controls feed
the existing refresh theorem and arbitrary finite shared NAND programs under
the explicit evaluator margins. Exact standard IND-CPA game/advantage equalities
retain the entire prior context beside the completed stored controls and
connect their publication to the preceding ordinary-LWE reduction.

The remaining main requirement is an efficient public generator whose computed
whole-table bound meets those margins with proved probability on the ACTUAL
asymptotic source-mask distribution. Formal polynomial-time reduction closure
also remains unproved. The production sampler and key schedule are unchanged;
its older `deletedReplacementAdvantage` remains unproved.

That integration passed 9,264 build jobs and its 1,081-declaration audit, with
488 mirrored inputs. The new shortcut filter above does not close the
remaining dense-generator shortness or polynomial-time closure obligations.

The new standard-library replay checks 1,936 saved exact preimages and all
31,344 complete gadget-control slots, without another lattice search or mask
resampling. One finite table meets the conservative bound and actual rounding/
decoding margins: 977 public-table columns, 2,496 controls, and 13,898 ordinary
source columns. Its retained source permits verified key recovery at the
actual radius, so it is insecure. This is a supported coefficient replay,
not a joint sampler experiment or asymptotic hardness result. See
`scripts/check-gsw-character-complete-targets.py` and
`docs/GSWCharacterCompleteTargetReplay.json`. The sparse Lean smoke builder
separately checks low/noncubic cases and the saved top control in the full
stored layout; it is not a full-budget generator.

The preceding continuation proves a complete-view reduction
for the public character compiler in `GSWLinearCharacterSecurity.lean`.
Every correction uses one common retained LWE batch and is added to a fresh
recursive zero ciphertext under the same original key as the public table.
The actual source simulator, joint key generator and standard one-time IND-CPA
experiment are explicit. The final advantage bound contains only the existing
uniform-secret ordinary-LWE reduction terms and statistical losses, with no
remaining cubic-control/circular advantage for this candidate's view.

The complete translation is publicly invertible conditional on the retained
source, so its uniform-source branch is uniform JOINTLY in the table, source
and all controls. This is stronger than separate marginal arguments.
`freshDraw_control_error_bound` proves the real shared-source error bound for
every binary key, every mask draw and every supported error tape. A new smoke
theorem instantiates the saved coefficient witness in two materialized controls
sharing all six source errors: both errors are at most 13,568, including the
fresh recursive-zero contribution. The finite source remains recoverable.

That reduction-only continuation passed 9,261 build jobs and its 1,051-declaration
audit, with 485 mirrored inputs. It did not prove negligible advantage for an
arbitrary unbounded builder. The new integration above retains this limitation.

The new lattice study returns 1,936 preimages, twelve exact nonmembership
certificates for its restricted map, and 827 selected improvements across all
2,000 required triple/level slots. One finite 64-level table meets the conservative
bound with maximum J=14,080 against cap 36,480. That source has a verified public
key-recovery certificate at its actual noise radius, so the pass does not supply
a secure parameter family. All 3,936 candidate/selected certificate occurrences
and 2,000 per-slot source/full-coordinate fixtures replay independently. These
fixtures retain toy public tables; complete joint production security is still
unproved. See `scripts/search-gsw-linear-character-compiler.py` and
`docs/GSWLinearCharacterCompilerExploration.json`.

The preceding compiler-only validation passed 9,259 build jobs and a
1,037-declaration audit, with 483 mirrored inputs. The new joint construction
above closes its finite retained-view reduction obligation; it does not supply
the missing efficient shortness theorem or a completed secure FHE family.

The new n=3,m=2 top-weight witness also satisfies every constraint of its
previously unresolved bounded-error query (J=12,544 <= 36,480), including the
equivalent degree-four entry. Their historical solver records remain unknown;
feasibility of those two entries is now independently certified by this witness.

The preceding bounded lower-order error compiler plan is
implemented in `scripts/search-gsw-bounded-error-compiler.py`, with results in
`docs/GSWBoundedErrorCompilerExploration.json`. It permits certified first- and
second-order source errors and applies exact Boolean Walsh bounds to every
error layer. The fixed four-case experiment records five distinct solver
queries returning unknown and three mathematically equivalent degree-four
entries reusing those unresolved results. No random-mask candidate meeting the
conservative complete refresh cap was obtained; no full-table expansion or
production integration is entered. These are inconclusive queries, not infeasibility
certificates or a general obstruction to the relaxed class.

Standard-library replay independently checks the four new baseline certificates
and full-coordinate/source fixtures, all 82 previous main certificates and
112 previous fixtures, with no worsened bound. Checks also cover 1,000 direct
structured-source phase cases, all-layer Walsh bounds, higher-secret-degree
residual coordinates, malformed certificates, corrupted ciphertext coordinates,
worker cleanup and deadline fallbacks. Structured fixtures validate the broader
class and adapter; they are separate from the random-mask study results.
All initiated jobs are terminal. All 481 authoritative Lean/configuration
inputs still match the validated mirror. The asymptotic success-probability,
efficient-generation and complete joint-security obligations remain unproved;
no production sampler, hardness premise, secret or key schedule changed.

The preceding Boolean polynomial compiler plan is implemented, with exact
constraints, supported-error certificates, complete
ciphertext coordinates and independent replay. The bounded eight-case study
delivers ten improving certificates across seven target instances, all of
actual total degree three. No genuinely degree-four/five improvement is
obtained, so the conditional full-table and production-integration gates
are not entered. The unresolved solver queries remain inconclusive.
See `scripts/search-gsw-boolean-polynomial-compiler.py` and
`docs/GSWBooleanPolynomialCompilerExploration.json`.

The main scheduler records 216 target/degree entries: eleven are ruled out
by the derived certificate lower bound, eighteen exceed the size cap,
149 are unstarted at the global deadline, two hit construction deadlines,
seven hit wall deadlines, 26 return unknown, two return sat and one returns
unsat for its scoped strict-improvement query. Valid improving models are
checked independently even when the solver returns unknown; optimality is
not inferred from those models. Replay checks all 82 main certificates and
112 complete-coordinate/source views, plus the retained pilot's six baseline
certificates. The pilot's search time is charged to the same 20-minute cap.

Every sampled toy source has a unique compatible key under exhaustive finite
enumeration. The tiny grid cannot meet the current refresh budget even with
zero compiler discrepancy; it is an algebraic/local-error diagnostic, not
a secure parameter family. The family probability, efficient-generation
and full ordinary-LWE integration obligations remain unproved. No production
sampler, Lean source, hardness premise or key schedule changed. All initiated
generation/replay processes are terminal. The previous blocked applicability
audit is historical; this new branch does not resolve its core security gap.

The preceding continuation gives an exact all-target basis
certificate for the approximate compiler. Twenty-four small bases and all
3,420 target witnesses are checked with rational arithmetic; independent
replay reconstructs their Gram--Schmidt data through LDL factorization.
Nine universal bounds meet the finite refresh budget, all on recoverable
source inputs. A derived polynomial bound on the normalized mean-square
basis profile would suffice asymptotically, but its probability for a
specified efficient public generator remains UNPROVED. This sufficient
criterion adds no new assumption and is not a completed security theorem.
See `scripts/check-gsw-approximate-basis-bound.py`,
`docs/GSWApproximateBasisBoundExploration.json`, and the latest research entry.

The approved approximate cubic compiler plan is implemented.
It trades bounded cubic-message discrepancy against source-error amplification,
with a public supported-error certificate and complete ciphertext coordinates.
The regression improves 14 of 16 toy comparisons and checks 192 phases.
The bounded sixteen-case study delivers 58,052 approximate candidates and
55,404 selected target/level certificates across 48 radius tables. It checks
2,988 sampled complete-coordinate/table views; 16 exceed the decoding margin.
Ten finite whole-table budgets pass, all with ordinary-input recovery
certificates. Those toy successes do not prove a secure parameter family.
The study records 119 completed lattice searches, two reduction timeouts,
four case timeouts and nineteen unstarted searches. Coverage and optimizer
completion are recorded separately.
See `scripts/search-gsw-approximate-tensor-compiler.py`,
`docs/GSWApproximateTensorCompilerExploration.json`, and the latest research entry.

The gate remains unproved: the specified public algorithm must meet the
complete reusable bound with sufficient probability in the intended parameter
family, with proved polynomial-time implementation and reduction closure.
No new hardness premise or acyclic schedule was introduced. Production Lean
integration was not entered. Earlier blocked audits describe the unresolved
full-security gap; the new research does not close it.

The preceding concentration audit checked 720 exact Frobenius-norm budget
substitutions without adding a passing candidate. It can save a polynomial
dimension factor but does not prove coefficient shortness. See
`scripts/check-gsw-cubic-tensor-noise.py` and
`docs/GSWCubicTensorNoiseExploration.json`.

The implementation now includes
an explicit positive three-block cubic compiler. Inclusion-exclusion cancels
first- and second-order source errors; the original-key phase is the target
cubic plus a public tensor contraction of three error vectors. Public modular
preimage construction handles both odd and even pivots, with exact certificates.
The 20-case grid yields 90 compiled controls, six certified infeasible targets,
and two timed-out cases. All 17,496 exhaustive algebra checks and 4,336 sampled
source-phase checks pass. There are 538 sampled decoding-margin failures.
Twenty-three control bounds meet the finite radius-one refresh budget; every
such source instance also has a public ordinary-input key-recovery certificate.
There is no compatible asymptotic tensor-norm/failure theorem or full security
proof. This is a concrete algebraic route with finite diagnostics, not a
production construction or an impossibility result. No Lean source changed.
See `scripts/search-gsw-cubic-tensor-compiler.py`,
`docs/GSWCubicTensorCompilerExploration.json`, and the latest research entry.

The preceding bounded nonlinear synthesis search is also implemented.
Both 12-node and 24-node MaxSMT queries timed out without a usable new model;
the synthesis result is inconclusive, not an infeasibility proof.
All six seed formulas fail the 99-percent per-level screen. Validation covers
196,608 seeded held-out cases (1,179,648 formula/case evaluations), every
gadget level, 2,976 paired error assignments and 5,472 complete cubic-control
slot checks. The public table and original secret are preserved.
A seed-specific mathematical argument gives constant failure at useful
top/quarter weights for uniform interval errors, with the existing sampler's
TV adjustment. It does not rule out the broader nonlinear circuit family.
See scripts/search-gsw-nonlinear-compiler.py,
docs/GSWNonlinearCompilerExploration.json, and the latest research entry.
No candidate reaches the asymptotic noise/failure/reusability gate, so no
production Lean code or security interface changes. The full joint
ordinary-LWE reduction remains missing; earlier blocked audits are historical.
The preceding continuation checks two possible efficiency shortcuts. Direct
signed-branch evaluation retains variance `225^M/2-1/4` for M controls
even for a fair observer bit. A public filter returning one of T affine
anchor proposals has wrong-anchor/correct-output probability at most
`T*|allowed phases|/q`; a successful narrow-noise sampler in this class
would expose the secret-bit triples. All 107,008 labeled proposals,
2,176 phase atoms and 336 wrong-anchor uniformity cases pass finite checks.
These are candidate-specific mathematical deductions and executable
checks, not a general impossibility result or new Lean security theorem.
The larger-table continuation now checks 24 retained tables at moduli
512 through 32768, all beyond the earlier parity obstruction. All 48
one/two-round cases have exact negative two-phase events, including 24
with a strict decoding margin. A derived phase-gap/Fourier argument
extends this obstruction to polynomial-size tables at exponential modulus
with probability at least `1-p/q`, for finite round counts retaining a
phase gap. This rejects exact positivity of the fixed translation kernel,
not approximate or source-dependent simulation.
A separate noise-aware leftover-hash calculation permits negligible
statistical distance from a positive, secret-defined law for one local
kernel. Exhaustive finite checks retain the public table and subset-error
side information: 8,768 tables and 339,968 selector choices pass. This is
a mathematical bound with executable checks, not a new Lean theorem or
an efficient public sampler. Joint control-table composition and an
efficient compatible sampler remain unproved. See
`scripts/check-gsw-rerandomization-phase-obstruction.py` and
`docs/GSWRerandomizationPhaseObstructionExploration.json`.
The new complete-ciphertext diagnostic tests 1,152 retained public tables
and 3,584 cases. All 3,072 modulus-four/eight cases retain negative mass.
A public modulo-two certificate gives a signed event of mass exactly
`-1/4` in all 3,381 negative cases and applies to those fixed tables for
any positive number of rerandomization rounds.
All 203 positive cases are modulus two. An explicit public Gaussian coset
sampler is implemented and its complete law checked, but 87 instances
expose the actual key and the other 116 erase the control bit with error
probability `1/2`. No tested candidate passes the agreed sampler,
secrecy and correctness gates; production Lean code was not changed.
See `scripts/check-gsw-public-rerandomization.py`,
`docs/GSWPublicRerandomizationExploration.json`, and the latest research entry.
These results reject the tested candidate and the stated parity-obstructed
tables, not all larger-table nonbinary or approximate positive simulators.
Exact enlarged-noise budget checks still pass at listed larger family
parameters; no compatible efficient nonbinary sampler has been constructed.
The full joint ordinary-LWE reduction remains missing. No new Lean input
changed, so the existing 9,257-job build and 1,017-declaration focused audit
continue to cover the same 481 Lean/config/dependency files.
The latest source-cancellation check derives a uniform L2 contraction for
the paired-anchor signed kernel: every nonconstant Fourier multiplier is
zero or a unit phase. Eight finite affine/quadratic scalar/vector cases
verify all 88,720 modes. This preserves cancellations but does not produce
an efficient bounded ordinary-LWE test.
An actual recursive-compiler/GSW observer example shows that clipping the
signed source score changes the real/uniform source gap from `3/512` to
`61/12288`. All 65,536 uniform and 32,768 real-key/source tapes are checked.
The real clipping bias is `101/12288`; the uniform bias is `7/768`.
This refutes lossless clipping as a general shortcut. It is not an attack
on the production family or a lower bound on its asymptotic clipping loss.
See `scripts/check-gsw-signed-source-cancellation.py`,
`docs/GSWSignedSourceCancellationExploration.json`, and the research log.
The L2 identity is a mathematical derivation with finite checks, not a new
Lean theorem. No Lean input changed; the existing 9,257-job build and
1,017-declaration audit still cover all 481 matching Lean/config inputs.
The completion audit rechecks correctness, security, the simulator
interface, reusable noise and efficiency. The full security requirement
is unfulfilled: `deletedReplacementAdvantage` is still unproved small,
the nonlinear simulator remains uninstantiated, and the alternative
compiler still requires its reusable error/discrepancy bound. The same
core blocker has persisted through three consecutive resumed goal turns.
The preceding 2026-10-18 continuation investigates the remaining nonunit
cubic controls. `GSWWeightedCubic` proves the algebraic top-bit capacity:
a D-coefficient cyclic image contains at most 2^D order-two patterns.
Multiplying a surviving weighted Boolean message into the top bit is
valid without dividing its quadratic coefficients. A derived agreement
argument with Sauer--Shelah still forces exponential weight for exact
signed noiseless-message simulation, even after low-level deletion. The
full agreement/asymptotic application is a mathematical derivation with
finite checks; 13 algebraic core results are formalized in Lean.
The previous sharper unit-weight agreement bound does not extend
unchanged: an explicit five-bit modulus-8 quadratic vector agrees with
all half-modulus-weight cubics on 17 keys, exceeding D=16. This example
and the weighted obstruction checks are in
`scripts/check-gsw-weighted-cubic-agreement.py` and
`docs/GSWWeightedCubicAgreementExploration.json`.
The obstruction does not bound cancellation in the full noisy public
ciphertext distribution or rule out a positive nonlinear simulator.
Those remain the relevant ordinary-LWE security targets.
The new module and all tests pass the 9,257-job build and focused
1,017-declaration axiom audit without warnings, errors or sorryAx.
All focused axioms are subsets of propext, Classical.choice and
Quot.sound. All 481 Lean/config/dependency files match the validated
mirror. Those partial results leave the full security theorem unfinished.
The preceding 2026-10-18 continuation proves the complete public-view
low-level cubic deletion hybrid in Lean. `RecursiveFeatureLowLevelHybrid`
materializes the intended zero-message controls, identifies them exactly
with a body-error translation, and bounds total variation for the full
public key and stored control table. Arbitrary randomized postprocessing,
including the actual adaptive IND-CPA observer, is covered.
For the current family, deleting genuine cubic messages at gadget levels
below `floor((parameter+1)/2)` has a proved negligible cost. The checked
closed-form majorant is
`4*n*(rows(n)*levels)*(3/4)^parameter`, where all factors outside the
geometric term are polynomial. The sharper derived expression
`C*(2^t-1)/(2E+1) + 2*C*t*2^(-R)`, with
`C=n*(n-1)*(n-2)`, remains a mathematical calculation; Lean uses the exact
finite column sum and the coarser polynomial majorant.
The new IND-CPA bound retains `deletedReplacementAdvantage`, the explicit
complete-view comparison between the surviving higher-weight controls
and the existing quadratic simulator. That term is unproved small. No
security hypothesis is added, and this is not the full security theorem.
The actual scheme and its same-secret refresh correctness are unchanged.
An exact paired affine-message simulation was also derived and tested,
but its weight is exponential. Exact signed quadratic simulation including
all unit-weight cubic coordinates has total weight at least
`2^(n+1)/(1+n+binomial(n,2))-1`. This lower bound does not automatically
apply after low-level deletion or to noisy-ciphertext-only approximation.
The finite checks are recorded in
`scripts/check-gsw-signed-quadratic-simulation.py` and
`docs/GSWSignedQuadraticSimulationExploration.json`.
The goal is active after resumption; the original ordinary-LWE-only
security objective remains unfinished. That continuation passed the 9,256-job package/test
build and focused 1,004-declaration axiom audit without warnings,
errors or sorryAx. All focused axioms are subsets of propext,
Classical.choice and Quot.sound. All 480 Lean/config/dependency files
match the validated mirror. The new module adds 26 audited theorems.
The 2026-10-18 user-requested rethink tests a new square-zero secret lift:
source modulus Q, ciphertext modulus Q^2, secret S=Q*x, and error Q*e+f.
It has an explicit public source embedding and full uniform-source columns,
including bodies; 279,600 small-instance output/inverse checks and all 24,480
self-coordinate control phase checks pass. Its controls target S_i, not
the secret bits needed for refresh. Generic plaintext-polynomial rescaling
cannot recover those bits or implement AND on the scaled bit encoding. A
tested public body rescaler amplifies every odd source error into a decoding flip, with
544 failures in 952 checks. The exact bit-control conversion and its reusable
error law are still missing. This is a mathematical/finite diagnostic, not
a new Lean security theorem. See `scripts/check-gsw-nilpotent-secret.py`,
`docs/GSWNilpotentSecretExploration.json`, and the latest research-log entry.
That square-zero experiment changed no Lean input.
The preceding goal status was **blocked** at the third resumed
completion audit on 2026-10-17; subsequent user requests resumed the work.
The same missing compatible construction and complete joint ordinary-LWE
argument persisted through the positive correlated-control masking result,
the retained/regenerated-key experiment, and that requirement audit.
Repeated same-secret correctness is proved for the recursive family; its
older security bound retains `familyControlReplacementAdvantage`; the new
truncated-view bound retains `deletedReplacementAdvantage`. The public
compiler's security theorem has no concrete instance with the required
reusable error law, and the new nonlinear simulator interface is likewise
uninstantiated. Strict polynomial-time implementation/reduction closure
also remains unproved. No live build or trial is pending. This is a
mathematical impasse, not an impossibility theorem; the full original
objective is preserved. That earlier audit covered 479 Lean/config/dependency
files, a 9,255-job build and 978 focused declarations; the updated validation
counts are given above. The 45 reference PDFs were unchanged in this continuation.
The completion audit is recorded in `docs/GSWSelfKeyResearch.txt`.
The preceding construction check tests retaining versus regenerating the full recursive public key after
the error-absorbing secret change. Across 64 families and 5,504 source keys,
none of the retained tables satisfies the normal column-noise bound under
the changed key; 10,954 of 22,016 selected public-encryption columns fail its
strict decoding interval. Regenerating the table restores all those tested
encryption columns, but always producing a valid narrow-noise binary-key
table cannot give the uniform full-table marginal required by the new
statistical endpoint. An explicit support-event calculation proves this
distinction mathematically; it is not an efficient attack or a new Lean
theorem. The experiment and derivation are recorded in
`scripts/try-gsw-regenerated-key-public-view.py` and
`docs/GSWRegeneratedPublicViewExploration.json`.
The remaining priorities are a joint nonlinear table/control simulator
whose uniform branch destroys key compatibility, or an explicit ordinary-LWE
reduction for the actual recursive plaintext game without this statistical
endpoint. Neither has been constructed. No Lean source changed in this
check, so the preceding build and focused audit remain applicable.
The preceding continuation adds `GSWCorrelatedMasking`: the full public-key TABLE MARGINAL being uniform
suffices for the existing statistical masking bound, even with arbitrarily
correlated finite controls and adaptive message choice. No efficient
conditional context sampler or control/table independence is needed; the
encryption selectors are fresh and independent of the public view.
The module also gives a direct ordinary-LWE game bound for a randomized,
possibly nonlinear public source simulator whose uniform-source table
marginal is uniform. The entire simulated public view need not be uniform
or arise from an invertible source map. This is a proved statistical
endpoint and finite reduction interface. No concrete simulator is yet
proved to match the actual correctly bootstrapping family and satisfy its
correctness/efficiency requirements, so the full security theorem remains
unfinished. Uniformity of mask rows alone, or computational pseudorandomness
of a table marginal alone, does not satisfy the joint mode-hiding obligation.
All eight new results pass the full 9,255-job package/test build and focused
978-declaration GSW audit without warnings, errors or sorryAx. The focused
axioms are subsets of propext, Classical.choice and Quot.sound. All 479
compared Lean/config/dependency files match the validated mirror.
The preceding third resumed completion audit marked the goal blocked on
2026-10-17. The known-bit and complete-source affine continuations made
concrete progress, but the same missing compatible construction and complete
ordinary-LWE security argument persisted into the final audit. No additional
concrete nonlinear simulator, private complete-view sampler or certified
helper is available to instantiate. This is a mathematical impasse, not an
impossibility theorem. The full original objective remains unfinished.
That audit checks the authoritative theorem interfaces and additional
primary sources. Hsieh--Jain--Lin's CRO record introduces a new circular
assumption; Composing Bridges requires a conditional full-view simulator and
retains circular security for the same-secret composability application.
Neither supplies the missing reduction in the checked interfaces. All 478
Lean/config/dependency files still match the validated mirror, so the existing
9,254-job build and focused 970-declaration audit remain applicable. No Lean
source changed during the audit. All 44 reference PDF records agree; the
index's stale aggregate count was corrected from 39 to 44. No PDF was added.
The subsequent user-requested rethink tests a mask/error-dependent latent
key. All 14,656 restricted cubic phases pass with odd source errors, and
fresh zero-encryption addition has the correct normal phase-error bound.
The bare controls reveal the output key on 1/4 of keys; publishing the raw
source leaves four candidates. Private fresh masking restores the restricted
fresh ciphertext law, but the public-only sampler produces real cubic
controls in BOTH source modes. Its retained parity projection already has
the same real/uniform law, so it gives no ordinary-LWE reduction advantage.
This is a finite diagnostic and mathematical derivation, not a new Lean
security theorem or full refresh sampler. The revised priority is a
public-only dual-mode game proof with a genuinely hiding uniform endpoint,
including the entire public key and control table. A private coupled
sampler and a specialized certified helper remain other unproved routes.
PVW08's author-hosted dual-mode/OT draft is saved in refs, bringing the
collection to 45 papers. Its LWE dual-mode variant has a relaxed bounded-call
guarantee and does not supply the GSW joint-view mode-hiding theorem. No Lean
source changed in this rethink; the existing build/audit still applies.
The preceding continuation tests arbitrary affine processing of the complete
source transcript. `RecursiveFeatureAffineSource` proves at least `1/16`
failure in approximating a top-weight genuine cubic control within a small
phase-error bound. The source key can have any dimension and be any fixed
function of the uniform binary output key. The source masks are uniform
and independent of those keys; source errors and affine-map coefficients
are independent of the output key and masks. Thus fixed key transport does
not rescue this affine template. This is a phase-simulation filter, not a
public attack or an impossibility theorem for the requested FHE.
An exact executable checks 192 same-key affine maps with 576 fixed-error
cases, 312 additional key-transport cases, and 55,296 complete source draws.
A zero-error diagnostic attains the `1/16` bound. Public mask rejection
escapes the uniform-mask premise, but the simple rejected-mask candidate
fails on `1/4` of keys when the source error is odd. The diagnostic has no
claimed fresh-ciphertext law. Nonlinear simulation, mask-dependent key
coupling and genuinely private key-correlated samplers remain unproved.
The full ordinary-LWE security reduction is still missing.
The seven new results pass the full 9,254-job package/test build and focused
970-declaration GSW axiom audit, with no warnings, errors or sorryAx. All
focused dependencies are subsets of propext, Classical.choice and Quot.sound.
All 478 compared Lean/config/dependency files match the validated mirror.
The preceding continuation tests a concrete conditioning reduction for the
already correct recursive-feature family. `RecursiveFeatureConditioning`
constructs an exact quadratic message when one cubic factor is known, and
connects it to the actual stored-control message. Covering all distinct-triple
messages this way leaves at most two unknown key bits. Lean proves that a
fixed independent guess matches a uniform key with probability at most
`4 / 2^n`; applying the existing source-entropy expression to at most two
remaining bits gives a loss term at least `1/4`. This is a lower bound on
that proof's upper-bound expression, not on any adversary's advantage.
Guessing just one bit for a single column does not supply the other correlated
cubic columns required by the complete-view observer. No such simulator has
been constructed. These statements filter this degree-reduction template;
they do not exclude every conditional or computational reduction. The new
conditioning module supplies seven checked results. Its initial verification
passed the 9,253-job package/test build and 963-declaration GSW axiom audit
without warnings, errors or sorryAx, with all 477 then-compared files matching
the mirror. The current expanded verification is recorded above.
The full security proof is unfinished.
The preceding 2026-10-16 rethink prioritizes the actual cubic-control plaintext game
of the already correct recursive-feature family. It also examines certified
refresh using LWE compute-and-compare obfuscation: publicly generating an
accepted input predicts the lock when the function and public data are
given, so the proposed direct use fails the required target-entropy gate.
Keeping independent public-sampler coins private also does not escape the
signed-source certificate attack when an adversary can rerun the same
sampler on the same covered input law. These are scoped mathematical
filters, not new Lean theorems or general impossibility results. WZ17 is
saved in refs, bringing the catalog to 44 papers. No new complete simulator,
sampler or public helper was supplied in that rethink; the goal was still
blocked at that time.
The latest constructive continuation tests operand-dependent
right-inverse factors: GH=CH=I and P=HC. All 14 public base builders succeed;
59 genuinely operand-dependent factors are produced, with exact modular
certificates and no global commutation requirement. The public compression
objective improves on all 215 optimized columns. Nevertheless, the new
method gives only 20/36 correct selected refresh outputs and three next
margins. Even on the 12 first refreshes, all inputs have the intended rounded
bit while four outputs are wrong. The public metric therefore supplies no
valid mixed-error bound. The trial and saved records are in
`scripts/try-gsw-operand-adaptive-dual.py` and
`GSWOperandAdaptiveDualExploration.json`. No Lean source changes this turn;
the full security theorem remains unfinished.
The preceding constructive continuation checks whether
globally commuting idempotent control factors repair the missing invariant.
`GSWCommutingProjection` proves a native q=16 counterexample: both controls
decode as one with noise at most one; their factors commute, are idempotent,
reconstruct the controls and stabilize them, yet the mixed product and NAND
decode incorrectly. The factors are noncanonical and not short, so this
refutes the algebraic identities alone as an error invariant. It is not a
general impossibility theorem or a securely sampled construction.
A public spectral algorithm additionally lists at most the factor width
in joint binary patterns. Correctness for one explicitly constructed
public-list-dependent decision trie would force the key into that list.
The exact correctness premise is stronger than correctness only on the
current refresh computations. This mathematical filter is not yet a Lean
security theorem. An executable checks 24 families, 504 exhaustive pattern
products and three native witnesses at moduli 16,256,65536. See the final
research-log entry and `GSWCommutingProjectionExploration.json`. A compatible
efficient sampler and repeatable mixed-error law are still missing.
The new module's 15 results pass the full 9,252-job package/test build. The
focused GSW audit now checks 956 declarations, with only propext,
Classical.choice and Quot.sound and no sorryAx, warning or error. All 476
compared Lean/config/dependency files match the validated mirror. These
checks establish the scoped counterexample, not the requested full theorem.
The subsequent 2026-10-15 rethink checks matrix-valued controls and reusable
garbling. A common-annihilator matrix ansatz removes quadratic phases but
makes every product of its control perturbations zero. This is a scoped
algebraic filter, not a general impossibility theorem. The newly downloaded
GKP13 construction needs private input encoding for circuit privacy;
Applebaum17's reusable-encoding definition is static and retains private
encoder randomness. Neither supplies the required public adaptive refresh
token. A token returning fresh encryption with all its randomness known to
the evaluator would reveal the refreshed bit by comparison. Joint control
and decomposition design on reachable states remains the first research
priority, with no new concrete sampler or complete proof found. These new
derivations are not Lean theorems. The reference catalog now has 43 papers.
The preceding constructive continuation tests body-adaptive public control factors.
`GSWBodyAdaptiveProjection` proves single-control span stability, the actual
error eigenrelation and repeated-action law, and the remaining cross-error
and gadget-commutator identities. Eight new results pass the full 9,251-job
build and 941-declaration axiom audit. All 56 independent public factor
builders succeed in 20 finite cases, but their 120 refresh calls give only
84 correct selected outputs and 18 conservative next-NAND/refresh margins.
A stronger joint builder also enforces pairwise agreement on the gadget:
eight cases give 39/48 correct selected outputs, versus 35/48 for matched
independent repairs, but only seven next margins. Cross errors are equal
under this constraint; they remain unbounded, and full operators need not
commute. No secure reusable parameter family results. The newly saved
HJLM26 formalization paper explicitly uses independent keys at each level
in its leveled GSW theorem, so it does not supply the requested same-key
reduction. See the final research-log entry and
`GSWBodyAdaptiveProjectionExploration.json`, `GSWJointProjectionExploration.json`.
The preceding continuation makes the control/decomposition proposal concrete.
`GSWRedundantDigits` proves that any fixed public reconstructed factor
preserves the quadratic four-corner coefficient of constant affine controls,
including an actual initial-gadget column. Six new Lean results pass the
full 9,250-job build and 933-declaration axiom audit. A public signed minimax
digit rule reconstructs every tested ciphertext with digits in `{-1,0,1}`.
It improves selected correctness to 236/336 in the previous small refresh
cases, but only 16 calls meet the conservative next-NAND/refresh margin.
At dimension 64, sampled native products give 126/256 correct outputs with
zero fresh noise and 132/256 with noise radius one. A mathematical coupling
argument and exact finite quarter-convolution counts bound product
correctness at `q=65536,n=64,E=1` by 0.542312. This distributional bound is
not yet a Lean theorem. These results leave body-adaptive joint digit/control
design, private full-view simulation and dense body-dependent compilers
unresolved; no complete secure sampler results. See the final research-log
entry and `GSWRedundantDigitExploration.json`,
`GSWSignedDigitScalingExploration.json`, `GSWSignedQuarterLawExploration.json`.
The preceding rethink checks linear error-invariant proposals. For the current
binary gadget, the first CMux can pass every control error through unchanged.
Digit factors over all native ciphertexts include every matrix unit, so a
universally stable additive error space must be a coordinatewise ideal.
Proper ideals at a power-of-two modulus make native binary-key controls exact
modulo two. A public common-eigenspace algorithm then lists at most `n+1`
compatible binary keys. The executable checks 1,008 control families against
exhaustive key enumeration, plus gadget, CMux and finite invariant cases.
These general arguments are mathematical derivations and finite checks,
not new Lean security theorems. They exclude these particular invariant
proposals, while leaving joint control/decomposition design on restricted
reachable states unresolved. See `GSWDigitInvariantExploration.json` and the
final research-log entry for the revised priorities and their first gates.
The latest continuation tests public midpoint corrections with correlated
control errors. `GSWCorrelatedMidpoint` checks their signed-product residual
and an explicit native-gadget counterexample: both controls decode as zero
with noise at most `q/8`, but their product and NAND decode incorrectly.
Fifty-six fixed finite cases give 168 correct selected outputs in 336 refresh
calls, with failures even at zero source noise. An independent executable
checks 4,096 native product identities and 17 exact quarter-convolution laws.
The research log derives a scoped product-error distribution and a bounded
fresh-noise extension; these distributional bounds are not yet Lean theorems.
This particular correlated error law does not repair native evaluation.
Transcript-dependent dense corrections and private full-view simulation
remain unresolved. See `GSWCorrelatedMidpointExploration.json`,
`GSWMidpointProductLawExploration.json` and the latest research-log entry.
The latest rethink adds `GSWPairLocalCompiler`. A public affine correction
can fit three binary patterns of a quadratic target exactly. Lean checks that
construction and proves, using Sauer--Shelah, that sufficiently accurate
corrections supported on each target pair leave at most `n+1` compatible keys,
even when their coefficients depend on the full public transcript. An
executable 2SAT enumerator cross-checks 198 small constraint systems. In 32
fixed source trials, the correction succeeds in 14 nonzero-error cases;
all their 84 same-key refresh calls decode correctly, but public enumeration
and an independent verification sample recover the key in all 14 cases.
The finite LWE distinguisher and its ordinary-to-binary source obligations
are detailed in the research log; they are not a complete Lean computational
reduction. This closes the proposed pair-supported public repair under the
stated margin and source conditions, while leaving dense corrections, private
full-view simulation and direct native-control reductions unresolved. See
`GSWPairLocalCompilerExploration.json` and the latest research-log entry.
The latest source-simulation trial adds `GSWRotatedTrapdoorSource`. Rotating
the private gadget by an ordinary LWE block supplies the previously unavailable
gadget-source body. Lean checks the source embedding, its amplified errors,
the exact private certificate and elimination of the private correction into
`Q*H⁻ᵀ*y_H`. It also proves that every nonzero inverse error reaches a
half-modulus error at some binary-gadget level, and that fresh bounded noise
cannot remove that obstruction. The canonical rotated construction therefore
fails the native control invariant on the tested nonzero-error sources.
Sixteen diagnostic cases check 2,208 certificates and 96 refresh calls.
Zero-error cases restore correctness but do not meet the required LWE source
hardness premise. No complete secure correct construction results. The newly
downloaded PS16 paper supplies encrypted commitment-randomness machinery for
leveled multi-key evaluation; its unbounded bootstrapping still uses circular
keys. See `GSWRotatedTrapdoorSourceExploration.json` and the latest research log.
The preceding 2026-10-10 rethink adds `GSWPublicPreimageBarrier`. Lean checks
a public signed-source transformation, trace extraction for dense one-sided
and two-sided certificates, modular residual bounds, and complete binary-key
recovery from useful short two-sided certificates, even with free diagonals.
The research log derives a finite LWE distinguisher using parity randomization
and an independent verification sample; that distributional/computational
reduction is a mathematical argument, not yet a complete Lean theorem.
Under its matching source-hardness, gadget-weight and noise-margin conditions,
an efficient public builder with the proposed useful shortness and success
guarantees would contradict the source assumption. This supersedes the earlier
priority of finding that builder. It does not exclude arbitrary transcript
compilers, private witnesses, or all bootstrappable GSW constructions. See
`GSWPublicPreimageBarrierExploration.json` and the latest research-log entry.
The 2026-10-10 two-sided trial adds `GSWTwoSidedCompiler`: two same-secret
source batches give corrections whose linear error terms cancel exactly.
Lean checks the residual `e1^T D e2`, the complete native control-noise law,
and the complete stored adaptive game bound, with ordinary-LWE source losses
explicit. A second checked variant absorbs arbitrary diagonal coefficients
into public affine corrections for binary secrets. Shortness is required of
`D`, rather than of a potentially large contracted mask correction.
Dense public LLL/Babai trials record 18 attempts, eight explicit failures,
2,376 certificates and 60 same-key refresh calls. All completed baseline toy
sources permit public linear-preimage key recovery. Increasing the noise on
one fixed source geometry loses all full output decoding margins. There is
still no useful asymptotic public-builder norm/failure guarantee or secure
reusable parameter family. See `GSWTwoSidedCompilerExploration.json` and the
final research-log entry. The earlier reconsideration also narrows
the private route to simulation of its published marginal: flooding away all
shared residuals instead leaves the conventional native GSW control law and
its unresolved joint-security obligation. See the final research-log entry.
The latest completion audit remains blocked at the full joint ordinary-LWE
security argument. Rechecking MP12 and the general leakage theorem did not
provide the missing private-trapdoor source simulation. The newly downloaded
LH23 randomized-encoding KDM-IBE paper decrypts an encoding and then applies
an additional decoder; it supplies no conversion to native GSW controls or
same-secret refresh theorem. Its claim is not adopted as a security premise.
The final research-log entry records the exact unmet requirements. Passing
conditional Lean theorems and finite correctness trials do not complete them.
The follow-up private gadget-trapdoor trial supplies efficient, polynomially
bounded quadratic preimages while keeping the trapdoor and witnesses private.
`GSWPrivateTrapdoor` checks the exact certificate, kernel randomization and
actual shared residual, together with the programmed-source body identity.
Four fixed finite cases check 1,232 certificates and 48 same-key refresh calls:
all selected bits and full output decoding margins pass; 38 calls meet the
conservative next-NAND-and-rounding margin. These toy correctness results do
not establish security. The public-compiler reduction does not provide a
simulator for private trapdoor corrections at an ordinary-LWE challenge matrix;
near-uniformity of that matrix marginal alone does not prove the complete-view
claim. Keeping the witnesses private also means that public-witness recovery
tests do not automatically attack this candidate. See
`GSWPrivateTrapdoorExploration.json` and the final research-log entry.
The earlier transcript trials add `GSWTranscriptCompiler`: arbitrary public corrections
may use the complete retained LWE block, including its bodies. Its complete
stored adaptive plaintext game has a checked finite ordinary-LWE bound, with
the binary-source entropy/noise losses explicit. Native control noise and
same-key refresh follow conditionally from the actual sampled discrepancy;
a useful efficient compiler with negligible joint failure is still missing.
Dense LLL/Babai trials check 3,904 off-diagonal control targets and 84 native
refresh calls. Selected-bit decoding sometimes succeeds, but most outputs
fail the conservative bound for another NAND and refresh; most low-noise toy
sources also permit public linear-preimage key recovery. These are diagnostics,
not a secure parameter family or a negligible-failure theorem.
`GSWQuadraticAuxConversion` checks conversion using public matrix digits and
an explicit auxiliary table, with the original decryption secret and an exact
weighted error sum. Its auxiliary table's joint ordinary-LWE security is
unproved. Simple zero-sum control errors fail in the actual CMux accumulator.
`GSWShiftedSourceDisclosure` checks key recovery for the attempted same-secret
honest-zero source at two publicly gadget-shifted matrices. This is a boundary
on that specialization, not an attack on shifted preimage sampling or a general
impossibility result. Direct plaintext-game source embedding remains unresolved.
The detailed trials and their scope are recorded at the end of
`GSWSelfKeyResearch.txt` and in `GSWTranscriptRoutesExploration.json`.

The checked bound in
[`family_oneTime_abs_signedAdvantage_le`](../FormalProof4FHE/LWE/RecursiveFeatureControlPolynomial.lean)
still contains `familyControlReplacementAdvantage`, with no negligible bound.
This term measures replacement of the real distinct-triple cubic controls in
the complete correlated public view. Correctness and exact polynomial fair-bit
sampling are proved; neither establishes this computational replacement.
The direct ordinary-GSW route now has exact stored real/mixed endpoint and
public bit-flip transports, with all real controls retained. It remains blocked
at a compatible public ordinary-LWE challenge embedding and computational bound.
The resumed KDM-first redesign has a checked **single-anchor-bit** candidate
(`KDMStarGSW`): its complete public key and one GSW self-key control reduce
together to ordinary uniform-secret LWE, and its public-encryption game has
an explicit masking bound. Its key is `(b,u)`; decryption still requires `u`,
and controls for the unknown coordinates/bits of `u` remain unproved. This is
not a completed bootstrapper or full-key circular-security theorem.
The follow-up `KDMStarConversion` rules out universal ciphertext-only
phase-preserving conversion from the existing quadratic-KDM format, including
a quantitative small-discrepancy variant. It leaves converters using
key-dependent public data or distribution-specific correctness unresolved.
The resumed KDM-first attempt is blocked at that same full-key joint
ordinary-LWE reduction after the auxiliary-interface audit. Completing it
requires a new compatible construction or proof; green Lean checks below
do not discharge this mathematical obligation.
The subsequent rethink adds `GSWQuadraticPreimage`, a correlated sampler
interface with a checked ordinary-LWE source transformation. Trying the three
remaining routes adds `GSWQuadraticPreimageBinary`: the complete transformed
small-secret view now reduces to ordinary uniform-secret LWE through the
existing weak-secret theorem, with explicit entropy and noise-absorption
losses. The alternating coefficient certificate and actual l1 residual bound
are also checked. An implemented LLL/Babai builder finds exact preimages in
eight finite instances, but no useful asymptotic norm/failure guarantee is
proved. The follow-up `GSWQuadraticPreimageGSW` implements the complete native
stored key sampler, derives its actual shared control noise, and bounds its
adaptive plaintext game by ordinary LWE and explicit losses.
`GSWQuadraticPreimageParameters` proves that ANY fixed polynomial l1 bound
admits eventual entropy, public-encryption, NAND/refresh and output-decoding
margins under one unchanged binary secret. This establishes conditional
parameter compatibility, not a builder satisfying that bound. Useful public
shortness/certificate-failure guarantees, an executable efficient builder and
full asymptotic implementation/reduction accounting remain unproved.
The binary native sampler now replaces diagonal products `s_i^2=s_i`
by affine shifts: only off-diagonal mask targets need quadratic preimages.
A row-by-row prefix-lattice implementation passes 5,523 exact checks in
21 finite cases. `GSWQuadraticPreimageRowSupport` proves that a supported
row, or a shared-prefix difference, exposes linear preimages even for the
remaining off-diagonal targets, with checked decoding and uniform verification
bounds. Target-dependent prefixes avoid that structural test, but all wider
toy matrices still permit independent linear-preimage key recovery; the square
examples have large residual bounds. No useful asymptotic builder guarantee
follows from these diagnostics.
A subsequent two-row builder trial checks 824 targets at power-of-two
moduli. `GSWQuadraticPreimageTwoRows` proves a broader boundary: a
certificate supported on its target pair exposes two linear projections
whose weights sum to the target. Under the checked margin, each pair reveals
an endpoint, and collecting every pair reduces the whole key to two public
candidates. An independent uniform verification body passes their union test
with probability at most `2*(2E+1)/q`, even after an arbitrary earlier view.
The existing reusable-refresh budget already implies this attack margin for
polynomial row norms. Four wider toy cases meet the decoding conditions; the
square cases have large norms or recorded elimination failures. This rules out
that short target-pair-supported shortcut, not general dense builders.
The independent ePrint 2015/466 candidate is now downloaded and audited.
`GSWUnitSumShift` checks its unit-sum row identity, but different row hints
produce different shifted secrets. A single fixed shift absorbs every row
for all unit-sum masks only when those hints agree. A conditional zero-noise
example has exactly uniform individual bodies and a correlated joint view.
This exposes the missing joint-view argument; it is not an asymptotic attack
on the paper. Its displayed construction is depth-L leveled BGV and does not
provide a verified repeatable GSW replacement. The efficient dense builder
or another compatible complete ordinary-LWE reduction remains missing.
The easy toy instances permit direct key recovery. The direct-game
lossy endpoint and natural star-format switching attempts fail their specific
tests; this does not exclude other constructions in those architectures.
See the completion audit and subsequent mixed-endpoint result at the end of
[`GSWSelfKeyResearch.txt`](GSWSelfKeyResearch.txt). This is a limitation of the
current proof, not an impossibility claim about the requested construction.

Current scalar BGV security boundary: the generic affine compiler does not
instantiate the implementation's joint automorphism-key directory. Fixed-mask
CMAS remains open. See [the unified manuscript audit](UnifiedBinaryNTTBGV.md)
for checked additions and qualifications to older architecture summaries.

| Result | Lean declaration | Status |
|---|---|---|
| Correlated native-format quadratic-control source transformation and derived small-secret source | `GSWQuadraticPreimage.tapeEquiv`, `phase_real`, `quadratic_eq_of_certificate`, `residual_abs_le_l1`, `GSWQuadraticPreimageBinary.advantage_le_ordinaryLWE` | The full-tape public shear has an exact uniform endpoint. Its phase is `linear(s)+offset+s^T B A^T s+e0+s^T B e`; a division-free alternating certificate and the actual integer l1 error bound are checked. The block-binary variant reduces the entire correlated view to ordinary uniform-secret LWE with explicit weak-secret entropy/noise losses, rather than assuming binary LWE. The implemented lattice heuristic passes 1,714 exact target/certificate checks across eight toy matrices. No negligible builder-failure estimate or useful asymptotic norm bound is proved. The easy toy matrices also admit linear-preimage key recovery; increasing the modulus must respect the weak-secret entropy requirement. |
| Native stored correlated-control sampler, adaptive plaintext game, and polynomial-bound noise compatibility | `GSWQuadraticPreimageGSW.control_noise`, `keygen_public_eq`, `stored_game_abs_advantage_le`, `GSWQuadraticPreimageParameters.eventually_budget`, `noiseBound_refreshedNand`, `decode_refreshedNand` | For binary secrets, diagonal mask products use affine shifts with zero quadratic targets. The modified same-key sampler eagerly materializes the public key and a full native GSW control for EVERY original secret coordinate. The actual stored adaptive challenge game is bounded by ordinary-LWE reduction terms plus explicit weak-secret and leftover-hash losses, for any public builder. Public ciphertexts and controls share the native `(1,-s)` decryption vector. For any fixed polynomial l1 bound, the existing ordinary-source modulus/dimension admits eventual rounding and output margins and a reusable NAND/refresh noise invariant. This is a finite computational bound and conditional correctness/parameter theorem, not a secure efficient FHE instantiation: polynomial builder shortness, negligible certificate/failure estimates, executable efficient sampling, and asymptotic reduction/runtime accounting remain open. No circular/KDM/binary-LWE hardness premise is introduced. It does not prove security of the stock independent-control law. |
| Row-supported quadratic-builder attack boundary | `GSWQuadraticPreimageRowSupport.linear_preimage_of_shared_prefix_offDiagonal`, `projection_real`, `recover_real`, `uniform_verification_acceptance_le` | Row-supported certificates and target-independent shared prefixes expose ordinary linear preimages, including for off-diagonal targets still needed by the binary sampler. Short projected error permits exact bit recovery; a uniform independent verification body passes with probability at most `(2E+1)/q`. The rowwise diagnostic checks 5,523 targets across three variants and seven matrices. Target-dependent prefixes avoid this structural hypothesis but have no secure shortness/failure guarantee; the wider toy sources remain independently recoverable. The theorems are conditional algebraic/decoding bounds, not a general dense-builder impossibility or a full asymptotic attack reduction. |
| Two-target-row and proportional-row quadratic-builder boundary | `GSWQuadraticPreimageTwoRows.linear_preimage_of_proportional_rows`, `allPairs_two_completions`, `uniformVerification_le`, `projected_error_le_keyBound`, `compatible_budget_pair_margin` | A certificate supported on its target pair reveals at least one endpoint under a strict four-noise-bound separation margin, for arbitrary alternating coefficients and even moduli. Collecting every pair reduces the secret to two public candidates. Their union verification test accepts a uniform fresh body with probability at most `2*(2E+1)/q`, retaining arbitrary earlier correlations. The same polynomial norm and reusable-refresh budget imply the attack margin. Dense matrices whose rows are scalar multiples of a target row also expose a full-weight linear preimage. The implemented two-row lattice method checks 824 targets on six power-of-two-modulus matrices; four wider cases reveal all but at most one bit, while square cases have large norms or 28 explicit elimination failures. General dense builders, probabilistic failure estimates and full asymptotic attack accounting remain outside this boundary. |
| Unit-sum mask secret shifts and joint-view audit | `GSWUnitSumShift.row_identity`, `common_shift_iff`, `common_shift_requires_equal_hints`, `conditionalJoint_fst_uniform`, `conditionalJoint_snd_uniform`, `conditionalJoint_equal_probability`, `uniform_equal_probability` | The row absorption identity is valid. A fixed shifted secret absorbs a whole batch on all unit-sum masks only when its hints agree. A two-coordinate conditional example has exactly uniform row marginals, while its joint body equality event has probability one versus `1/q` for independent uniform bodies. This disproves a marginal-to-joint-uniformity inference, not the paper’s full asymptotic security claim. The downloaded seven-page ePrint 2015/466 manuscript supplies depth-L BGV and row-specific secret shifts; no complete same-key repeatable GSW theorem is adopted from it. |
| KDM-first bit-specific GSW public key and one anchor control | `KDMStarGSW.advantage_eq_ordinaryLWE`, `published_advantage_eq_ordinaryLWE`, `public_game_abs_advantage_le`, `control_noise`, `keygen_public_eq`, `readStoredView_storeView` | New sampler under the one original key `(b,u)` uses features `(1,b,u_j,b*u_j)`. An explicit complete-tape bijection gives a joint ordinary uniform-secret LWE reduction, with no assumed binary-LWE/KDM/circular source. The public IND-CPA game, including adaptive message choice and the complete anchor control, is bounded by one ordinary-LWE advantage plus the explicit leftover-hash masking loss. Controls have exactly their sampled scalar error, public encryption and GSW multiplication share the same format, and public coefficients are eagerly stored. Only `b` is covered as a self-key control; decryption still needs unknown `u`. Joint controls for all of `u`, transitions between bit-specific formats, reusable refresh, concrete asymptotic parameters and formal PPT costs remain open. |
| Quadratic-KDM to single-anchor GSW conversion boundary | `KDMStarConversion.phase_affine`, `phase_dropQuadratic`, `canonical_is_fresh`, `no_exact_public_converter`, `exists_bad_conversion_corner` | Implemented. For fixed anchor, every target phase is affine in the unknown vector. Dropping the quadratic matrix leaves its entire quadratic phase contribution. One honest zero-error source ciphertext, with the same public coefficients on four binary secret corners, excludes any ciphertext-only converter preserving every phase. If `4*B` is below the centered gadget-weight magnitude, at least one corner has discrepancy above `B`. This is a universal phase-interface boundary, not an average-case attack, a global FHE impossibility result, or a bound on the occurrence probability of the witness coins. Auxiliary key-dependent public views, negligible exceptional inputs and redesigned decoders/samplers remain outside the theorem. |
| Operational public-key replacement equals the stored mixed sampler; public bit flips transport both stored endpoints | `GSWMixedStoredView.mixedInputEquiv`, `fixedIdeal_mixed_evalDist`, `operationalUniform_mixed_evalDist`, `readView_storeTranscript`, `storedFlip_fixedReal_evalDist`, `storedFlip_fixedIdeal_evalDist` | Explicit input splitting proves the whole mixed endpoint equals the actual public-key-only replacement, with every real control and its error retained. A public reader recovers every coefficient, and `storedFlip` uses only the chosen mask and published data. Both endpoints retarget exactly under the stated scalar-negation symmetry for IID errors. These maps start from real quadratic controls; they neither construct them from ordinary LWE nor bound the operational replacement advantage. No hardness premise or noise replacement is added. |
| Actual stored ordinary-GSW keygen and encryption observer equal the normalized quadratic experiment | `GSWStoredSecurityView.materialFromDraws_eq_normalizedKey`, `keygen_realView_evalDist`, `operationalView_normalized_evalDist`, `uniformView_normalized_evalDist`, `operationalGame_normalized_evalDist`, `keyReplacementAdvantage_normalized` | An explicit mask-index bijection and private-coin normalization preserve the entire keygen law, including the retained binary secret, all errors and all materialized controls. Both public-view replacement endpoints and the actual encryptInputs challenge game transport exactly. The operational replacement advantage equals its normalized quadratic version; its negligibility is neither assumed nor proved. The ideal endpoint is `GSWMasking.uniformView normalizedView`; its mixed-sampler and public stored-map transports are now checked in `GSWMixedStoredView`. The ordinary-LWE challenge embedding remains required. |
| Public bit-flip transport of real quadratic GSW controls with uniform public-key bodies | `GSWMixedRandomization.transformTranscript_mixed`, `transformTranscript_mixedView_evalDist`, `jointSignal_control`, `jointMixed_randomization_evalDist` | The public transformation preserves the mixed normalized endpoint exactly, including all masks and retained real self-key columns, under sign-invariance of the complete error tape. Scalar symmetry suffices for IID errors. The layout includes ordinary zero-hint public-key rows followed by every actual weighted GSW self-key phase. This supports the public-key-only replacement route; it neither simulates controls from ordinary LWE nor proves that replacement secure. Operational stored-key transport is now checked in `GSWMixedStoredView`; the computational reduction remains unproved. |
| Exact fair-bit implementation of the complete recursive-feature key sampler | `RecursiveFeatureBitSampling.drawsSampler_evalDist`, `keygen_evalDist`, `coinBound_keygen`, `coinBudgetPolynomial_eval` | The binary secret, all masks and all scalar errors use only primitive fair-bit queries with a polynomial worst-case query budget. The complete completed keygen law equals the canonical security family exactly, including its retained secret and all public/control correlations. This discharges the key sampler's randomness-query requirement; deterministic bit-operation costs, encryption/evaluation costs, PPT reduction closure and cubic-control security remain unproved. |
| Probability-one correctness of the actual same-key recursive-feature FHE experiment | `RecursiveFeatureFHECorrectness.keygen_noiseBounds`, `encryptInputs_noiseBounds`, `familyCorrectExp_eq_scheme`, `family_correctExp_probability_one`, `eventually_family_correctExp_probability_one` | For every sufficiently large parameter, the actual complete key sampler and public encryption followed by the public shared NAND evaluator decrypt any selected output correctly with probability one. The same parameter works for every finite program, independent of depth or size. Generated control/input noise bounds are derived from scalar sampler support. This closes the family-level sampled correctness composition; cubic-control security, strict polynomial-time implementation/reduction classes and ordinary Gaussian source transfer remain unfinished. |
| Ordinary-LWE bound for the quadratic part of the complete stored GSW view | `RecursiveFeatureControlHybrid.quadratic_keyView_evalDist`, `blockBits_uniform_evalDist`, `quadratic_game_abs_advantage_le`, `RecursiveFeatureControlPolynomial.stored_control_non_cubic_eq`, `family_oneTime_abs_signedAdvantage_le`, `family_implementationLoss_negligible` | The concrete comparison table preserves constant-feature, linear-feature and repeated-index messages exactly, with identical masks/errors, and zeroes only distinct-triple cubic messages. Its complete stored-view experiment reduces to explicit ordinary uniform-secret LWE terms. The actual IND-CPA bound additionally retains the unbounded real-to-quadratic control replacement advantage; implementation and masking losses are negligible for the concrete family. This does not close security of the cubic controls or complete the requested FHE proof. |
| Robust quadratic-simulation boundary for cubic GSW controls | `RecursiveFeatureCubicApproximation.bad_key_probability`, `bounded_ciphertext_coupling_bad_count`, `control_discrepancy_eq`, `eventually_top_weight_gap`, `eventually_quadratic_approximation_failure` | For the top gadget weight, any fixed quadratic approximation differs by more than twice the fresh phase-error bound on at least one eighth of uniform binary keys, eventually in the existing parameter family. This rules out the proposed quadratic-message compiler plus bounded phase-error absorption with the hidden key fixed. It is not a public distinguisher, an IND-CPA lower bound, or an impossibility theorem for other ordinary-LWE reductions. |
| Complete same-key recursive-feature IND-CPA experiment | `RecursiveFeatureSecurityView.controls_view`, `controls_phase`, `keygen_public_evalDist`, `oneTime_game_evalDist`, `oneTime_abs_signedAdvantage_le`, `RecursiveFeatureSecurityParameters.family_masking_negligible`, `scalarErrorCountPolynomial_eval` | The actual stored public key and all original-bit controls are jointly generated under one sampled binary secret. Standard one-time IND-CPA is bounded by the explicit full-view public-table replacement advantage plus a negligible statistical masking loss. The replacement preserves the actual control marginal, and the scalar error count is polynomial. The computational replacement advantage remains unbounded: no ordinary-LWE reduction or completed FHE security theorem is claimed. |
| Unified Binary-NTT BGV random masks and discrepancies | `UnifiedBGV.randomMaskMap_real`, `randomMaskMap_uniform`, `alignedTransition_phase`, `aligned_charge`, `transition_charge`, `pathDiscrepancy_telescope`, `physicalDiscrepancy_witness`, `normalizedDiscrepancy_witness`, `skewOperator_unique`, `identityOutput_support` | Proved joint random-mask synthesis, aligned transition phases, group charge/path identities, corrected physical versus normalized HolCMAS coordinates, and uniqueness of free permutation operators. The support lemma explicitly assumes charge reachability; the full circuit lower-bound theorem and fixed-mask CMAS reduction are not claimed. The audit records the directed-graph alignment counterexample, conditional covariance requirement, and cover-entry disclosure obligations. |
| One-secret recursive-feature GSW refresh and shared circuits | `RecursiveFeatureBootstrap.noiseBound_bootstrap`, `noiseBound_freshOriginal`, `noiseBound_refreshedNand`, `RecursiveFeatureBootstrapParameters.eventually_budget`, `publicEncryptionBound_le_outputBound`, `eventually_refreshedNand_correct`, `RecursiveFeatureCircuit.noiseBound_evaluateWires`, `decode_evaluate` | Correctness is implemented with stored original-bit controls, public product-feature controls, unchanged secret and ciphertext format, polynomial-sized lookup, compatible fresh-encryption parameters, and an invariant on every shared wire. Both refresh margins hold eventually. Security of the complete original-bit control/public-key view still needs an ordinary-LWE reduction for its cubic gadget-feature messages; strict polynomial-time implementations and reduction classes are not yet proved. No circular/KDM hardness premise is adopted as a completed security result. |
| Hidden-bit LWE advantage equals real/uniform distance | `FormalProof4FHE.LWE.advantage_eq_boolDistAdvantage` | Implemented |
| Executable negacyclic carrier is exactly `ZMod q[X]/(X^N+1)` and multiplication agrees | `FormalProof4FHE.RLWE.quotientOf_bijective`, `quotientEquiv`, `quotientOf_mul` | Implemented for positive `N` and nontrivial `ZMod q`; surjectivity uses monic polynomial remainder |
| Finite decisional RLWE game and exact rank-one module-LWE specialization | `FormalProof4FHE.RLWE.problem_eq_batchProblem`, `uniformSecretProblem_eq_moduleProblem_one`, `uniformAdvantage_eq_moduleRankOne` | Implemented; no reduction loss |
| Binary-NTT/QH-RLWE security-reduction core (ePrint 2026/1730) | `BinaryNTTSecurity.forwardSecret_quadratic`, `inverseTransformSecret_idempotent`, `smallSecretTransform_real_hint`, `shiftQuadraticHintView_real_hint`, `correctedTheorem5_advantage_le`, `correctedTheorem19_sameSample_hardAgainst`, `binaryVectorXor_uniform_evalDist`, `CorrectedSearchToDecisionCertificate` | The ring algebra for Theorems 5, 10, 15, and the corrected same-sample Theorem 19 is implemented, together with exact uniform transports, the Binary-NTT XOR secret law, adjacent-hybrid averaging, and quarter-loss arithmetic. Formal audit proves that Theorem 5's unit multiplier forces `u'-2s'` to be a unit, contradicting its claimed unconditioned QH law. The repaired theorem pays `2*delta`, where `delta=1-(1-1/q)^N <= N/q`; hence it recovers the asymptotic implication when `N/q` is negligible, not merely from `q>2N`. Theorem 19 is repaired with equal sample counts and zero loss. The corrected Theorem 20 interface requires the previously unstated automorphism-invariant error law. Concrete NTT square-root sampling, endpoint conditioning-distance instantiation, executable error invariance, and full query/runtime composition remain. |
| Regular-QH repair eliminating the `N/q` defect | `BinaryNTTSecurity.Regular.hint_gap`, `discriminantRoot_isUnit`, `forwardCoinsMap_uniform_evalDist`, `forwardRealPublicMap_uniform_evalDist`, `forwardRandomPublicMap_uniform_evalDist`, `normalizedSignedRootSampler_uniform_evalDist`, `inverseBatchMap_uniform_evalDist`, `smallSecretTransform_preserves_regular`, `theorem5_regular_hardAgainst`, `theorem10_regular_hardAgainst`, `theorem19_regular_sameSample_hardAgainst` | Implemented as a modified assumption family. Sample a unit gap `d` and publish `u=2s+d`, `v=s²-us`. The quadratic equation used by low-depth bootstrapping is unchanged, while the bad discriminant set is absent. For every idempotent Binary-NTT secret, the complete forward coin/mask maps and random-body map are explicit bijections, giving a zero-loss forward reduction. Every regular discriminant square root is a unit. Given any deterministic certified coordinate root routine, independently sampled signs produce exactly the uniform Binary-NTT normalized secret law, and the complete reverse affine batch map preserves uniformity. Error-to-small-secret conversion multiplies the old gap by the negative unit anchor, and additive secret randomization preserves it exactly. Concrete backends still need to instantiate the deterministic finite-field root routine and product-unit sampler. |
| Concrete Binary-NTT root and product-unit backend | `RootBackend.exhaustiveSquareRoot`, `exhaustiveSquareRoot_sq_of_isSquare`, `exhaustiveCoordinateSquareRoot`, `zmodCoordinateSquareRoot`, `coordinateUnitsEquiv`, `coordinateUnitSampler_uniform_evalDist`, `exhaustive_normalizedSignedRootSampler_uniform_evalDist` | Implemented. Finite exhaustive search gives a deterministic certified root for every square, including `ZMod q`; independent signs then give the exact uniform Binary-NTT normalized-secret law. Functions of independently uniform coordinate units are exactly uniform units of the product ring. This closes the deferred root and unit-sampling interfaces. Exhaustive search is a specification backend; Tonelli--Shanks remains only a production optimization. This result does not reduce Binary-NTT RLWE to conventional RLWE. |
| Binary-NTT automorphism KDM for one transposition | `AutomorphismTransposition.weightedTransposition_decomposition`, `no_diagonal_translation`, `xorView_splitChannel_evalDist`, `insertionGap_eq_mean_sub_correlation`, `insertedCorrelation_eq_two_parities`, `splitParityHiding_advantage_eq_sq_div_two`, `transposition_gap_le` | Implemented for the complete finite transposition core. The exact split-coordinate decomposition and diagonal-mask obstruction are checked. The concrete common-secret channel is equivariant under public Binary-NTT XOR and the uniform endpoint is preserved exactly. The doubled-row product-sign reduction has advantage exactly `rho²/2`, closing parity hiding from ordinary Binary-NTT RLWE. One-bit insertion and the second-bit Walsh decomposition give the quantitative two-coordinate bound `3*epsilon+4*delta`, with `delta <= sqrt(2*eta)`. The manuscript’s duplicated factor typo is corrected. Unrestricted cycle length and the full automorphism family are intentionally not claimed. |
| Binary-NTT KDM for the fixed-point-free tower involution | `FixedPointFreeAutomorphism.completionEquiv`, `completionBits_uniform_evalDist`, `AdditiveIndexTwoAssembly.assemble_real_equation`, `automorphismBody_real`, `automorphismBatch_uniform_evalDist`, `zeroBatch_uniform_evalDist`, `comparison_advantage_eq_half`, `automorphismKDM_advantage_le_twice_source` | Implemented for `sigma(f(X))=f(-X)` through the index-two tower `Y=X²`. One half-degree Binary-NTT secret and one simultaneous orbit-coin vector form an exactly uniform full-degree Binary-NTT secret. The even/odd coefficient interface preserves the full product-error law, the real automorphism and zero-message compiler identities are exact, and explicit batch inverses preserve the complete uniform gadget-row transcript. The comparison reduction has exact loss two and needs no sign advice. This reduces degree-`2n` automorphism KDM to ordinary Binary-NTT RLWE in degree `n`; concrete parameters must therefore be secure at half degree. Other involutions require a compatible split-subring instance, and a complete BGV bootstrap still needs joint security for its whole trace/Frobenius automorphism family. |
| Common-fixed-subring boundary for joint Binary-NTT automorphism keys | `AutomorphismFixedSubringBoundary.fixedByFamily_eq_of_transitive`, `transitiveFixedBitsEquiv`, `card_fixedBits_of_transitive`, `pairedFixedBitsEquiv`, `card_pairedFixedBits`, `regularPermutationFamily_transitive`, `card_regularFixedBits`, `familyAutomorphismBatch_real`, `familyAutomorphismBatch_uniform_evalDist` | Implemented. The public tower encoder extends pointwise to every automorphism and gadget row when the lower secret is fixed by the whole family; its complete random transcript remains uniform by one explicit table bijection. A single paired involution retains exactly `2^(N/2)` fixed binary secrets. Any transitive family retains exactly two, and the regular finite-group action is instantiated as a concrete transitive case. Therefore the common-fixed-secret route for a transitive trace family collapses to one independent secret bit and cannot yield growing-dimensional Binary-NTT RLWE security. This is a no-go theorem for this compiler shape, not for all joint automorphism reductions. The executable single-step even/odd RLWE transport is already exact in `EvenSecretReduction.advantage_eq_smallRLWE`. |
| Hierarchical staged public descent and lift | `BGVHierarchicalStagedDescent.phase_descend`, `direct_descent_needs_no_automorphism`, `descendedMask_uniform_evalDist`, `phase_deterministicLift`, `phase_publicLift`, `liftedMaskTranslation_uniform_evalDist`, `phase_scaleRowByUnit`, `scaleRowByUnit_uniform_evalDist`, `phase_traceDescend`, `hierarchyCompletionEquiv`, `hierarchyCompletion_uniform_evalDist`, `bottomSampleCount` | Implemented at the finite algebraic layer. For public completion data `S=H*embed(T)+C`, the public map `(A,B) -> (Even(AH),Even(B-AC))` sends every upper ciphertext phase exactly to the lower even-part phase. Thus no automorphism key is needed for staged descent. The inverse-direction deterministic lift embeds the lower phase exactly; adding an ordinary upper-key zero encryption gives an exactly uniform mask and adds only its error. The optional normalized-trace theorem checks that doubled key-switch error avoids modular `1/2` noise scaling, and unit row scaling preserves the uniform endpoint. Iterated Binary-NTT completion is one exact equivalence from bottom secret plus all coins to the top secret, and recursive sample accounting is explicit. The remaining end-to-end obstacle is a terminal refresh/scalar-extraction routine at a still-secure bottom degree, together with its concrete correctness parameters. |
| Regular-cover same-key BGV compiler | `RegularCoverSameKeyBGV.liftedAction`, `liftedAction_mul`, `fixed_iff_mem_fixedEmbedding`, `coverCompletionEquiv`, `coverCompletion_uniform_evalDist`, `assembleCover_real`, `assembleCover_uniform_evalDist`, `compilerBody_real`, `compilerBatch_uniform_evalDist`, `splitUnitProbability_ge_half`, `repeatedPivotFailure_le`, `pivot_quadratic_hint`, `pivotOrdinaryRow_real`, `pivotAffineRow_phase`, `quadraticHintMul_phase`, `automorphismSwitch_phase`, `RingCircuit.evalCover_diagonal` | Implemented at the finite algebraic and exact-uniform layer. The product regular cover has a full base-ring-dimensional invariant embedding, exact Binary-NTT completion, and exact common-secret sample assembly from one ordinary base-ring block per cover component. One affine bijection compiles an arbitrary simultaneous sum of lifted automorphism messages, including complete row batches. A unit pivot converts the idempotent witness into a coefficient-small operational secret with a public quadratic hint; ordinary and affine-automorphism rows convert exactly, quadratic multiplication and automorphism switching have the claimed phases, and native ring/automorphism circuits lift on diagonal plaintexts. The split-unit density and repeated rejection bounds are checked. This establishes the proposed compiler, not yet the final concrete IND-CPA/repeated-refresh theorem: a native bootstrap, exact public-key hybrid, error invariance, executable pivot sampler, cover-norm noise/RNS proof, and parameters remain to instantiate. The construction changes the ciphertext ring from `R_q` to the polynomial-size product `R_q^Gamma`; it does not prove the original single-ring joint theorem. |
| Native BGV row and operation coverage for the regular cover | `RegularCoverBGVInstantiation.NativeKeyRow`, `nativeKeyRow_mem_affineSpan`, `nativeKeyTable_mem_affineSpan`, `pointwiseMap_diagonal`, `pointwiseMap_liftedAction`, `coefficientwise_signedPermute`, `coverRingHom`, `CoverBound.add`, `CoverBound.mul`, `CoverBound.liftedAction`, `CoverBound.pointwiseMap`, `PivotAdvantageCertificate.target_le_div_source`, `target_le_source_div_one_sub`, `coverRingRegev_subsetHash_leftover_explicit`, `EndToEndSecurityCertificate.indCpa_le_source_add_masking`, `NativeRefreshCertificate.repeatedFailure_le` | Implemented as a technical interface matched to `refs/2022-1363.pdf` and `Bootstrapping_BGV_BFV`. Public-key zero rows, direct encrypted-secret boot rows, automorphism switch rows, and square relinearization rows all lie in the affine-automorphism span; the square uses `z²=uz+v`. Polynomial digit extraction, ring operations, rotations, Frobenius maps, key switching, and public division are covered by existing phase/circuit theorems. Arbitrary componentwise operations preserve diagonals and commute with the cover action when equivariant; every odd scalar operation commutes with signed coefficient permutations, and RNS ring homomorphisms lift exactly. Cover bounds inherit base bounds without a `|Gamma|` norm factor, and pivot accounting is closed. Dense-binary rank-one ring-Regev challenge encryption has masking distance `sqrt(|R|^(2|Gamma|)/2^m)/2`. The final finite IND-CPA composition is source advantage divided by pivot success plus this masking distance, with no circular term; correctness contraction and repeated component union bounds are packaged separately. Concrete native noise constants and parameters remain integration inputs. |
| Compact-cover technical boundary and target schedule | `CompactCoverTechnical.exactCompression_card_le`, `exactFullCover_power_le`, `restrictedFixedEmbedding_injective`, `reindex_add`, `reindex_mul`, `relabel_add`, `relabel_mul`, `relabel_restrictedFixedEmbedding`, `scheduled_peak_le_full`, `target_badDimensionPeakWidth`, `target_fullCiphertextResidues`, `target_scheduledCiphertextResidues` | Implemented. Exact global cover compression cannot beat the full-cover cardinality. Every nonempty scheduled partial cover still contains an injective full base-ring fixed embedding, and public restriction/reindexing/relabeling preserves the required ring algebra. The extracted non-cyclic thin-BGV schedule at degree 65536 uses baby/giant products 182/181, 362 distinct switch automorphisms generating the full order-65536 group, and peak live width 368. With fifteen limbs, the checked residue counts correspond to approximately 960 GiB for a full-cover ciphertext and 5.39 GiB for the scheduled frontier. Thus scheduling and representation questions are closed. The remaining research theorem is joint ordinary-RLWE security for branch creation, frontier rebasing/merging, and cyclic return at width 368. |
| Compact-cover cyclic multi-frontier compiler | `CompactCoverCyclicCompiler.AdmissibleMap`, `frontierRelabel`, `frontierRelabelAdmissible`, `WitnessAffine`, `affineCombination_value`, `mapWitnessAffine_value`, `compiler_phase`, `compilerRow_bijective`, `compilerBatch_uniform_evalDist`, `transitionCiphertext_phase`, `JointReductionCertificate.target_le_source_add_failure`, `indCpa_le_source_add_failure_add_masking` | Implemented. Every scheduled relabel/restriction/duplication map is covariant with the common embedded witness. Cross-frontier secret messages map to one target witness-affine normal form; a fresh ordinary source row and the unit target pivot compile that form by an explicit affine row bijection. The complete row family therefore has an exact uniform endpoint even for cyclic transition graphs, including return to the advertised key. The multi-source gadget transition has the exact public affine output phase plus digit-weighted row errors. Pivot failure gives an additive term and the challenge PKE masking hybrid composes without a circular-security term. This resolves the previously named narrow-frontier joint transition theorem for schedules whose gates are certified admissible maps. Remaining work is concrete gate-manifest certification and the degree-65536 noise/RNS parameter recurrence. |
| N=65536 scalar compact-cover BGV instantiation | `LucasCertificate.prime_of_check`, `CompactCoverBGVExactNoise.rnsPrimes_prime`, `rnsPrimeData_negacyclicRoots_checked`, `selectedExactCycleCertificate`, `digitRemovalPolynomial_correct`, `normalizedScalarCircuit_refreshable`, `CompactCoverBGV65536.selectedExactCycle_closesAdditionAndMultiplication`, `scalarEvaluationRows_uniform`, `scalar_bootstrap_key_residues` | Implemented for one constant-polynomial message. Executable Lucas certificates prove all 23 available RNS moduli prime and check their degree-65536 negacyclic roots; the selected 1219-bit chain activates the first 20. The exact-natural recurrence computes phase-lift, trace/drop, polynomial-evaluation, addition, and multiplication bounds without floating point. The concrete degree-93 polynomial is proved symbolically correct for every message and all carries in `[-23,23]`. Both refreshed addition and multiplication return to the accepted one-limb input set, and an induction closes normalized scalar circuits of arbitrary depth. Rounded logarithms and computational attack-cost metadata are separated from the correctness predicate. The complete evaluation-row family is transported jointly from Binary-NTT RLWE; no circular/KDM marginal is assumed. TFHEpp executes bootstrap-of-bootstrap and bootstrap after both refreshed binary gates with an approximately 7.09 GiB stored-uniform public directory. Identifying the concrete mixed-RNS/CBD source sampler with the final IND-CPA source game remains the distribution-instantiation target; arbitrary packed slots and conventional-RLWE-to-Binary-NTT security remain outside this result. |
| Scalar compact-cover BGV joint IND-CPA composition | `CompactCoverBGVScalarSecurity.CompilerContext.targetSecret_square`, `EvaluationRow`, `evaluationRow_card`, `compiledReduction`, `symmetricINDCPA_advantage_le_two_source`, `contextualCompiledReduction`, `contextualINDCPA_advantage_le_two_source` | Implemented for the fixed 370-row evaluation directory plus any finite encryption-query batch. The whole table is compiled jointly from one Binary-NTT source, its uniform endpoint is transported by one bijection, and the symmetric left/right gap is at most the sum of two explicit source advantages. The sampled-context theorem publishes the product-unit pivot and offset, which exactly determine the four quadratic-hint elements; Lean proves `s²=u*s+v` from witness idempotence. No pivot-failure or circular/KDM term is inserted. The theorem exposes the concrete source sampler as an argument; identifying the C++ mixed-RNS/CBD sampler with that argument remains the final distribution-instantiation layer. |
| Adaptive scalar compact-cover BGV IND-CPA | `CompactCoverBGVAdaptiveSecurity.sourceReduction_isQueryBoundP`, `evalDist_uniformTable_runFromTable_eq_online`, `evalDist_onlineUniform_eq_plain`, `uniformAdaptive_probOutput_true`, `Scalar.uniformTranscript_adaptive_probOutput_true`, `sampledContexts_adaptive_probOutput_true`, `adaptive_advantage_eq_source_of_exactReduction` | Implemented over every finite commutative ring. After seeing the sampled public context and complete evaluation directory, an adversary may choose each left/right message pair from all prior ciphertexts and internal randomness. A public query bound makes the eager query table exactly equal to the online oracle. Adaptive body translations preserve the uniform endpoint query by query, making its success exactly one half, including after averaging a total sampled context. The generic final composition identifies the absolute signed IND-CPA advantage with one distinguisher advantage against any exact joint Binary-NTT reduction; there is no query-count hybrid loss. |
| Concrete scalar BGV mixed source law | `CompactCoverBGVMixedSource.rnsModulus`, `ConcreteSplitRNS`, `binarySplitEncoding_idempotent`, `mathematicalCoefficientNTT`, `mixedErrorSampler`, `errorCoefficients_natAbs_le`, `ternaryCoefficient_support_card`, `contextWitnessSampler_idempotent`, `concreteSourceSpec`, `contextual_advantage_le_full_add_context`, `CompactCoverBGV65536.unitPivotFailure_unionBound_arithmetic`, `unitConditioning_advantage_le` | Implemented. The heterogeneous carrier uses the selected 20 prime fields and 65536 split slots. Its canonical mathematical NTT evaluates at odd powers of the certified roots. One uniform complete coin table samples independent row errors while each row's coefficient vector is transformed once into the full carrier, preserving coherent CRT residues. Evaluation rows use `p²*CBD(20)`, encryption rows use `p*CBD(20)`, the operational secret is the canonical exact-weight-32 signed-ternary law, and pivots are uniform units of the complete product ring. The public context satisfies `offset=pivot*witness+secret`; witness idempotence and totality of the fully concrete source specification are proved. A checked triangle reduction charges the formerly preserved public context to a separate Binary-NTT context-row advantage. Public rejection from an unconditioned ordinary mask retains exactly the unit-conditioned advantage multiplied by its success probability; the concrete union-bound arithmetic proves unit failure below `2^-40`, while the executable certificate uses the tighter exact product density. Thus neither auxiliary-input nor unit-conditioned hardness is silently assumed. C++ natural NTT ordering is checked against the same odd-root formula. |
| Scalar compact-cover BGV end-to-end correctness | `CompactCoverBGVScalarCorrectness.Encodes`, `encodes_add`, `encodes_multiply`, `exactDivision_encodes`, `scalarBootstrap_phase_correct`, `concreteScalarCycle_correct`, `concreteScalarFHE_refreshable` | Implemented at the phase/specification layer. Exact division converts the removed `p²` invariant to the refreshed `p` invariant, the concrete degree-93 polynomial supplies the required plaintext identity for every supported carry, the exact recurrence supplies the 10-limb output and both gate bounds, and arbitrary normalized addition/multiplication circuits remain refreshable. The C++ mask/body/RNS carrier is checked by stage-audit tests rather than claimed as compiler-verified code. |
| Consolidated Binary-NTT BGV frontier | `BGVConsolidated.pairedIndexTwoAssembly`, `pairedAssembly_real_equation`, `pairedAssembly_uniform_evalDist`, `scalarAutomorphism_phase`, `scalarZero_phase`, `affineTransportBatch_uniform_evalDist`, `exactScalarFrontierReduction`, `orbitCompletionEquiv`, `completeOrbit_uniform_evalDist`, `delta_normalizedCoefficient`, `abs_delta_boolVector_coefficient`, `integerSupport_card_le_energy`, `coefficient_square_le_energy`, `traceDyadicOrders_checked`, `traceCycleLengths_eq`, `traceCycleCounts_eq`, `traceExponents_no_fixed_coordinate`, `CompactCoverBGVMixedSource.rnsPrefix19_permuteSlots`, `ChosenMaskAutomorphismSecure` | The concrete index-two split assembly, exact scalar affine transport, joint uniform endpoint, arbitrary finite-orbit Boolean completion, generic delta-response Fourier barrier, deterministic energy-to-sparsity core of the affine chosen-mask barrier, all sixteen dyadic trace-order and cycle-table certificates, absence of fixed natural NTT coordinates, and twenty-to-nineteen-limb automorphism compatibility are proved. The reduction source is explicitly the diagonal-plus-permutation CMAS problem. No theorem turns CMAS into ordinary Binary-NTT RLWE, so the unchanged scalar automorphism directory remains a research premise. Existing staged-descent and full-regular-cover results are imported as alternative architecture frontiers; their terminal-refresh and native-circuit premises remain explicit. |
| Square-zero quadratic-circular RLWE from ordinary RLWE | `SquareZeroQuadraticCircular.squareZeroCompletion`, `squareUniformAdvantage_eq_base`, `kdmAdvantage_le_two_base`, `relinearization_phase`, `liftedErrorCoefficient_relative_le`, `unitPivotNormalFormEquiv_real`, `rqDigitExtension`, `rq_kdmAdvantage_le_two_base` | Implemented exactly for `R_p → R_(p²)`. The target secret is `S=[H]+p[T]`, the target error is `eta=[U]+p[E]` with uniform independent low digit `U`, and arbitrary fixed quadratic weights are supported as one complete common-secret batch. The real and uniform compilers are exact bijective transports, so real-versus-zero KDM advantage is at most two ordinary `R_p` RLWE advantages with no circular or correlated-source premise. Relinearization leaves exactly the gadget-weighted target errors. Pointwise relative error/secret bounds and the optional unit-pivot normal-form bijection and real-row identity are checked. This establishes the structured square-modulus family, not stock small-secret/small-error BFV: selecting a practical encryption law and proving its full noise budget remain separate. |
| Stock radix-B BFV quadratic-circular normal form | `BFVQuadraticCircularSecurity.adjacentEquiv`, `adjacent_stockTranscript`, `correlatedSourceEquiv`, `stockUniformAdvantage_eq_correlatedHNF_reverse`, `correlatedHNFAdvantage_eq_stock_forward`, `zeroUniformAdvantage_eq_baseProblem`, `stockKDMAdvantage_le_correlatedHNF_add_zero`, `joint_adjacent_stockTranscript`, `jointCorrelatedSourceEquiv`, `relinearization_phase`, `noiselessDiscriminant` | Implemented exactly over every finite commutative ring. The public lower-bidiagonal adjacent-difference equivalence sends the unchanged radix gadget `(1,B,...,B^levels)` to its first coordinate, turning stock rows into a linear common-secret HNF batch with source `(s, s²+e₀, e₁-Be₀, ...)`. Its inverse is explicit, every source point mass is preserved, and real-versus-uniform advantage is equal in both directions. The real-versus-zero BFV KDM advantage is bounded by this exactly equivalent correlated-HNF advantage plus the repository's ordinary common-secret batch-LWE/RLWE advantage. The optional public-key row and its error extend the same bijections and uniform transport. No decisional hardness theorem for the correlated source is claimed; establishing it would be exactly the remaining stock-BFV quadratic-circular assumption in linearized coordinates. |
| Proposed standard-assumption BFV HNF/number-ring-knapsack composition | `BFVStandardAssumptionCircularSecurity.adjacent_gammaStockTranscript`, `gammaSourceEquiv`, `normalize_invertibleTailKnapsackValue`, `publicNormalizationEquiv_uniform_evalDist`, `encode_matrixKnapsackValue`, `weightEncoding_uniform_evalDist`, `squareTailFailureProbability_toReal_eq`, `squareTailFailureProbability_toReal_le_inv_card_sub_one`, `no_numberRingReduction_of_all_fold_advantages_zero`, `corrected_hnfPseudorandomBound`, `stockKDMAdvantage_le_corrected_standard_terms` | The finite algebra is implemented exactly: both BFV branches have the adjacent normal form and bijective source law; invertible-tail matrix knapsack normalizes to fixed HNF by a public equivalence; an arbitrary linear extension-field encoding preserves evaluation and uniform columns; and the finite-field conditioning loss has the exact full-rank product and the manuscript's `1/(|F|-1)` upper bound. The advertised search-M-LWE-only closure is not validly instantiated from the cited theorem statements. The general-distribution route retains decision M-LWE, M-SIS/second-preimage, and statistical terms. Mandal--Singh Theorem 3.1 additionally requires a noticeably distinguishable medium-norm folded family; making every relevant fold quotient a singleton forces every fold advantage to zero, and Lean proves that this contradicts the required positive witness. The corrected end-to-end BFV theorem therefore exposes M-SIS, statistical, both conditioning, folded-family, and ordinary-RLWE terms instead of erasing them. |
| Corrected BFV circular security and high-entropy alternative | `BFVCircularSecurityCorrected.hnfHash_isTwoUniversal`, `strong_leftover_hash_lemma_collision`, `collisionProbability_map_equiv`, `collisionProbability_independentPairSampler`, `gammaStock_to_gammaHNF_evalDist`, `stock_zero_tvDist_le_sqrt_collision`, `stock_zero_tvDist_le_of_collisionBudget`, `gammaCorrelatedError_one_zero_size_le`, `gammaCorrelatedError_succ_size_le`, `coefficientAlphabet_support_obstruction` | Implemented without a cryptographic assumption. The fixed-HNF family is two-universal, and a new arbitrary-source strong leftover-hash theorem proves distance at most `sqrt(|Y| * Col(X))/2`. Adjacent differencing transfers this bound exactly to each stock BFV branch. Source bijectivity and independent-product collision factorization give the final stock-versus-zero bound `sqrt(|F|^(levels+1) * Col(secret) * Col(errorBatch))`. A collision-budget corollary is the exponentiated form of the manuscript's collision-entropy condition. The abstract coefficient-size lemmas recover `E+n*S^2` and `(B+1)E` after supplying the standard negacyclic norm laws. The coefficient-alphabet theorem proves the corresponding support-size obstruction, explaining why constant-size ternary/narrow alphabets do not close this statistical route as the modulus grows. The corrected computational theorem and its unabsorbed M-SIS/fold terms remain as in the preceding row. |
| Corrected fold-free BFV standard-assumption framework | `BFVFoldFreeCircularSecurity.candidateCoinMap_jointState_uniform_evalDist`, `sharedPivotResidual_eq_derived`, `recoverCommonSecret`, `derivedMaskCoordinate_uniform_evalDist`, `groupedCorrelatedSource_probOutput`, `dualTest_success_mul_gap_le_absAdvantage`, `weightedGeneralDistribution_absorb_moduleSIS`, `foldFree_twoBranch_bound` | The exact candidate randomization is proved bijective for every wrong field candidate even after sampling arbitrary coherent side information. Shared-pivot elimination and common-secret recovery are exact over arbitrary modules; invertible public row transport gives an exactly uniform derived mask coordinate. The complete grouped BFV correlated-error source has an explicit equivalence, so it preserves every point mass. The dual-test probability arithmetic and the weighted substitution `P₁ + P₂/κ` are checked, and the final two-branch inequality retains all external estimation, abort, automorphism, and amplification losses. This is a conditional framework, not a completed standard-assumption proof: constructing the partial-CRT recovery algorithm with cost semantics, pivot/automorphism amplification, verifying the full source against a precise general-distribution theorem, and matching that theorem's exact M-SIS matrix law to the dual test remain open obligations. |
| Cost-aware and tagged-source fold-free BFV additions | `BFVFoldFreeCircularSecurityFramework.fixedCoefficientCandidateMap_not_surjective`, `derivedMaskFamily_uniform_evalDist`, `goodSecretMass_ge`, `exists_mixedRadixTag_sub_isUnit`, `mixedRadixTaggedSource_probOutput`, `moduleKnapsackHash_pairCollision_probability`, `mixedRadixTaggedSource_secondPreimage_probability_le` | The same-block shortcut is rejected formally: fixing the public coefficient and varying only the candidate randomizer lies on one affine line and is not surjective. The full shared-pivot derived-mask family—not only each marginal—is exactly uniform. The good-secret lower-bound and estimation-error constants are checked as real inequalities. Padded mixed-radix tags for any finite source support are constructed with an explicit capacity premise; over an algebra containing the prime field, distinct sources differ by a unit tag coordinate. Appending the tags is injective and preserves every point mass. For the exact public map `x ↦ Aᵀx`, the fixed-pair collision probability is exactly the inverse output cardinality and the fixed-source second-preimage probability is at most `(K-1)/|R|^d`. This discharges only the stated support-constrained game. Hoeffding query costs, pivot/slot amplification, and proof that a selected external theorem uses this exact game and matrix law remain unformalized obligations. |
| Large-modulus BFV standard-assumption proof program | `BFVCircularSecurityStandardAssumptionProgram.conditionedUniformTriple_unitSampler_evalDist`, `compiledTriple_tvDist_uniform_le_source`, `normalization_yields_relation`, `scalarBoxHash_isTwoUniversal`, `tvDist_hashed_eq_average`, `scalarBoxHash_simultaneousMissing_fraction_le`, `approximateCVP_output_valid`, `fixedGadgetCombination`, `modulusDown_identity`, `rqPairQuotient_uniform_evalDist`, `ModularFlooding.tvDist_centered_shifted_eq_absRatio`, `ModularFlooding.correctedZeroBranchFlooding_le`, `largeModulus_circular_tvDist_le` | All finite proof-only layers are implemented. The complete unit-conditioned three-sample uniform compiler is an explicit equivalence onto an independent uniform `(G,A,C)` triple, and source distance transfers losslessly to it. Target `P·g` yields relation `(z,P)`, with the unit-target `(z,1)` barrier as a specialization. Scalar-box universality now composes with an exact joint-to-average leftover-hash identity, fixed-target Markov, and simultaneous gadget-target coverage. The proof-carrying CVP interface gives exact coset validity and `rho·W·sqrt(m)`. Modulus-down is instantiated on executable `Rq`: quotient/remainder mask/body pairs are independent uniforms and coefficient decomposition is exact. Concrete centered `ZMod Q` interval supports have exact no-wrap overlap and shift distance; the product flooding theorem retains arbitrary correlated context and proves the corrected zero branch. The final real/zero triangle retains every named loss. Remaining work is non-pure: bounded rejection implementation/runtime, construction of CVP certificates by actual HNF/SNF–LLL/Babai code, numerical parameter/correctness instantiation, and the auxiliary composite-modulus decisional-RLWE assumption. Modulus-down is never mislabeled as ordinary smaller-modulus RLWE. |
| Executable centered-binomial RLWE errors | `FormalProof4FHE.RLWE.CenteredBinomial.coeffBounded_of_mem_support`, `probOutput_neg` | Implemented; coefficients have representatives in `[-eta, eta]` and the polynomial law is negation-symmetric |
| Executable CBD fixed-gadget quadratic KDM for BFV/BGV relinearization | `CenteredBinomialScaledQuadraticKDM.fullyCBDLatentSampler_probFailure`, `compiled_relinearization_phase`, `cbd_kdmAdvantage_le_source_add_zero`, `cbd_kdmAdvantage_le_search_add_loss_add_zero` | Implemented exactly. Factorized hints `alpha*S+F` and `beta*S+G` compile to the complete joint batch `(A_j, A_j*S+g_j*S^2+E_j)` whenever `sum_r alpha_jr*beta_jr=g_j`. Both hint-error families and the final evaluation-key errors have executable independent CBD samplers with separately selectable widths. BFV relinearization leaves exactly `sum_j d_j*E_j`; the products `F*G` occur only in the named correlated proof source and are never multiplied by gadget weights in the target error. Security is reduced losslessly to one complete correlated-source advantage plus the zero-message endpoint, with an optional split-ring search/loss certificate interface. Hardness of that correlated source is an explicit cryptographic premise, not ordinary RLWE. Full bootstrapping also requires security for automorphism/Galois evaluation keys. |
| Joint BFV/BGV automorphism/Galois evaluation-key boundary | `GaloisKDM.cartesianSpec_automorphism`, `galoisKeySwitch_phase`, `kdmAdvantage_le_of_automorphismKDM_and_rlwe`, `identity_problem_advantage_eq_ordinary`, `not_ringMultiplicationOn_of_one_mem_and_moved`, `not_ringMultiplicationOn_of_cross_mismatch` | Implemented for the complete automorphism-by-gadget-level batch `(A_j,A_j*S+g_j*sigma_j(S)+E_j)` under one common secret and arbitrary exact secret/error samplers. Key switching preserves the automorphed ciphertext phase with exactly `sum_l d_l*E_l`. The real-versus-zero advantage is bounded by one joint automorphism-KDM-versus-uniform term plus one ordinary rank-one batch-RLWE term, with no per-row hybrid. Identity actions reduce exactly to ordinary affine KDM/RLWE. Checked generic obstructions show why a nontrivial automorphism is not generally absorbable by the same rank-one challenge translation: one criterion uses a support containing `1`, while a cross-product criterion applies to fixed-weight supports without a unit secret once two concrete witnesses are supplied. Hence ordinary rank-one RLWE alone is not claimed for genuine Galois keys. Constructing the executable `Rq` ring equivalences and fixed-weight witnesses for each implementation exponent, and proving the remaining joint automorphism-KDM premise, are still required. |
| Exact masked Galois compiler and uniform-mask equivalence | `MaskedGalois.compile_realSourceTranscript`, `compiledRealSource_evalDist_eq_realSampler`, `automorphismUniformAdvantage_eq_sourceAdvantage`, `kdmAdvantage_le_source_add_rlwe`, `uniformMask_sourceAdvantage_eq_automorphismUniformAdvantage` | Implemented for the complete common-secret batch. The source hint `H=S+F` and correlated bodies `A_j*S+E_j-g_j*sigma_j(F)` compile exactly to the target with unchanged final errors; fixed-hint translation preserves the uniform branch bijectively. For arbitrary `F`, source hardness implies joint automorphism-KDM with zero compiler loss. For uniform `F`, an exact reverse reduction proves equivalence in both directions, showing that the proposed masking is a normal form rather than an ordinary-RLWE proof. A nonuniform `F` adds correlated auxiliary leakage and needs an independent cryptographic simulation theorem. |
| Ring-aware Galois factorization through ordinary RLWE | `RingAwareGaloisFactorization.compile_realSourceTranscript_of_good`, `factorizedAdvantage_eq_sourceAdvantage`, `kdmAdvantage_le_gap_add_source_add_zero`, `no_total_factorizer_of_weight_ne_zero`, `sourceAdvantage_eq_standardBatch`, `kdmAdvantage_le_gap_add_standardBatch_add_zero` | Implemented for arbitrary complete Galois batches. Auxiliary ordinary rows are automorphed and publicly combined using coefficients `r_i`; when `sum_i r_i*sigma(C_i)=g`, the target message is exact and its induced error is exactly `e+sum_i r_i*sigma(f_i)`. The uniform branch is exact for every factorizer. With IID source errors the grouped problem reshapes losslessly to a conventional rank-one batch with `rows*(auxiliaries+1)` samples. The remaining factorization/noise gap is explicit. A total factorizer is impossible for nonzero weights because of the zero auxiliary mask; an efficient high-success short-preimage construction and a narrow induced-error comparison remain hard. |
| Rank-one ring-Regev one-time IND-CPA from decisional RLWE | `FormalProof4FHE.RLWE.RingRegev.oneTime_abs_signedAdvantage_le_rlwe_add_leftover`, `oneTime_abs_signedAdvantage_le_of_uniformHardAgainst` | Implemented; exact RLWE hop plus `sqrt(q^(2N)/2^m)/2` finite masking term |
| Centered-binomial ring-Regev specialization | `FormalProof4FHE.RLWE.RingRegev.centeredBinomial_oneTime_abs_signedAdvantage_le_rlwe_add_leftover` | Implemented |
| Error-only Leaky-RLWE reduction for one unscaled two-component square ciphertext | `FormalProof4FHE.RLWE.LeakyCircular.squareAdvantage_eq_fullLeaky`, `zeroAdvantage_eq_fullLeaky`, `kdmAdvantage_le_two_fullLeaky_probComp` | Exact finite-game reduction implemented over finite commutative rings; target secret/error independence, leakage Gram bound, uniform-branch bijections, product-noise bound, and weighted-error obstruction are checked. The analytic ordinary-LWE-to-Leaky-LWE theorem of Lai--Swarnakar--Woo remains an external premise with explicit Gaussian, smoothing, norm, efficiency, and unit-anchor alignment obligations. |
| Rank-one HNF lossiness from joint NTRU/DSPR or RLWE-only wide ratios | `RankOneHNFLossinessRLWENTRU.eliminateHNF_bijective`, `realUniformHNFRecovery_le_coefficientAdvantage_add_averageLossiness`, `jointNTRURatio_hnfHardAgainst`, `dsprNTRUStyle_hnfHardAgainst`, `rlweOnly_hnfHardAgainst`, `rnsComposition_hnfHardAgainst`, `productCancellation_hnfHardAgainst` | Exact finite algebra, sampler transport, operational conditional guessing bound, masked-ratio hybrid, statistical data processing, coherent-RNS composition, and product-cancellation specialization are implemented. Gaussian smoothing/decomposition, singular-value tails, joint-ratio/DSPR and Hermite-RLWE hardness, wide-ratio uniformity, and the final non-Gaussian product-channel guessing estimate remain explicit certificate premises, not axioms. |
| Refined rank-one product channel, support-aware lossiness, and joint RNS leakage | `RankOneHNFLossinessRefined.normalizeProductCancellationChannel`, `shiftedContextualCoefficientAdvantage_eq`, `conditionalGuessingProbability_eq_finiteGuessingMass`, `contextualSupportAwareGuessingBound`, `distributionAveragedGuessingBound`, `extendJointObservation_maximalLeakage`, `jointRNSMaximalLeakageComposition`, `finiteSupportAdditiveChannelUniformBound` | Exact product cancellation and coefficient shifting, the finite maximum-likelihood formula, contextual/additive maximal-leakage bounds, descriptor averaging, and arbitrary-history RNS composition are native. Fano arithmetic and the covariance residual identity are native; differential entropy, Gaussian decomposition/existence, smoothing, and subgaussian tails remain explicit certificates. |
| Support-aware local-tree lossiness and exact coherent CRT likelihood | `RankOneHNFLossinessSupportAware.weightedSpanningTreeGuessingBound`, `weightedEdgeL1_le_priorDiff_add_tv`, `descriptorAveragedLocalGuessingBound`, `finiteIntervalGuessingCertificate`, `conditionalGuessingProbability_postprocessJoint_le`, `probOutput_coherentLiftChannel`, `boundedShiftedResidueEncoder_injective`, `iidTernaryTensor_pushforward`, `fixedWeightTernaryTensor_pushforward`, `leakageAveragedGaussianFanoBound` | The weighted tree theorem, sharp TV edge estimate, uniform/local/descriptor corollaries, exact ternary support sizes, local quadratic factorization, interval partition, data processing, coherent one-error likelihood and maximal leakage, large-limb uniqueness, CRT invariance, tensor covariance pushforwards, and Fano arithmetic are native. Concrete negacyclic tensor/moment construction and continuous-Gaussian TV/logdet/tail analysis remain explicit proof-carrying certificates, not axioms. |
| Conditional Renyi product lossiness | `RankOneHNFLossinessRenyi.conditionalRenyiGuessingBound`, `finiteRenyiMoment_product`, `conditionalRenyiProductSubgaussianBound`, `conditionalRenyiProductExplicitBound`, `conditionalRenyiProductConditionedSubgaussianBound`, `descriptorBadSetExponentialGuessingBound`, `conditionalRenyiProductLaplaceThetaBound` | The finite prior-sensitive Renyi theorem, exact row tensorization, energy/min-entropy and MGF algebra, explicit linear exponent, fixed-weight conditioning penalty, exact finite coordinate oscillations, quadratic update/sensitivity, descriptor averaging and coherent-row RNS interpretation are native. Continuous equal-covariance Gaussian and product-Laplace integrals, the Hoeffding/Doob MGF iteration, and infinite-lattice theta mass remain explicit certificate fields rather than axioms. |
| TFHEpp level-5 fixed-weight Renyi mean obstruction | `TFHEppLvl5BootRenyiObstruction.lvl5SecretSupportCard_lt_two_pow`, `lvl5SquareSecondMoment_formula`, `lvl5_firstOrderRenyiMargin_not_pos` | Exact support, moment, gadget/noise, and entropy arithmetic is native. The top `g=2^622` row with `sigma=2^33` already makes the direct equal-covariance first-order margin nonpositive. This rejects that sufficient certificate, not KDM security itself; concrete channel identification and arbitrary leakage-conditioned posterior moments remain premises. |
| TFHEpp level-5 exact two-level complete-codebook screen | `TFHEppLvl5BootTwoSmithScreen.overlapMasks_count_eq`, `anyOverlapMasks_mass_le`, `lvl5_completeCodebook_uniformMaskOverlap_strong_lt`, `lvl5_literalSecretDifference_image_lower`, `lvl5_literalCompleteCodebookOverlap_lt` | General finite-ring support-overlap counting and union aggregation are native. The literal two-level image, full fixed-weight support, signed-int64 difference box, and `<2^-18775027` arithmetic are checked without coefficient independence. This rules out direct statistical clusters for the actual uniform-mask low-order row, not computational RLWE. A concrete DSPR/NTRU lossy-descriptor sampler and its complete-product order histogram remain absent. |
| LPR worst-case ideal-lattice hardness of decision RLWE | — | Not implemented; requires number fields, ideal lattices, Gaussian smoothing, search-to-decision, complexity, and quantum layers; see `docs/RLWE.md` |
| Regev IND-CPA from decisional LWE and a leftover-hash masking term | `FormalProof4FHE.Regev.oneTime_abs_signedAdvantage_le_lwe_add_masking` | Implemented |
| Finite leftover hash lemma and binary subset-sum two-universality | `FormalProof4FHE.LeftoverHash.leftover_hash_lemma`, `binarySubsetSum_isTwoUniversal` | Implemented |
| Concrete Regev leftover-hash and one-time security bound | `FormalProof4FHE.Regev.maskingAdvantage_le_explicit`, `oneTime_abs_signedAdvantage_le_lwe_add_leftover` | Implemented |
| Block-binary key encoding, exact key space, and exact active-block law | `FormalProof4FHE.BlockBinary.pairedBits_atMostOne`, `bits_injective`, `card_key`, `card_keys_with_activeBlockCount`, `probEvent_activeBlockCount_uniform_key` | Implemented; `Pr[H=h] = choose(k,h)ℓ^h/(ℓ+1)^k` |
| Block-key subset-sum extractor and tight finite leftover-hash bound | `FormalProof4FHE.BlockBinary.extractorHash_isTwoUniversal`, `extractorHash_leftover_tight` | Implemented; numerator improved from `|R|^d` to `|R|^d - 1` |
| Parallel matrix-mask LWE reduces to one randomized ordinary-LWE adversary | `FormalProof4FHE.BlockBinary.matrixMask_advantage_eq_card_mul_randomRowLWE` | Implemented; exact identity retaining cancellation across rows |
| End-to-end block-binary LWE reduction of ePrint 2023/958 | `FormalProof4FHE.BlockBinary.advantage_le_randomized_ordinaryLWE_add_jointGap_capped`, `advantage_le_randomized_ordinaryLWE_nonlinear`, `advantage_le_of_ordinaryLWEBounds_nonlinear` | Implemented over finite rings with signed masking-side cancellation, an unsplit exact statistical gap, assumption-free nonlinear noise absorption, tight finite extraction, and final caps at one |
| Ideal mod-`q` discrete Gaussian and convolution/cancellation comparison | `FormalProof4FHE.ModularGaussian.torusDistribution`, `shiftDistance_distribution_le_valMinAbs`, `convolutionDistance_le_conditionalShiftCost` | Implemented as infinite-support `PMF`s with integer standard deviation `αq`; no identification with a finite executable sampler |
| Scalar error convolution lifts to IID vectors | `FormalProof4FHE.SharedRandomness.vectorErrorConvolution_of_scalar` | Implemented |
| Shared-randomness LWE hardness, Theorem 6 of ePrint 2023/979 | `FormalProof4FHE.SharedRandomness.zmod_advantage_eq_batch` | Implemented |
| Exact batch-LWE sample restriction/monotonicity | `FormalProof4FHE.LWE.sampleRestriction_advantage_eq` | Implemented for arbitrary embedded secret distributions; exact equality after dropping any prefix of columns |
| Fixed-affine self-key messages in direct fresh LWE rows | `FormalProof4FHE.LWE.AffineCircular.advantage_eq_lwe`, `hardAgainst_of_lwe` | Implemented; simultaneous coefficient/output translation gives exact ordinary batch-LWE advantage with no hybrid loss |
| Direct multi-key affine KDM/circular hints | `FormalProof4FHE.LWE.MultiKeyAffine.derivedKeySampler_evalDist`, `transformTranscript_real`, `advantage_eq_batch`, `hardAgainst_of_batch` | Implemented for any fixed number of equal-dimension binary keys and affine functions of the entire key tuple. The master-mask coupling yields exactly independent keys; a triangular transcript permutation gives exact equality with one ordinary batch-LWE problem on `users * samples` rows, proving the direct 1-cycle, 2-cycle, and affine-clique baseline without a hybrid loss |
| Power-of-two packed linear circular RLWE | `TFHE.PackedLinearCircularRLWE.assemble_sampleSplitSecret_evalDist`, `transformTranscript_real`, `advantage_eq_binarySecretRLWE`, `gadgetAdvantage_eq_binarySecretRLWE` | Implemented exactly at modulus `2^ell`. Independent coefficient bit planes pack bijectively to a uniform ring secret. A triangular challenge/body permutation inserts arbitrary fixed ring-linear functions of every plane and changes the encryption key from the hidden low plane to the packed key, preserving every error and both game branches. Canonical powers-of-two gadget encryptions of all planes plus any number of zero rows therefore have exactly one ordinary binary-secret RLWE advantage. This is the ring-linear PKC-2024 baseline; it assumes binary-secret RLWE at the source and does not cover native TFHE's degree-two scalar-bit/ring-bit mask blocks. |
| Independent affine IKSK messages reduce to encryption-key LWE | `FormalProof4FHE.SharedRandomness.KeySwitching.affineIKSK_advantage_eq_lwe` | Implemented as one correlated whole-batch shift; no per-entry hybrid loss |
| Shared-randomness IKSK introduces no assumption beyond full independent IKSK | `FormalProof4FHE.SharedRandomness.KeySwitching.sharedIKSK_advantage_eq_fullIndependent`, `sharedIKSK_hardAgainst_of_fullIndependent` | Implemented; exact real/uniform suffix projection, exact advantage equality, and lossless transfer of any full-IKSK bound for reduction-closed adversary classes |
| Two IKSK-pair projection comparison | `FormalProof4FHE.SharedRandomness.KeySwitching.twoPairProjection_advantage_eq` | Implemented for independently sampled heterogeneous component views with no factor-two hybrid loss; BRKs excluded |
| Shared IKSK under a block-binary retained key | `FormalProof4FHE.SharedRandomness.KeySwitching.blockBinarySharedIKSK_advantage_eq`, `blockBinarySharedIKSK_advantage_le_of_ordinaryLWEBounds_nonlinear` | Implemented; lossless IKSK-to-block-binary-LWE equality composed with the strongest checked analytic bound |
| Nested ring-key BRK conversion | `TLWE.phase_extendCiphertext`, `TGSW.rowError_assembleExtension_prefix`, `rowError_assembleExtension_suffix`, `rowError_extendWithKeySwitch_suffix`, `tvDist_convertView_le`, `tvDist_convertView_bind_le`, `Native.tvDist_realDerivedTarget_zero_le_sourceCircular` | Implemented for `S_target = S_source || S_suffix`. Source rows are extended with zero suffix masks; a ring-valued suffix KSK under `S_source` and a supplied gadget decomposition generate exactly the missing target TGSW suffix blocks. The derived target real/zero distance is bounded losslessly by the source one-circular BRK-plus-KSK distance through deterministic data processing, including after any common randomized evaluator or distinguisher. This is the intended `BRK(messages,S_source) -> BRK(messages,S_target)` construction. It does not claim the fresh native target-BRK distribution. Its ring KSK is not the standard scalar TFHE KSK; using only the latter still needs an LWE-to-GLWE packing theorem. |
| Full-target-message nested-ring TFHE security | `SharedRandomnessTargetMessages.targetMessages_source`, `targetMessages_suffix`, `suffixOnlyMessages_source`, `suffixOnlyMessages_suffix`, `tvDist_continuation_eq_sourceTargetMessageCircular`, `AdaptiveReduction.extractedTargetTape_evalDist_eq_batchEncrypt`, `convertView_fixedReal_evalDist`, `AdaptiveBRKCircLWE.realGame_evalDist_eq_realAdaptiveGame`, `circularLweAdvantage_eq_monomialCircularLweAdvantage`, `uniformViewGame_probOutput_true`, `abs_signedAdvantage_realAdaptive_le_monomialCircularLwe_add_moduleLwe` | Implemented for the exact fixed-message arrow `BRK(KeyExtract(S_target),S_source) -> derived BRK(KeyExtract(S_target),S_target)`, where `S_target = S_source || S_suffix`. The source and suffix coordinate lemmas prove the literal prefix relation inside the unchanged target-message vector. Adaptive encryption and sample extraction both use `KeyExtract(S_target)`, so no scalar shrinking KSK is silently introduced. For positive ring degree and one common ring-error sampler, the strongest query-bounded theorem contains exactly one public degree-two monomial target-message-BRK-versus-uniform-BRK CircRLWE term and one ordinary same-source-secret blocked module-RLWE term. The monomial equality is lifted through the complete correlated extension table, query tape, and arbitrary public continuation; it is not merely a fixed-row normal form. The module-RLWE term reaches an exactly fair fully uniform endpoint, so no separate zero-BRK endpoint remains. Ordinary RLWE is not claimed to prove the monomial circular term. |
| Exact source-prefix CircRLWE/KDM formulation | `PrefixCircLWE.kdmAdvantage_eq_sourcePrefixCircularAdvantage`, `sourcePrefixCircularAdvantage_le_circularLwe_add_referenceLwe`, `publicReferenceLweAdvantage_le_two_moduleLwe`, `publicSourcePrefixCircularAdvantage_le_circularLwe_add_two_moduleLwe`, `sourceCoordinate_crossMonomial_eq_self`, `suffixCoordinate_crossMonomial_eq_independent`, `generateSourceBootstrappingKey_evalDist_eq_monomial`, `searchSuccess_le_circularLwe_add_uniformRecovery` | Implemented for the corrected full-target-message source boundary. The real challenge is the complete source BRK, the reference branch zeros only source-prefix messages, the uniform branch has the same carrier, and the correlated real ring-extension table is retained throughout. For the actual public FHE continuation, the reference-versus-uniform branch is now reduced to two ordinary blocked module-RLWE advantages; it is not retained as a second circular assumption. At fixed keys, the native challenge has exactly the degree-two monomial presentation: source coordinates are same-key monomials while suffix coordinates use an independent suffix coefficient. The exact public recovery endpoint is exposed for a PKC-2024-style search-to-decision construction. No reduction of the remaining real-versus-uniform native CircRLWE term from ordinary RLWE is claimed. |
| Public BRK CircRLWE boundary for adaptive TFHE | `AdaptiveBRKCircLWE.kdmAdvantage_eq_sourceTargetMessageCircularAdaptiveAdvantage`, `problem_sampleReal_evalDist_eq_monomialProblem`, `realGame_evalDist_eq_monomialRealGame`, `circularLweAdvantage_eq_monomialCircularLweAdvantage`, `monomialCircularLweAdvantage_eq_prefixCircularLweAdvantage`, `monomialSearchSuccess_le_circularLwe_add_uniformRecovery`, `monomialCircularLweAdvantage_le_narrowSearch_add_reductionLoss`, `abs_signedAdvantage_realAdaptive_le_narrowMonomialSearch_add_reductionLoss_add_moduleLwe`, `hardAgainst_of_monomialCircularLwe_and_moduleLwe` | Implemented as the BRK-oriented public FHE statement. The challenge is `BRK(KeyExtract(S_target),S_source)`; the real ring-extension table and query-counted zero-message tape under `KeyExtract(S_target)` are correlated auxiliary input. The public distinguisher derives the target-ring BRK and receives neither nested secret. The honest real branch is exactly equal, first at every nested key and then for the complete public game, to the explicit degree-two monomial sampler; the uniform branch and all auxiliary material are unchanged. This advantage is also exactly the earlier PKC-style prefix problem instantiated with the adaptive-tape continuation. A separate exact-search endpoint gives its solver the complete `(BRK, extension, tape)` view and retains that auxiliary material at the uniform-BRK recovery baseline. Same-distribution and narrow-search/widened-decision reduction interfaces compose any checked shifted-evaluation/guess-and-check certificate directly into the adaptive TFHE theorem, leaving exact nested-key search, the certificate loss, and one ordinary module-RLWE term. Constructing the native certificate remains the research obligation. |
| Common exact search problem for BRK-first and tape-first circular games | `AdaptiveBRKCircLWE.SearchEquiv.sampleBootstrapFirstMonomialView_evalDist_eq_tapeFirst`, `monomialSearchGame_evalDist_eq_tapeFirstSearchGame`, `monomialSearchSuccessProbability_eq_tapeFirst`, `realSearchHardAgainst_monomial_iff_tapeFirst`, `abs_signedAdvantage_realAdaptive_le_tapeFirstSearch_add_reductionLoss_add_moduleLwe`, `hardAgainst_of_tapeFirstSearch_reduction_and_moduleLwe` | Implemented exactly. The BRK-first view `(BRK,(extension,tape))` and direct FHE tape-first view `(tape,(BRK,extension))` have the same honest law after public reassociation, sampler commutation, and the exact native/monomial BRK equality. Public solver conversions are inverse, their recovery probabilities are equal, and real-valued search hardness is equivalent for reduction-closed solver classes. The BRK-first end-to-end theorem can therefore consume the already established tape-first nested-key search problem directly; there is one circular search obligation, not two differently ordered assumptions. The real/uniform decision endpoints remain different, so a native shifted-evaluation certificate is still required. |
| Asymptotic common-search TFHE security | `AdaptiveBRKCircLWE.SearchEquiv.Asymptotic.securityGame_advantage_le_tapeFirstSearch_add_loss_add_moduleLWE`, `secureAgainst_of_tapeFirstSearch_reductionLoss_and_moduleLWE` | Implemented for full security-parameter families with polynomial query-count witnesses and separate narrow-search/widened-decision ring-error samplers. The family-level compiler returns a checked BRK-decision-to-tape-first-search reduction at every parameter, while its explicit loss is measured as its own security game. Negligible exact nested-key recovery, negligible compiler loss, and ordinary blocked module-RLWE security imply negligible adaptive TFHE advantage under explicit efficiency-class closure. This is the PKC-style asymptotic composition theorem, not a construction of the remaining native nonlinear shifted evaluator. |
| Direct public FHE CircLWE for the full-target game | `AdaptiveCircularLWE.secretAction_evalDist`, `ShiftedViewEvaluator.randomizedView_tvDist_freshWideView_le`, `realGame_evalDist_eq_realAdaptiveGame`, `uniformGame_evalDist_eq_uniformTapeGame`, `uniformTapeGame_probOutput_true`, `abs_signedAdvantage_realAdaptive_eq_circularLwe`, `searchSuccess_le_circularLwe_add_uniformRecovery`, `abs_signedAdvantage_realAdaptive_le_narrowSearch_add_reductionLoss` | Implemented as the direct circular-security statement used by FHE: the real source BRK and correlated source-to-target extension table remain public, while the query-counted zero-message tape under `KeyExtract(S_target)` is challenged against uniform. The compiled distinguisher receives only `(tape, BRK, extension)`, never either nested secret. For every query-bounded adversary, its absolute honest adaptive TFHE IND advantage is exactly this public CircLWE advantage. Independent complete XOR masks randomize `(S_source,S_suffix)` to an exactly fresh pair. The specialized shifted-view interface requires a public evaluator/smudger for the complete view and charges its pointwise TV error only once. Same-noise and narrow-search/widened-decision theorems reduce TFHE advantage to exact nested-key recovery plus the explicit reduction loss. Constructing the native shifted evaluator remains open; the paper's vector-LWE result does not supply the ring-specific transform. The one-coordinate candidate/guess-check implication conditional on such an evaluator is implemented below. |
| Exact tape lift and rank-one global-complement shifted view | `AdaptiveCircularLWE.targetMessages_act`, `transformTargetTape_sampleTargetTape_evalDist`, `ShiftedEvaluationMaterialEvaluator.completeViewDistance_le`, `transformSourceBootstrappingKeyMessages_generate_evalDist`, `transformRingExtensionGlobalComplement_centeredBinomial_evalDist`, `transformCompleteViewGlobalComplement_tvDist_le`, `transformCompleteViewGlobalComplement_discreteGaussian_tvDist_le` | Implemented for the corrected nested-key view. Every coefficientwise nested XOR induces exactly the corresponding scalar XOR of `KeyExtract(S_target)`, so a BRK/extension-only evaluator lifts to the complete query-counted view with no tape loss and no scalar-noise widening. Centered-binomial noise also permits exact public transport of the changed BRK plaintext vector before shifting its ring key. For rank-one source GLWE, global complementation of both nested key blocks transports the ring-extension table exactly under any negation-symmetric noise. Combining that identity with the exact tape action leaves only `targetScalarDimension` times the established rank-one BRK complement-shear distance. The certified discrete-Gaussian specialization bounds this by the explicit `levels * degree * scalarLinearShiftBound` envelope. The remaining shifted-evaluation obligation is now the normalized nonconstant relative mask, not the anchor/global complement, tape, extension table, or one-coordinate guess/check algebra. |
| Unique relative/anchor decomposition and complete-view compiler | `AdaptiveCircularLWE.relativeGlobalMaskEquiv`, `relativeThenGlobalAct_uniform_evalDist`, `scalarAffineXorTransport_liftRelativeSource_iff_trivial`, `RelativeEvaluationMaterialEvaluator.completeRelativeDistance_le`, `relativeThenGlobalDistance_le`, `toRelativeThenGlobalViewRandomization`, `toRelativeThenGlobalViewRandomization_error` | Implemented exactly for rank-one source GLWE. Every complete source/suffix XOR mask is uniquely a normalized relative mask with its first source coefficient fixed to zero plus one Boolean global-complement anchor. Uniform sampling of those two pieces sends every fixed nested key to the exact fresh nested-key law. Any evaluator for the normalized-relative `(BRK, extension)` material lifts across the complete adaptive target tape without additional loss, composes with the checked anchor transform, and yields the full PKC-style `ViewRandomization`. Its error is exactly budgeted as `relativeError + globalComplementViewError`; the latter already has centered-binomial and certified discrete-Gaussian bounds. The direct PKC vector-LWE key shift is formally ruled out for every nontrivial normalized source-relative XOR mask at modulus greater than two: scalar-affine ring transport exists iff all retained source-mask coefficients are false. This is a compiler and a method boundary, not a construction of the remaining nonlinear evaluator; its one-coordinate guess/check consequence is implemented below. |
| Additive rank-one TGSW/BRK key-shift boundary | `SecretRandomization.additiveShiftTGSW_batchAssemble`, `rankOneAdditiveShiftChallenge_uniform_evalDist`, `rankOneAdditiveShiftNoiseInvariant_uniform`, `additiveShiftTGSW_encrypt_tvDist_le`, `additiveShiftBootstrappingKey_generate_evalDist`, `additiveShiftBootstrappingKey_generate_tvDist_le`, `additiveShiftBootstrappingKey_masked_zmod_two_evalDist` | Implemented exactly and quantitatively. Ordinary public LWE body translation followed by the row shear `(maskRow,bodyRow) ↦ (maskRow-delta*bodyRow,bodyRow)` maps a rank-one native TGSW encryption of the same message from `s` to `s+delta`. The challenge action is bijective and the sole statistical change is the matching error shear. Exact shear-invariant and explicit TV-distance versions lift through every independent BRK entry. At coefficient modulus two, arbitrary binary XOR is additive and therefore gives an exact complete-BRK transport under the stated noise invariance. This proves that TGSW gadget phases are not the direct PKC obstruction. At practical `q > 2`, nonconstant coefficientwise XOR is not an additive ring shift, so the normalized nonlinear evaluator remains open; the modulus-two specialization is a diagnostic security boundary rather than a correctness-bearing TFHE instantiation. |
| Complete characteristic-two relative material randomizer | `RLWE.CenteredBinomial.sampler_two_evalDist_eq_uniform`, `AdaptiveCircularLWE.transformRingExtensionKeyTwo_generate_evalDist`, `transformRelativeKeyShiftMaterialTwo_sample_evalDist`, `characteristicTwoRelativeKeyShiftMaterialEvaluator`, `characteristicTwoRelativeThenGlobalViewRandomization_error` | Implemented with exact zero loss. Any positive centered-binomial width modulo two gives a uniform coefficient and hence a uniform ring error, discharging the additive and complement shears. Public additive source-key transport and suffix gadget-message translation exactly update the ring-extension table. Thus the full normalized BRK-plus-extension arrow, adaptive tape, and global anchor instantiate the fresh-key view randomizer with error zero. This validates the complete reduction interface but is deliberately non-practical: the noise is already uniform and carries no TFHE correctness margin, while coefficientwise XOR ceases to be an additive ring shift at practical moduli. |
| Exact BRK message normalization and relative ring-key-shift core | `AdaptiveCircularLWE.transformEvaluationMaterialRelativeMessages_sample_evalDist`, `RelativeKeyShiftMaterialEvaluator.evaluateFromReal_distance_le`, `toRelativeEvaluationMaterialEvaluator`, `toRelativeThenGlobalViewRandomization_error` | Implemented as an exact reduction for centered-binomial BRK noise. For `S'` obtained from `S` by a normalized relative mask, public BRK plaintext toggling changes the intermediate distribution exactly to `(BRK(KeyExtract(S'),S_source), Ext(S_suffix,S_source))`. The remaining certificate has the explicit target `(BRK(KeyExtract(S'),S'_source), Ext(S'_suffix,S'_source))`; no TFHE source/target key is renamed as a randomizer state. The exact first hop contributes zero TV loss, and a certificate with error `epsilon` yields the full fresh-key view randomizer with budget `epsilon + globalComplementViewError`. Constructing this nonlinear current-to-shifted ring-key evaluator remains open; the next row completes the candidate and probabilistic guess/check layers around that explicit endpoint. |
| Exact encryption-key boundary for the native shifted-candidate CMux | `ShiftedCandidateKeyChangeBoundary.phase_target_eq_phase_source_add_keyChangeDefect`, `rowError_target_eq_rowError_source_add_keyChangeDefect`, `phase_assemble_rankOne_uniform_at_target_of_mul_bijective`, `rankOneTargetPhaseVector_uniform_of_mul_bijective`, `rankOneMaskPhaseView_not_surjective`, `rotationMonomial_mul_bijective`, `embedBinaryPolynomial_sub_flipBinaryCoefficient`, `rankOneTargetPhaseVector_uniform_after_binaryCoefficientFlip`, `rowError_selectBootstrappingKey_correct_at_target`, `correctOutputKeyChangeCompatible_iff`, `rowError_applyCorrectSelectionSequence_at_target_iff` | Implemented exactly. Reinterpreting a fixed TGSW row under a target ring secret adds the dot product of the source-minus-target secret with the row's homogeneous mask. Therefore the concrete correct-candidate CMux has target-key error equal to its checked same-key residual plus an explicit `tgswKeyChangeDefect`; retaining the same residual is equivalent to that defect being zero at every row. The same necessary-and-sufficient condition holds after any finite sequence of correct-coordinate selections, so sequential CMux composition is not by itself the missing whole-material key-shift theorem. For rank one, a uniform source mask makes the target phase uniform whenever multiplication by the key difference is bijective. This now holds jointly for an arbitrary complete vector of independently masked rows, with no union bound. The binary-flip identity gives the corresponding `+X^i` or `-X^i` signed monomial and hence exact joint phase uniformity. However, the retained mask/phase map is formally non-surjective over every nontrivial ring with at least one row: uniform target phases are only a marginal, while the public transcript lies on their deterministic mask graph. This is not a no-go theorem for computational RLWE hiding, nonlinear cancellation, or smudging; it prevents marginal phase uniformity from being used as a public-view simulation. |
| Candidate-source circularity audit | `Encryption.Adaptive.PublicAuxiliaryInputCircular.Search.PairedRecovery.CoordinateRecovery.coordinateSource_context_evalDist_eq_realPublicView` | Implemented exactly. Forgetting the hidden coordinate from the source consumed by every averaged augmented candidate transformer gives the complete real public CircLWE view—real monomial BRK, real KSK, and bounded input tape—exactly. Thus the current evaluator chain is a sound native CircLWE search-to-decision reduction, but it does not construct that source from ordinary RLWE. Closing TFHE circular security from standard assumptions still requires a simulator/reduction for this real source; the new whole-batch phase-marginal theorem alone does not provide one. |
| Exact target-tape candidates and one-coordinate PKC guess/check | `randomizeTargetTapeCandidate_correct_evalDist`, `randomizeTargetTapeCandidate_wrong_evalDist`, `transformTargetTape_uniform_evalDist`, `RelativeEvaluationMaterialEvaluator.relativeThenGlobalUniformDistance_le`, `evaluateCandidateView_correct_tvDist_le`, `evaluateCandidateView_wrong_tvDist_le`, `freshDecisionAdvantage_eq_publicAdvantage`, `freshDecisionAdvantage_sub_errors_le_orientedGap`, `coordinateRecoveryGame_successProbability_publicAdvantage_lowerBound` | Implemented exactly around the explicit relative key-shift endpoint. Candidate-dependent public shifts preserve every row of the real target-key tape for the correct extracted-key bit and make the entire tape independently uniform for the wrong bit, retaining the real BRK and extension material in both cases. The relative/anchor compiler transports real and uniform branches with the same error `epsilon = keyShiftError + globalComplementViewError`. For every public direct-CircLWE distinguisher, canonical orientation and the checked binary guess/check lemma give an executable coordinate predictor with success at least `(1 + publicAdvantage - 2 * epsilon) / 2`. This closes the probabilistic one-coordinate PKC layer, not the nonlinear native ring-key-shift construction. Shared-context amplification cannot be inferred from this averaged law alone. |
| Whole nested-key assembly and conditional adaptive TFHE bound | `targetMessagesEquiv`, `targetCoordinateFailureProbability_eq_coordinateRecoveryGame`, `targetWholeKeyFailure_le_sum_coordinateFailure`, `one_sub_sum_targetCoordinateError_le_targetNestedSearchSuccess`, `publicAdvantage_le_targetNestedSearchSuccess_add_fullRecoveryLoss`, `toTargetCrossReduction`, `abs_signedAdvantage_realAdaptive_le_targetNestedSearch_add_fullRecoveryLoss` | Implemented as a one-shot finite-coordinate reduction. All coordinate testers run on the same immutable narrow public view; exact marginal identities and a finite union bound recover both nested ring-key blocks without assuming independent coordinate events. The cross-distribution certificate maps a wide direct-CircLWE distinguisher to this narrow exact-recovery solver and charges the sum of the one-shot errors. The existing adaptive-security equality then yields a concrete conditional TFHE inequality. This sum is generally too large at cryptographic dimensions, so the theorem is structurally complete but not yet an asymptotically useful removal of circular security. Sound repeated amplification needs an additional conditional-fiber law or threshold/bad-fiber analysis. The nonlinear relative ring-key-shift evaluator remains the primary construction-level research obligation. |
| Prefix-message nested-ring adaptive TFHE variant | `SharedRandomnessNestedRing.keyExtract_appendRingSecret_source`, `tvDist_continuation_eq_sourceOneCircular`, `sourceContinuationAdvantage_le_uniformError`, `abs_signedAdvantage_realAdaptive_le_sourceOneCircular_add_zero`, `abs_signedAdvantage_realAdaptive_uniformBootstrap_uniformInput_eq_zero`, `abs_signedAdvantage_publicEvaluation_uniformBootstrap_uniformInput_eq_zero` | Implemented as a separate complete cloud-key and adaptive encryption/evaluation game. The scalar key is `KeyExtract(S_source)`, the public BRK is derived under `S_source || S_suffix`, the scalar sample-extraction KSK contains only the suffix coefficients, and the ring extension KSK is consumed during key generation. The whole target-BRK replacement is exactly one source self-BRK replacement under arbitrary secret-dependent continuation. Adaptive IND advantage is bounded by that one-circular term plus the explicit BRK-zero endpoint; public FHE evaluation adds no term. Uniform source-BRK and fresh-input errors give exact zero advantage for arbitrary extension/KSK errors, proving confidentiality but not correctness. For narrow centered-binomial/discrete-Gaussian errors, the source self-BRK and the BRK-zero joint ring/scalar extracted-secret endpoint remain computational obligations; they must not be split into independent RLWE and LWE assumptions without a sample-extraction reduction. |
| Shared-randomness TFHE coefficient-nesting variant | `TFHE.Native.SharedRandomnessOneCycle.sampleRingSecret_prefix_suffix_evalDist`, `generateBootstrappingKey_eq_native_prefix_under_master`, `realCloudKeyView_eq_prefixUnderMaster`, `sharedKeySwitchAdvantage_eq_lwe`, `realCloudKeyView_evalDist_eq_selfMonomial`, `offDiagonalBinarySelfProduct_not_affine`, `AuxiliaryInput.oneCircularAdvantage_le_circularLwe_add_zeroLwe`, `oneCircularHardAgainst_of_circularLwe_and_zeroLwe`, `realSecretContinuationGame_uniformRingError_evalDist_eq_bootstrapZero`, `secretContinuationAdvantage_le_uniformRingError`, `secretContinuationHardAgainst_of_ringError_close_uniform` | Implemented as a separate security-only coefficient-nesting variant. Its BRK source scalar key is `prefix(S)` of its target ring encryption key `S`, so its native circular object is `BRK_S(prefix(S))` versus `BRK_S(0)`. This is not the nested ring-key conversion in the preceding row. The suffix-only KSK reduces losslessly to ordinary binary-secret LWE. Distinct-coordinate Boolean products with nonzero gadget are formally non-affine. Uniform ring-row errors erase the real/zero BRK distinction exactly, but uniform/near-uniform error does not provide useful TFHE correctness; standard narrow-noise circular security remains open. |
| End-to-end one-time confidentiality of shared-randomness one-cycle TFHE | `TFHE.Encryption.SharedRandomnessOneCycle.realGame_uniformRingError_evalDist_eq_independent`, `independentUniformBootstrapGame_evalDist_eq_jointLwe_game0`, `jointLweReduction_game1_probOutput_true`, `abs_signedAdvantage_real_uniformRingError_eq_jointLwe`, `abs_signedAdvantage_real_le_ringErrorDistance_add_jointLwe`, `abs_signedAdvantage_real_le_ringErrorDistance_add_batchLwe_of_same_noise` | Implemented exactly for the security-only variant. Uniform BRK errors make the real self-circular BRK independent of the master key. The master secret then splits into an independent prefix encryption key and suffix message key; every suffix-KSK row and the adaptive input row form one heterogeneous two-block binary-secret LWE transcript. Thus honest one-time IND advantage is at most `BRKrowCount * TV(ringError, uniform) + Adv_jointLWE`. Equal KSK/input noises flatten losslessly to ordinary batch LWE on `suffixDimension * keySwitchLevels + 1` samples. The result proves confidentiality, not usable evaluation correctness, in the wide-noise regime |
| Reusable-key adaptive confidentiality of shared-randomness one-cycle TFHE | `TFHE.Encryption.Adaptive.SharedRandomnessOneCycle.sourceReduction_isQueryBoundP`, `evalDist_uniformTranscript_runFromTranscript_eq_online`, `uniformAdaptive_probOutput_true`, `independentUniformBootstrapGame_evalDist_eq_jointLwe_game0`, `abs_signedAdvantage_real_uniformRingError_eq_batchLwe_of_same_noise`, `hardAgainst_uniformRingError_of_batchLwe_same_noise`, `hardAgainst_of_ringError_close_uniform_and_batchLwe_same_noise`, `abs_signedAdvantage_publicEvaluation_le_ringErrorDistance_add_batchLwe` | Implemented exactly for a sequential query-bounded encryption oracle reusing one hidden bit and one shared cloud key. Later message pairs may depend on prior ciphertexts. An eager tape supplies exactly `queryCount` input rows; boundedness makes it equivalent to the online oracle, and the uniform tape is bit-independent. Honest adaptive advantage is at most `BRKrowCount * TV(ringError, uniform) + Adv_jointLWE`; equal KSK/input noises yield ordinary binary-secret batch LWE on `suffixDimension * keySwitchLevels + queryCount` rows. With exactly uniform BRK error, the full advantage equals the ordinary batch-LWE advantage, and a quantified adversary-class theorem proves reusable-key security from batch-LWE hardness alone, without a circular/KDM premise. Public deterministic evaluation is explicitly compiled with the same query count and no extra security term. Correctness in the wide-noise regime is not claimed |
| Concrete characteristic-two centered-binomial confidentiality endpoint | `TFHE.Encryption.Adaptive.SharedRandomnessOneCycle.CenteredBinomialTwo.ringError_tvDist_uniform_eq_zero`, `abs_signedAdvantage_real_le_batchLwe_of_same_noise`, `abs_signedAdvantage_publicEvaluation_le_batchLwe_of_same_noise`, `hardAgainst_of_batchLwe_same_noise` | Implemented exactly. For every positive centered-binomial width, the native IID ring-error sampler at coefficient modulus two is proved exactly uniform. Substitution into the reusable-key adaptive shared-randomness experiment removes the circular/KDM term completely: ordinary query-counted binary-secret batch-LWE hardness alone proves confidentiality, including after arbitrary deterministic public evaluation. This is an executable security-only endpoint, not a correct TFHE parameter set, because uniform error modulo two removes the decryption and bootstrapping noise margin |
| Narrow-noise one-circular security of shared-randomness TFHE | `TFHE.Native.SharedRandomnessOneCycle.AuxiliaryInput.sampleReal_evalDist_eq_selfMonomial`, `kdmAdvantage_eq_secretContinuationAdvantage`, `secretContinuationAdvantage_le_circularLwe_add_zeroLwe`, `TFHE.Encryption.Adaptive.SharedRandomnessOneCycle.CircularSecurity.abs_signedAdvantage_real_le_oneCircularKdm_add_zeroBootstrapLwe_add_batchLwe`, `hardAgainst_of_oneCircularKdm_zeroBootstrapLwe_and_batchLwe_same_noise`, `Asymptotic.CircularSecurity.implementationSecurityGame_advantage_le_oneCircularKDM_add_zeroBootstrapLWE_add_batchLWE`, `implementationSecureAgainst_of_oneCircularKDM_zeroBootstrapLWE_and_batchLWE`, `implementationEvaluationSecureAgainst_of_oneCircularKDM_zeroBootstrapLWE_and_batchLWE`, `implementationSecurityGame_advantage_le_circularLWE_add_batchLWE`, `implementationSecureAgainst_of_circularLWE_and_batchLWE` | Implemented finitely and asymptotically as exact conditional theorems for arbitrary finite ring noise, so centered-binomial or certified discrete-Gaussian narrow errors may be used without a closeness-to-uniform premise; explicit family constructors are provided for both. The primary KDM endpoint now uses the literal native game `BRK_S(prefix(S))` versus `BRK_S(0)` under the same complete master key, retaining the suffix-only KSK and adaptive tape. It separates the non-circular zero-message-BRK versus uniform-BRK encryption branch and one ordinary binary-secret batch-LWE term. The alternative equivalent-modulo-zero-security endpoint uses native real-versus-uniform CircLWE directly. Public deterministic evaluation adds no term in either presentation. The real BRK is exactly the degree-two self-monomial distribution; neither theorem derives its off-diagonal quadratic hardness, or the nested zero-encryption branch, from ordinary LWE/RLWE. |
| Shared-randomness one-cycle circular search endpoint | `TFHE.Native.SharedRandomnessOneCycle.AuxiliaryInput.Search.game_eq_nativeRealSecretContinuationGame`, `fixedSecretRealView_evalDist_eq_selfMonomial`, `probOutput_fullyUniformRecoveryGame_true`, `uniformRecoveryGame_evalDist_eq_keySwitchSearchExperiment`, `keySwitchSearch_success_le_ordinaryPrefixSearch`, `successProbability_le_circularLwe_add_ordinarySearchLWE` | Implemented exactly. A public solver receives the native self-circular BRK and real suffix-only KSK and must recover the complete master key. The real game is exactly the native secret-continuation distribution and its fixed-secret BRK is the explicit quadratic self-monomial view. At the uniform-BRK endpoint, recovery is exactly affine shared-KSK search LWE; a checked reduction bounds pair recovery by conventional binary-secret batch search LWE under the prefix key. Replacing both public components by uniform gives exact recovery probability `2^-(prefixDimension + suffixDimension)`. This localizes the missing PKC-2024-style step to public shifted-function evaluation/randomization of the real one-key BRK; it does not claim that this evaluator follows from ordinary RLWE |
| Full-master randomization, algebraic boundary, and exact correlated complement noise | `SecretRandomization.maskedRingSecret_uniform_evalDist`, `oneCycle_searchSecretLaw`, `scalarAffineXorTransport_iff_constant`, `relativeBinarySecretEquiv_uniform_evalDist`, `relativeGlobalAction_uniform_evalDist`, `globalComplementKeySwitchKey_generateOneCycle_evalDist`, `rankOneComplementNoiseDistance_le_mul_addShiftDistance`, `globalComplementEvaluationKeyPair_generate_tvDist_le`, `rankOneComplementNoiseDistance_discreteGaussian_le`, `involutiveSymmetrization_invariant`, `TGSW.encryptWithErrorVector_evalDist_eq_direct`, `rankOneShearSymmetrizedIIDErrorVector_invariant`, `globalComplementEvaluationKeyPair_shearSymmetrized_evalDist`, `centeredBinomialShearErrorVector_cInfNorm_le`, `globalComplementEvaluationKeyPair_centeredBinomialShear_evalDist`, `RelativeThenComplementEvaluator.viewDistance_le`, `RelativeThenComplementEvaluator.toViewRandomization`, `sampleCenteredBinomialShearEvaluationKeyView_complement_evalDist`, `transformKeySwitchSourceTarget_generate_evalDist`, `transformOneCycleKeySwitchKey_centeredBinomial_evalDist`, `evaluateCenteredBinomialShearRelativeView_tvDist_le`, `centeredBinomialShearViewRandomizationOfBootstrappingRelative_error`, `centeredBinomialShearErrorVector_negationInvariant`, `transformBootstrappingKey_relativeMessage_evalDist`, `evaluateCenteredBinomialShearRelativeMasterShift_tvDist_le`, `centeredBinomialShearViewRandomizationOfRelativeMasterShift_error`, `no_uniform_viewRandomization_of_scalarAffineXorTransport` | Implemented exactly and quantitatively. Uniform coefficientwise XOR gives a fresh complete binary master key while preserving the shared prefix/suffix geometry. At `q > 2`, scalar-affine transport permits exactly identity and global complement, so a nonlinear evaluator must randomize the normalized `N-1`-bit relative key. The surviving complement bit lifts through the complete evaluation key. The suffix-only KSK is exact under negation-symmetric scalar noise; rank-one TGSW conjugation maps errors by `(e_mask,e_body) ↦ (e_mask+d*e_body,-e_body)`. For ordinary IID errors, TGSW/BRK/joint TV loss is explicitly bounded by the shear defect, with a conservative certified discrete-Gaussian endpoint. A new exact alternative orbit-averages any complete error-vector sampler with its sheared image. The resulting correlated distribution is exactly invariant, structured TGSW remains exactly equivalent to direct gadget-phase rows, and the full BRK+KSK complement law has zero loss. Instantiating the base and KSK errors with centered binomial gives an unconditional exact theorem; every correlated row has norm at most `eta + ringDegree * eta`. This modifies standard IID TFHE noise but avoids uniform errors. The relative-then-complement composition yields the complete fresh-master-key `ViewRandomization`. Moreover, selective source-row negation plus gadget correction and target-key transport handle every arbitrary master mask on the suffix KSK exactly. Factoring the fixed-secret view into independent BRK and KSK marginals proves that any BRK-only relative evaluator with error `epsilon` gives both the complete relative view and full fresh-key randomization with the same error. Complete negation invariance of the correlated error vector also makes every public BRK plaintext-bit toggle exact. For current master `S` and shifted master `S'`, the internal compiler first obtains `BRK_S(prefix(S'))` and then requires a master-shift evaluator producing `BRK_S'(prefix(S'))`. These are two randomizer states, not TFHE source/target keys. The actual circular game remains `BRK_S(prefix(S))` versus `BRK_S(0)`, and a separate decision-to-search reduction is still required. |
| Asymptotic shared-randomness one-cycle TFHE security | `TFHE.Encryption.Adaptive.SharedRandomnessOneCycle.Asymptotic.securityGame_advantage_eq_batchLWE`, `secureAgainst_of_batchLWE`, `ringReplacementSecurityGame_advantage_negligible`, `implementationSecureAgainst_of_batchLWE`, `evaluationSecureAgainst_of_batchLWE` | Implemented. Polynomial-query reusable-key advantage with exact uniform BRK errors equals query-counted ordinary batch-LWE advantage pointwise, hence is negligible from batch-LWE security alone. Efficient public evaluation adds no term. For executable near-uniform ring errors, polynomial BRK growth and negligible one-draw total-variation distance give negligible replacement loss and the same conclusion. This is an asymptotic security theorem without a circular/KDM premise; it deliberately does not assert that standard narrow TFHE errors are close to uniform |
| Concrete wide-Gaussian one-cycle and FHE security | `TFHE.SharedRandomnessOneCycle.ConcreteWideGaussian.canonicalCertificate_bound_negligible`, `scaledWindow_negligible`, `circularSmudgingBound_negligible`, `ringErrorGap_negligible`, `kdmSecurityGame_secureAgainst`, `adaptiveKDMSecurityGame_secureAgainst`, `secureAgainst_of_batchLWE`, `evaluationSecureAgainst_of_batchLWE` | Implemented as a complete security-only parameter instantiation. With `q = (2N)^(lambda+1)`, relative Gaussian width `2^lambda`, integer standard deviation/window `q * 2^lambda`, and rounded-ticket denominator `q * (q+1) * 2^lambda`, both the compiler error and modulus-scaled inverse-window term are at most `2^-lambda`. Polynomial BRK dimensions make the literal real-self-BRK one-circular KDM advantage and the per-ring distance from uniform negligible. Ordinary query-counted batch-LWE security alone therefore implies reusable adaptive TFHE confidentiality and confidentiality after arbitrary public deterministic FHE evaluation. No circular/KDM or zero-BRK auxiliary assumption remains. The rounded table is a noncomputable existence witness, and the enormous error is not claimed to satisfy TFHE correctness or practical efficiency. |
| Native TFHE evaluation-key cycle and real/zero-message hybrids | `FormalProof4FHE.TFHE.Circular.CycleSpec`, `circularAdvantage_le_replacements` | Implemented abstractly over native component generators; exactly isolates the contextual TRGSW bootstrapping and direct-TLWE key-switching replacement hops |
| Conditional end-to-end TFHE payload security with circular evaluation keys | `FormalProof4FHE.TFHE.Circular.fullAdvantage_le_circular_add_zeroKey_add_circular`, `fullHardAgainst_of_circular_and_zeroKey` | Implemented; real-cloud-key advantage is bounded by circular replacement on both payload branches plus base payload security with zero-message evaluation keys |
| Unequal two-block LWE sharing one secret | `FormalProof4FHE.LWE.TwoBlock.advantage_eq_batch` | Implemented generically; splitting `m₁ + m₂` ordinary samples into unequal blocks is an exact bijective reduction. A heterogeneous-error variant preserves distinct protocol noise parameters |
| Equal-size parallel LWE batches sharing one secret | `FormalProof4FHE.LWE.ParallelBatch.advantage_eq_batch` | Implemented generically; flattening `blocks` batches of `samples` rows through `finProdFinEquiv` gives exactly one conventional batch of `blocks * samples` rows, preserving real and uniform games without loss |
| Heterogeneous two-block errors related by convolution | `FormalProof4FHE.LWE.TwoBlock.heterogeneous_advantage_eq_batch_of_convolution` | Implemented exactly; if the second scalar error is the first plus a total independent widening sampler, adding IID widening noise to the second block reduces to ordinary batch LWE with the first error sampler and no advantage loss |
| Concrete native finite-modulus TFHE TLWE/TRGSW syntax and cloud-key cycle | `FormalProof4FHE.TFHE.Native.nativeCycleSpec`, `circular_realView_eq_native`, `circular_zeroView_eq_native` | Implemented; native BRK and KSK layouts, binary key sampling, coefficient extraction, real/zero generators, and abstract-cycle instantiation are checked |
| Cloud-key-only native direct-TLWE KSK replacement | `FormalProof4FHE.TFHE.Native.KeySwitchSecurity.keySwitchReplacementAdvantage_le_two_lwe` | Implemented from two ordinary binary-secret batch-LWE advantages through a shared uniform hybrid |
| Adaptive zero-cloud TFHE encryption security | `FormalProof4FHE.TFHE.Encryption.Security.abs_signedAdvantage_zeroCloud_eq_jointLwe`, `abs_signedAdvantage_zeroCloud_eq_batchLwe_of_same_noise`, `abs_signedAdvantage_real_le_bootstrap_add_batchLwe_of_input_convolution` | Implemented; the complete zero-message KSK block and fresh challenge row share one hidden scalar key. Distinct errors give an exact two-noise joint-LWE term; equal errors—or errors related by an explicit convolution—reduce exactly to ordinary batch LWE |
| Contextual native KSK replacement with an adaptive TLWE challenge | `FormalProof4FHE.TFHE.Encryption.Security.keySwitchReplacementAdvantage_le_two_jointLwe`, `abs_signedAdvantage_bootstrapZero_eq_jointLwe` | Implemented; including the challenge row in the same LWE transcript closes the hidden-key correlation. The stronger fair-uniform endpoint pays one joint-LWE advantage |
| Native TGSW normalization to direct gadget-phase module-LWE rows | `FormalProof4FHE.TFHE.TGSW.encrypt_evalDist_eq_directEncrypt`, `Native.BootstrapSecurity.generateBootstrappingKey_evalDist_eq_direct`, `continuationBootstrapReplacementAdvantage_eq_directBilinear` | Implemented exactly; mask translation is bijective, so there is no statistical or hybrid loss. Mask blocks expose bilinear cross-key messages and the last block exposes affine messages |
| Standalone rank-one `RGSW_S(-S)` short-preimage reduction | `TGSW.RingSquare.PreimageCompiler.Full.compileTranscript_uniform_evalDist`, `phase_entry_compileTargets_upper`, `entry_compileTargets_lower`, `advantage_eq_batchLWE`, `rgswMinusSecretAdvantage_eq_actualSquareAdvantage_restore`, `rgswMinusSecretAdvantage_le_actualDistributionGap_add_batchLWE`, `rgswMinusSecretAdvantage_le_of_gap_of_batchLWE` | Implemented as an exact conditional theorem for the genuine narrow-error RGSW distribution. Publicly stripping the lower block leaves gadget-scaled `S^2` upper phases and ordinary zero-message lower rows. For each level, hidden ordinary-RLWE source rows and a public selector produce a body approximation to `g_l S`; translating an independent target mask gives phase `g_l S^2 + e_target + S * sum_i x_i e_i`. The internal source rows are not published, so for every deterministic selector the compiler's uniform branch is exactly uniform; its computational advantage reduces losslessly to ordinary batch RLWE on `levels * sourceCount + rowCount(1,levels)` rows. Public restoration reconnects this result exactly to unstripped `RGSW_S(-S)`. The remaining term is explicitly the total-variation distance between the actual narrow-error square view and the compiler-induced view. No negligible bound is claimed: it still requires an efficient selector that finds sufficiently short inhomogeneous ring-SIS preimages for random RLWE masks and a proof that the correlated induced residual law is close to the native IID error law. Thus ordinary RLWE plus a negligible bound for this named gap proves the standalone circular object, but the gap itself remains the research problem. |
| One-source unit-mask route for `RGSW_S(-S)` | `SingleSourceInverse.selectorSucceeds_of_inverse_mul_mask`, `residual_compileRows`, `norm_residual_compileRows_le`, `unitWeight_uniform_evalDist`, `NativeShortness.probEvent_unitWeight_cInfNorm_le`, `PowerOfTwo.card_units_eq_power_div_two`, `probEvent_levelZeroInverse_cInfNorm_le` | Implemented as an exact diagnostic and quantitative obstruction. If one hidden ordinary-RLWE mask `a` is invertible, weight `g a⁻¹` solves the gadget-preimage equation and produces exact residual `e_target + S(g a⁻¹ e_source)`. The checked norm bound necessarily contains the coefficient norm of `a⁻¹`. Conditioned on `a` being a unit, inversion and multiplication by a fixed unit preserve the uniform unit distribution. In the production ring with power-of-two modulus and power-of-two negacyclic degree, exactly half of all masks are units, but at most `(2B+1)^N` unit weights have centered coefficient norm at most `B`. Therefore the level-zero useful-inverse probability is at most `(2B+1)^N/(q^N/2)`. For narrow `B` this rules out the evident one-source inversion compiler as the missing negligible-gap proof; a genuinely multi-source short inhomogeneous ring-SIS mechanism or a different simulator is still required. |
| Multi-source short-preimage boundary for `RGSW_S(-S)` | `MultiSourceCounting.probEvent_maskCombination_eq_of_isUnit`, `exists_isUnit_weight_of_maskCombination_eq_one`, `probEvent_exists_candidate_le_of_localRing`, `PowerOfTwo.card_boundedWeights_le`, `probEvent_exists_boundedWeights_combination_eq_one_le`, `probEvent_bounded_selector_combination_eq_one_le`, `one_sub_countingRatio_le_probEvent_bounded_selector_failure` | Implemented as an exact information-theoretic bound for the production ring. Local-ring structure forces every solution of `sum_i x_i a_i = 1` to contain a unit weight coordinate. Consequently each fixed candidate vector succeeds against independent uniform masks with probability exactly `1/q^N`, and a union bound over every coefficient vector with `||x_i||∞ ≤ B` gives `Pr[there exists a short preimage] ≤ (2B+1)^(N*m)/q^N`. The same bound now applies directly to every deterministic mask-adaptive selector whose output is bounded on success, and its complementary form proves selector failure probability at least `1 - (2B+1)^(N*m)/q^N`. Thus below the counting threshold the explicit security endpoint cannot close for any such selector, even with unbounded search. Above the threshold, existence is no longer ruled out, but efficient construction is precisely an inhomogeneous Ring-SIS problem. Residual absorption is handled separately by the explicit selector-noise theorem. |
| Binary radius-one preimage existence and selector boundary for `RGSW_S(-S)` | `BinaryPreimageExistence.card_seed_mul_card_input_le_nonempty_mul_add`, `binarySubsetSum_card_input_div_add_le_exists_toReal`, `maskCombination_anchoredBinaryWeight_eq`, `production_binaryMaskCombination_twoPow_div_add_le_existsTarget_toReal`, `production_cInfNorm_anchoredBinaryWeight_le_one`, `production_binaryBoundedPreimage_twoPow_div_add_le_exists_toReal`, `IsCompleteBinarySelector`, `production_completeBinarySelector_uniformMasks_failure_toReal_le_card_div_add`, `production_cInfNorm_binarySelectorWeights_le_one`, `selectorSucceeds_of_completeBinarySelector` | Implemented exactly as an information-theoretic converse above a concrete entropy threshold and an honest algorithmic interface. Reserve one uniform source mask with coefficient one and give each of `m` further masks a binary coefficient. Anchored binary subset sum is two-universal, and a checked second-moment argument proves for every fixed gadget target that at least a `2^m/(2^m+q^N)` fraction of production mask tables has such a preimage. Every resulting coefficient has centered norm at most one, and the existential conclusion is packaged in the same radius-one `BoundedWeights` type consumed by the compiler boundary. A candidate bit-selector that is pointwise complete therefore has failure at most `q^N/(2^m+q^N)` under the compiler's native uniform mask-vector law, always outputs norm-one weights, and discharges the exact `SelectorSucceeds` predicate whenever a binary preimage exists. Hence for `m` exceeding `log₂(q^N)` by a security margin, failure is information-theoretically small and shortness is compatible with the explicit residual bound. No complete selector is asserted to be polynomial time: finding the subset remains an inhomogeneous subset-sum/Ring-SIS search problem, and using classical choice or exhaustive search as a cryptographic selector would be unsound because the finite game layer does not encode runtime. Efficient search is now the isolated missing ingredient on this route. |
| All-level binary-selector security bound for `RGSW_S(-S)` | `BinarySelectorSecurity.sourceChallengeMasks_uniform_evalDist`, `production_challengeSelectors_failure_toReal_le_levels_mul_card_div_add`, `contextSelectors_failure_le_challenge`, `production_rgswMinusSecretAdvantage_centeredBinomial_widenedDiscreteGaussian_le_of_binarySelectors`, `production_rgswMinusSecretAdvantage_centeredBinomial_widenedDiscreteGaussian_le_of_completeBinarySelectors` | Implemented as a conditional finite-game theorem. Each gadget-level slice of the uniform source-challenge matrix is proved exactly uniform. For an arbitrary selector, the theorem charges its actual aggregate failure probability on that public matrix; pointwise completeness is not required. A complete selector additionally gets the explicit union-bound failure `L*q^N/(2^m+q^N)` for `L` levels and `m+1` source rows per level. Binary weights have norm one, so with secret bound `B_s` and centered-binomial width `eta`, the induced shift is `N²*(m+1)*B_s*eta`. The genuine advantage is at most actual selector failure plus `L*N*scalarLinearShiftBound(certificate, N²*(m+1)*B_s*eta)` plus ordinary batch-RLWE advantage under the narrow source-error law. Efficient average-case inversion of the anchored binary subset-sum instance remains the explicit research gap. |
| Asymptotic binary-selector endpoint for `RGSW_S(-S)` | `production_failureFraction_entropyMargin_le_inv_twoPow`, `exhaustiveCompleteBitSelector_isComplete`, `Asymptotic.publicSelectorFailureError`, `rgswSecurityGame_advantage_le_publicSelectorFailure_add_smudging_add_batchRLWE`, `publicSelectorFailureError_negligible_of_complete_entropyMargin`, `EfficientAnchoredBinaryISIS`, `smudgingError_negligible_of_two_pow_window`, `secureAgainst_of_efficientAnchoredBinaryISIS_twoPowGaussian_and_batchRLWE` | Implemented through the exact average-case runtime boundary for arbitrary power-of-two parameter schedules. The schedule `m = kN + lambda` for `q = 2^k` makes the information-theoretic complete-selector failure at most `2^-lambda`; polynomially many gadget levels preserve negligibility. Polynomial layout and induced-shift growth, negligible finite sampler-certificate error, and a certified Gaussian standard deviation at least `2^lambda` make the full residual-smudging term negligible. The generic endpoint packages a public selector with negligible uniform-instance failure and PPT reduction closure. This remains the correct boundary for growing modulus exponent, but the fixed-depth lifting result below now constructs and analyzes a concrete selector without an average-case Ring-SIS premise. |
| Fixed-depth power-of-two lifting selector for `RGSW_S(-S)` | `PowerOfTwoLifting.sourceCount_le_depth_mul_power`, `parityKernelCompressedUpper_uniform_evalDist`, `recursiveCompressedMasks_uniform_evalDist`, `liftingGood_failure_le`, `powerOfTwoSelector_failure_le`, `productionTailCoefficients_uniform_evalDist`, `productionBitSelector_failure_le`, `productionChallengeSelectors_failure_le`, `rgswMinusSecretAdvantage_centeredBinomial_widenedDiscreteGaussian_le`, `Asymptotic.publicSelectorFailureError_negligible`, `productionExtraCount_le_sourceCountPolynomial`, `secureAgainst_of_liftingSelector_twoPowGaussian_and_batchRLWE` | Implemented algebraically, probabilistically, and through the genuine finite/asymptotic security composition. For `q=2^(d+1)`, a full-rank binary prefix fixes target parity; each disjoint `N+1` block supplies a nonempty parity-kernel subset; its even sum is divided by two and recursion continues modulo `2^d`. Conditional compression is proved exactly uniform, so failure is at most `(d+1)*2/2^(lambda+1)` per target and `L` times this over all gadget levels. The production selector reserves mask zero and solves target `g-a_0` on the tail, so its native anchored equation is exact. The source recurrence `c(0)=N+lambda`, `c(j+1)=N+lambda+(N+1)c(j)` is polynomial for fixed `d`, and the actual selector failure is negligible for polynomial `L`. Substitution yields genuine `RGSW_S(-S)` security from explicit Gaussian smudging and ordinary batch-RLWE, with no Ring-SIS hardness premise. The remaining mechanization boundary is executable/PPT binary Gaussian elimination: the checked selector currently uses classical choice for full-rank solutions and nonzero kernel vectors. Growing `d` is not covered efficiently because the present source count is roughly `N^d`; correctness-compatible widening parameters also remain separate. |
| Hidden-source-error production reduction for `RGSW_S(-S)` | `FiniteProduct.evalDist_sampleIID_add_convolution`, `HiddenResidual.residualShift_eq_secret_mul_weightedSourceErrors`, `compileFromMaskContext_evalDist_eq_hiddenShifted`, `hiddenResidualDistance_convolutionSampler_le_right`, `hiddenResidualDistance_le_l2Loss`, `hiddenResidualDistance_le_sqrt_pearsonChiSquare_div_two`, `actualDistributionGap_le_failure_add_hiddenResidual`, `rgswMinusSecretAdvantage_le_convolution_failure_add_hiddenResidual_add_batchLWE`, `PowerOfTwoLifting.productionMaskContextSelectors_failure_toReal_le`, `productionHiddenResidualDistance_le_widening`, `productionWideningResidualDistance_le_l2Loss`, `rgswMinusSecretAdvantage_centeredBinomial_wideningResidual_le`, `rgswMinusSecretAdvantage_centeredBinomial_wideningL2_le` | Implemented exactly through the concrete finite security endpoint. Because selector weights depend only on uniform public masks, source errors are sampled afterward and remain hidden. On successful masks the complete compiler residual is exactly `S * sum_i x_i e_i`; the theorem averages this random residual before measuring total variation instead of revealing it and taking a worst-case shift. Coordinatewise target-error convolution is proved equal to independent vector convolution, and adding the common centered-binomial target component contracts TV. The genuine advantage is therefore bounded by the proved selector failure `L*(d+1)*2/2^(lambda+1)`, the exact distance between `random residual + widening Gaussian` and the widening Gaussian, and ordinary narrow-noise batch-RLWE. The exact distance is additionally reduced to an unconditional finite `L²` sum, or to square-root Pearson chi-square under absolute continuity; the production endpoint consumes the former directly. This isolates the correct cancellation-sensitive analytic problem. No negligible small-noise estimate for that distance, growing-depth polynomial selector, or executable/PPT certificate is claimed yet. |
| Exact genuine-to-native square-batch normal form | `ActualNormalForm.stripLinearBlock_batchAssemble_gadgetPhase_negSecret`, `directEncryptSquareView_evalDist_eq_nativeSquareBatch`, `encryptSquareView_evalDist_eq_nativeSquareBatch`, `actualSquareBatchSampler_evalDist_eq_nativeSquareBatchSampler`, `actualDistributionGap_eq_nativeDistributionGap` | Implemented exactly. Stripping the direct gadget-phase presentation translates only the complete public mask matrix; the translated challenge map has an explicit inverse. The deterministic ciphertext identity preserves every sampled error and changes the ideal phase vector to one `S^2 g_l` upper row and one zero lower row per level. This equality lifts through the structured RGSW/direct-row equivalence and the hidden secret sampler. Hence the genuine stripped `RGSW_S(-S)` distribution is exactly the abstract native square/zero batch distribution, and the previously named actual and native compiler gaps are equal with no statistical loss. |
| Exact additive secret randomization for `RGSW_S(-S)` | `SecretRandomization.squareKeyShift_batchAssemble`, `squareKeyShift_batchEncrypt_evalDist`, `randomizedFixedSecretSquareBatchSampler_evalDist_eq_uniformSecret`, `rgswMinusSecretKeyShift_bijective`, `rgswMinusSecretKeyShift_encrypt_evalDist`, `randomizedFixedSecretRGSWMinusSecretSampler_evalDist_eq_uniformSecret`, `fixedSecretAdvantage_randomizedDistinguisher_eq_uniformSecretAdvantage`, `exactRGSWMinusSecretViewRandomization_randomizedView_tvDist_eq_zero`, `zeroBatchKeyShift_batchEncrypt_evalDist`, `circularViewKeyShift_real_evalDist`, `circularViewKeyShift_uniform_evalDist`, `exactRealCircularViewRandomization`, `exactUniformCircularViewRandomization` | Implemented exactly for arbitrary finite commutative rings and arbitrary narrow error samplers. For an upper square row, the public map sends `a` to `a-2gr` and `b` to `b+ar-gr^2`; a lower zero row keeps `a` and sends `b` to `b+ar`. It transports the key and message relation from `RGSW_S(-S)` to `RGSW_(S+r)(-(S+r))` while retaining every error coordinate literally. Negating `r` is an explicit inverse, so both the challenge and complete ciphertext maps preserve uniformity. A uniform public `r` makes `S+r` exactly uniform. The exact game theorem records the reduction direction: every distinguisher for the uniform-secret law pulls back with equal advantage to a randomized distinguisher for any fixed source secret. The result is also installed as a zero-loss `ViewRandomization` certificate. Extending the public map to ordinary zero-message RLWE test rows proves both PKC-style branches exactly: `(RGSW_S(-S), RLWE_S(0))` maps to the same real view under `S+r`, while `(RGSW_S(-S), U)` maps to the uniform-test view under `S+r`. Thus the restricted ring-square analogue of the secret-randomization step in PKC 2024 needs neither homomorphic evaluation nor noise flooding. This is a useful search-to-decision boundary, but it does not turn a uniform-secret challenge into a binary-secret challenge or prove hardness of the resulting circular search problem. |
| Exact unit-difference guess/check for `RGSW_S(-S)` | `UnitGuessCheck.candidateTransform_batchAssemble`, `candidateTapeMap_bijective`, `candidateTestSampler_correct_evalDist`, `candidateTestSampler_unit_evalDist`, `fixedSecretCandidateCircularViewSampler_correct_evalDist`, `fixedSecretCandidateCircularViewSampler_unit_evalDist`, `randomizedCandidateCircularViewSampler_correct_evalDist`, `randomizedCandidateCircularViewSampler_unit_evalDist`, `Production.card_le_two_of_unitSeparated` | Implemented exactly at the original narrow error law. Given an ordinary test row `b=aS+e`, candidate `V`, and fresh uniform `u`, the public map `(a,b) -> (a+u,b+uV)` has residual `e+u(V-S)`. For `V=S` it is exactly another real RLWE row with the same error. If `V-S` is a unit, the map from `(a,u)` to the output row is an explicit bijection, hence the output is exactly uniform even after conditioning on an arbitrary fixed error. These laws lift to the complete circular view and combine with additive RGSW secret randomization: the correct branch is the fresh uniform-secret real CircRLWE view, while a unit-difference branch is the fresh uniform-secret uniform-test view. The production local-ring theorem also proves that every pairwise unit-separated candidate family injects into `ZMod 2` and therefore has at most two elements. Thus the direct ring-candidate test is complete only for a two-candidate secret universe and does not recover arbitrary polynomial secrets. The sample-extraction route below bypasses this limitation by changing the public test representation, not by choosing residue representatives. |
| Obstruction to direct coefficient-wise ring guess/check | `GuessCheckObstruction.ExactRingPadAction`, `ringMultiplicationOnBinary_of_exactRingPadAction`, `firstDiagonal_no_exactRingPadAction`, `nativeFirstDiagonalCross_no_exactRingPadAction` | Implemented as an exact algebraic no-go theorem. The direct vector-LWE coordinate trick would require a public pad perturbation `L(u)` satisfying `S*L(u)=u*M(S)` for the coefficient message `M(S)`. No linearity assumption is placed on `L`. Setting `u=1` forces `M(S)=S*L(1)`, so every message admitting such an action is already multiplication by one fixed public ring element. The checked coefficient-affine diagonal theorem proves that even the first Boolean coefficient projector is not fixed ring multiplication in degree at least two; therefore neither it nor the actual native first diagonal-cross message admits the exact pad action. This rules out the natural rank-one ring-mask transplant of vector-LWE guess/check. It does not rule out an approximate action or a larger public representation; in particular, the checked sample-extraction construction below exposes a full scalar-LWE challenge matrix and thereby avoids the premise of this no-go theorem. |
| Sample-extracted coefficient search-to-decision for `RGSW_S(-S)` | `ExtractedGuessCheck.extractTape_batchEncrypt_evalDist`, `extractTape_uniform_evalDist`, `extractRingTestView_fixedSecretRingReal_evalDist`, `fixedSecretCandidateViewSampler_correct_evalDist`, `fixedSecretCandidateViewSampler_wrong_evalDist`, `CoefficientRecovery.orientedGap_eq_decisionAdvantage`, `coordinateRecoveryGame_successProbability`, `one_sub_sum_decisionError_le_ringSecretRecovery` | Implemented exactly with the original test-row error law. Deterministic TFHE sample extraction maps each positive-degree rank-one zero-message RLWE row to one scalar-LWE row under the complete coefficient vector `KeyExtract(S)`; the challenge map is an equivalence, the scalar error is the constant coefficient of the same ring error, and a uniform ring transcript maps to a uniform scalar transcript. Keeping the genuine `RGSW_S(-S)` component unchanged, ordinary binary coordinate randomization then has exact branches: the hidden coefficient reproduces the real extracted view, while its opposite makes the complete scalar test batch uniform. Averaging over the binary ring secret gives candidate gap equal to the real-versus-uniform-test decision advantage and per-coordinate recovery probability `(1 + advantage)/2`. Independent one-shot coordinate assembly reconstitutes the ring key and has the explicit finite union-bound success lower bound `1 - sum_i ofReal((1 - advantage)/2)`. This completes the algebraic search-to-decision layer and bypasses both the unit-family and direct ring-action obstructions. It does not remove circular security: the search instance and both decision endpoints retain a genuine `RGSW_S(-S)` auxiliary, so reducing that circular search problem to ordinary search RLWE remains the research gap. The one-shot whole-key bound is useful only for advantage sufficiently close to one; amplification from merely averaged advantage needs an additional fresh-view or pointwise-gap argument. |
| Residual-smudging interface for `RGSW_S(-S)` | `ResidualSmudging.squareFromPreimage_assemble_zero_eq_assembleSquareRow`, `tvDist_fixedSecretShiftedSquareRowSampler_le_addShiftDistance`, `tvDist_contextualShiftedSquareRows_le`, `Native.cInfNorm_inducedShiftFromError_le`, `tvDist_inducedShiftedError_discreteGaussian_le`, `tvDist_randomShiftedError_discreteGaussian_le` | Implemented exactly and quantitatively. Conditional on preimage success, a compiled zero-message target row is ciphertext-identical to a native square row with a fresh translated mask and target error translated by `S * sum_i x_i e_i`. Data processing proves that the complete row distance, including a hidden shared context determining both the secret and residual, is at most the additive translation distance of the target-error sampler. For the production negacyclic ring, the induced shift has coefficient norm at most `N * secretBound * weightedSourceErrorBound`; the certified coefficientwise discrete-Gaussian sampler therefore gives the explicit row bound `N * scalarLinearShiftBound(certificate, N * secretBound * weightedSourceErrorBound)`, and the same theorem handles arbitrary random support-bounded residuals. No negligibility claim is made: a viable selector regime and correctness-compatible parameters are still required. |
| Full-batch residual normal form for `RGSW_S(-S)` | `BatchResidualSmudging.sum_addShiftDistance_upperShiftVector_eq`, `tvDist_fixedSecretShiftedSquareBatchSampler_le_sum`, `tvDist_contextualShiftedSquareBatches_le`, `actualDistributionGap_le_of_contextual_normalForms`, `rgswMinusSecretAdvantage_le_contextualSmudging_add_batchLWE` | Implemented. Only the `levels` upper square rows are shifted; all lower zero rows pass through with zero translation cost. The full ciphertext distance is therefore bounded by the sum of the `levels` scalar ring-error translation distances. This contextual bound composes with the exact genuine-to-native normal form and the lossless ordinary batch-RLWE reduction. |
| Exact hidden-compiler experiment for `RGSW_S(-S)` | `CompilerNormalForm.compiledTargetChallenge_bijective`, `compileTargets_batchAssemble_zero_eq_shifted`, `compileFromContext_evalDist_eq_shifted`, `nativeSquareBatchSampler_evalDist_eq_contextual`, `compiledBatchSampler_evalDist_eq_contextualShifted`, `actualDistributionGap_le_of_selectorSuccess`, `rgswMinusSecretAdvantage_le_selectorResidual_add_batchLWE` | Implemented exactly. The public target challenge transformation induced by any fixed hidden source batch is bijective. Reordering independent source/target challenges, the secret, and both error blocks proves that the actual unequal ordinary-RLWE compiler experiment is exactly a contextual shifted-square experiment, not merely an assumed normal form. Thus the genuine standalone advantage is now bounded directly by `sum_l addShiftDistance(error, S * sum_i x_{l,i} e_{l,i})` plus ordinary batch-RLWE, under selector success on every sampled hidden context. The remaining unproved research content is the existence of an efficient selector satisfying those equations with a sufficiently small residual in a useful parameter regime. |
| Failure-aware hidden compiler | `CompilerNormalForm.SelectorsSucceed`, `tvDist_contextualCompiler_native_le_failure_add_bound`, `actualDistributionGap_le_failure_add_selectorResidual`, `rgswMinusSecretAdvantage_le_failure_add_residual_add_batchLWE` | Implemented. Selector success is no longer required on the entire support. The genuine standalone advantage is bounded by the exact probability that any level-wise preimage equation fails, plus the successful-context residual translation bound, plus ordinary batch-RLWE. This is the appropriate interface for a randomized or high-probability short-preimage algorithm. |
| Concrete centered-binomial obstruction to small-noise hidden-residual absorption | `BoundedMoment.secondMoment_sampleIID_weightedSum_eq`, `CenteredBinomial.secondMoment_coefficientSampler_centeredCoefficientLift`, `HiddenResidual.residualShift_binarySelectors_eq_anchor_add_tail`, `upperResidualCoordinateSampler_binarySelectors_evalDist_eq_independentAdd`, `binaryAnchorSecondMoment_div_le_hiddenResidualDistance`, `CenteredBinomialAnchorMoment.secondMoment_embedBinaryPolynomial_mul_sampler`, `eta_div_two_le_secondMoment_binaryAnchorResidualSampler`, `eta_div_two_div_le_hiddenResidualDistance` | Implemented exactly. The production binary selector always gives its reserved source row coefficient one, so every upper residual is pointwise `S * (e₀ + sum_i b_i e_(i+1))`; the anchor and tail are also proved independent. A generic finite theorem computes the second moment of a weighted sum of centered IID samples, and the executable no-wrap centered-binomial coefficient has exact second moment `eta/2`. For every nonzero binary ring secret, every coefficient of `S * e₀` therefore has second moment `(eta/2) * HammingWeight(S)`, hence at least `eta/2`, provided `2*eta < q` and `2*N*eta < q`. Combining this anchor with the clipped-square test gives the selector-independent lower bound `eta/(4*B²) ≤ TV(residualVector + targetErrorVector, targetErrorVector)` whenever the centered support and additivity hypotheses hold. Thus the present anchored hidden-residual compiler cannot obtain negligible *statistical* absorption with positive centered-binomial width and a polynomial correctness bound. This is scoped to the no-wrap anchored compiler; it is not a proof that native `RGSW_S(-S)` is insecure. The remaining research target is a computational hybrid that retains the correlation between the public source RLWE samples and their hidden errors, or a genuinely different native reduction. |
| Self-assisted external-product cancellation for `RGSW_S(-S)` | `ExternalProductCancellation.externalProduct_eq_upper_add_lower`, `externalProductError_eq_upper_add_lower`, `phase_upperExternalProduct_eq_square_add_error`, `genericRerandomizationDifference_eq_square_add_lower`, `phase_genericRerandomizationDifference_eq_target_add_lowerError`, `upperExternalProduct_add_genericRerandomizationDifference`, `targetLevelDigits_decomposes_preimageCombination`, `externalProduct_targetLevelDigits_eq_upper_add_lower`, `phase_cancelResidualAtTargetLevel_eq_upperControl_add_errors`, `rerandomizationDifference_eq_square_add_lowerExternalProduct`, `cancelResidual_uniform_target_evalDist` | Implemented exactly, including a digit-independent fixed-point boundary. Externally multiplying the compiler's weighted zero-encryption by a TGSW control for `-S` cancels the complete hidden `S*phase(weightedSourceRow)` residual, and the map on the independent target row preserves uniformity. For every exact digit decomposition, the upper digits recompose the target gadget; the corresponding upper control-row combination therefore has phase `g*S² + upperErrorProduct`. Subtracting that entire combination leaves a ciphertext-identical sum of the compiled row and lower-block external product, with zero-message phase `targetError + lowerErrorProduct`. Hence no alternative exact digit representation eliminates the square: it only redistributes it among upper rows. The concrete one-hot decomposition sharpens this to retention of one original circular upper row with coefficient one. The construction bypasses the anchored moment obstruction only by recombining or rerandomizing the circular challenge, so it does not yield an ordinary-RLWE reduction or a contracting fixed-point proof. A different computational hybrid for the retained native small-error square row is still required. |
| BV quadratic KDM telescope and native compression boundary | `BVQuadraticKDM.phase_assemble`, `assemble_shiftedChallenge`, `telescope_uniform_evalDist`, `directAdvantage_eq_twoSampleRLWE`, `Batch.realSampler_evalDist_eq_directSquareSampler`, `Batch.directAdvantage_eq_batchRLWE`, `BVCompressionBoundary.phase_sourceTelescope_upper`, `phase_sourceTelescope_lower`, `sourceTelescope_uniform_evalDist`, `dropThird_residual`, `actualSquareAdvantage_eq_batchRLWE_of_exactCompression`, `actualSquareAdvantage_le_compressionGap_add_batchRLWE` | Implemented exactly as a positive comparison theorem and an explicit remaining interface. A three-component BV ciphertext for `g*S²` is a public telescope of two ordinary same-secret RLWE samples; adjoining one unused first mask makes the map bijective, its phase is exactly `g*S² + e₁ + S*e₂`, and the direct paper presentation is distributionally identical. The joint gadget batch reduces losslessly to `2*levels` ordinary samples. Adding one ordinary lower zero row per level yields a source view reducible to `3*levels` samples whose uniform branch is exactly uniform. Any public upper-row compression that realizes the fresh native real law and preserves the uniform carrier would therefore prove native stripped-square security losslessly; the approximate theorem charges only its literal compression distance plus ordinary RLWE. No compression witness is asserted. The canonical deletion map fails exactly: its residual is `(a₂-g)*S²`, so a uniform public mask replaces the desired gadget coefficient. This localizes the research problem to removing the third component while preserving the narrow joint law, rather than to security of the BV quadratic ciphertext itself. |
| Highest two-adic native `RGSW_S(-S)` row | `TopWeightCoefficientAffine.topWeight_annihilated`, `topWeight_mul_square_eq_linearized`, `squareMessages_topGadget_eq_linearized`, `coefficientEquiv_topSquareLinearized`, `coefficientAffineNoiseless_topRGSWOperators`, `topRGSWCoefficientProblem_same_samplers_as_ordinary`, `topRGSWCoefficientProblem_noiseless`, `topSquareLinearized_not_ringMultiplicationOnBinary` | Implemented exactly at modulus `q = 2^(k+1)` and gadget weight `h = 2^k`. Since `2h=0`, every off-diagonal term in a Boolean polynomial square vanishes after multiplication by `h`, leaving the coefficient-linear map `sum_i s_i h X^(2i)`. The complete one-level stripped native object—one upper square row and one lower zero row—is therefore an exact coefficient-affine circular-RLWE instance with the same challenge, binary-secret, narrow-error, and uniform samplers as ordinary binary-secret RLWE; no error widening or approximation is introduced. This is not yet an ordinary RLWE reduction: for every ring degree at least two, the checked basis calculation proves that `S ↦ h*S²` is not multiplication by any fixed public ring element on Boolean secrets, so the standard rank-one challenge shift cannot absorb it. Security of this named coefficient-affine endpoint, and extension to lower two-adic gadget weights, remain open. |
| Highest two-adic native KDM security reduction | `TopWeightSecurity.map_topRGSWRingDistr_eq_coefficientDistr`, `nativeRGSWSquareAdvantage_eq_coefficientAdvantage`, `circularLweAdvantage_eq_coefficientAdvantage`, `zeroLweAdvantage_eq_ordinaryRLWEAdvantage`, `kdmAdvantage_le_coefficientAffine_add_ordinaryRLWE`, `kdmHardAgainst_of_coefficientAffine_and_binarySecretRLWE`, `centeredBinomial_kdmHardAgainst_of_coefficientAffine_and_binarySecretRLWE` | Implemented as an exact game-level theorem for the genuine one-level native ciphertext. Coefficient transport preserves the complete real and uniform top-row games. Public strip/restore identifies the unstripped `RGSW_S(-S)` circular term with the named coefficient-affine advantage, while the zero-message RGSW term is exactly ordinary rank-one binary-secret RLWE with two rows. Hence the real-versus-zero KDM advantage is at most one coefficient-affine advantage plus one ordinary RLWE advantage. The theorem is lossless apart from that standard hybrid addition: both premises and conclusion use the identical narrow error sampler, and the centered-binomial specialization retains `eta` exactly. This proves native top-row KDM security conditional on the explicit coefficient-affine hardness premise; it does not derive that premise from ordinary RLWE. |
| Scalar marginals and common-mask boundary for the top row | `TopWeightSampleExtraction.negacyclicProduct_apply_eq_dotProduct`, `extractedMask_involutive`, `extractedChallengeEquiv`, `allExtractedMasks_diagonal`, `allExtractedMasks_not_surjective`, `topMarginalProblem_noiseless_eq_nativeCoefficient`, `project_topRGSWCoefficientDistr_evalDist_eq_topMarginalDistr`, `project_topRGSWCoefficientUniformDistr_evalDist_eq_topMarginalUniformDistr`, `liftedTopMarginalAdvantage_eq_lwe`, `topMarginalErrorSampler_centeredBinomial_evalDist` | Implemented exactly for every output coefficient. Selecting one coefficient turns each public ring mask into a scalar-LWE mask by an explicit signed involution. The selected top-square message is affine in the Boolean coefficient secret, and the projected real and uniform games are exactly direct affine circular LWE. Thus every distinguisher restricted to one body coefficient reduces losslessly to ordinary binary-secret scalar LWE; centered-binomial error retains the same `eta`. The result also proves the precise joint obstruction: extracting all output coefficients from one ring mask yields a scalar challenge matrix whose entire diagonal equals the mask's constant coefficient. In degree at least two this common-mask map is not surjective onto independent scalar challenge matrices. Hence marginal LWE security does not yet imply security of the complete native ring transcript; a reduction must preserve or computationally hide this coupling. |
| Joint top-row leakage-RLWE endpoint | `TopWeightLeakage.top_noiseless_eq_ordinary_add_leakage`, `addLeakage_bijective`, `topCoefficientAdvantage_eq_leakageRLWE`, `nativeCircularLweAdvantage_eq_leakageRLWE`, `kdmAdvantage_le_leakageRLWE_add_ordinaryRLWE` | Implemented exactly for the complete shared-mask transcript. Revealing `L(S)=2^kS^2`, subtracting it from the upper body, and retaining the lower zero row turns the real challenge into ordinary two-row binary-secret RLWE with unchanged narrow error. Adding the value back is a permutation of the full uniform transcript. Hence the genuine unstripped top-row circular term is exactly ordinary RLWE with structured auxiliary leakage, and native KDM is bounded by this leakage-resilient term plus ordinary two-row RLWE. No circular ciphertext occurs inside the new premise. This is a reformulation, not yet a derivation of leakage resilience from ordinary RLWE. |
| Exact pair-XOR quotient of top-square leakage | `TopWeightPairLeakage.pairXorEquiv`, `card_pairXor_fiber`, `pairXor_uniform_evalDist`, `topSquareLinearized_eq_pairedTopSquare`, `pairedTopSquare_injective`, `topLeakage_eq_iff_ringPairXor_eq`, `pairLeakageProblem_kdmAdvantage_eq_zero`, `nativeCircularLweAdvantage_eq_pairLeakageRLWE`, `kdmAdvantage_le_pairLeakageRLWE_add_ordinaryRLWE` | Implemented for even ring dimension `N=2M`. Antipodal basis squares differ by the negacyclic sign, and the top weight identifies those signs, so `2^kS^2` depends on exactly the bits `s_i xor s_(i+M)`. The map from the complete secret to `(pair-XOR, first half)` is an equivalence: the quotient is a uniform `M`-bit vector and every fixed value has exactly `2^M` compatible secrets. Selected even coefficients recover every quotient bit, proving that the actual auxiliary ring value is neither more nor less than this quotient. The final genuine-native bound is `Adv_KDM <= Adv_RLWE conditioned on pair-XOR + Adv_ordinary-RLWE`, with the same error sampler (and the same centered-binomial `eta`) throughout. The conditioned problem has identical real and zero branches, so its KDM advantage is exactly zero; the remaining research premise is pseudorandomness of narrow-noise RLWE after this explicit half-secret quotient is revealed. |
| Certified full-batch discrete-Gaussian specialization | `BatchResidualSmudging.Native.sum_addShiftDistance_discreteGaussian_le`, `actualDistributionGap_discreteGaussian_le_of_selectorSuccess`, `rgswMinusSecretAdvantage_discreteGaussian_le_of_selectorSuccess` | Implemented conditionally on selector success and an induced-shift coefficient bound `B`. The genuine distribution gap is at most `levels * N * scalarLinearShiftBound(certificate, B)`, and the standalone distinguishing advantage is at most this explicit term plus ordinary batch-RLWE advantage. No theorem claims that this expression is negligible for TFHE-compatible parameters; proving an efficient short inhomogeneous Ring-SIS selector and a negligible correctness-compatible parameter family remains the central open step. |
| Failure-aware discrete-Gaussian endpoint | `BatchResidualSmudging.Native.actualDistributionGap_discreteGaussian_le_failure_add_shift`, `rgswMinusSecretAdvantage_discreteGaussian_le_failure_add_shift_add_batchLWE` | Implemented. The checked same-noise bound for genuine `RGSW_S(-S)` is `Pr[selector failure] + levels * N * scalarLinearShiftBound(certificate, B) + Adv_batch-RLWE`, where the norm bound `B` is needed only on successful hidden contexts. Negligibility of the first two terms remains open. |
| Heterogeneous widened-noise `RGSW_S(-S)` endpoint | `Heterogeneous.scalarErrorConvolution_convolutionSampler`, `addShiftDistance_convolutionSampler_le_right`, `compiledBatchSampler_evalDist_eq_contextual`, `advantage_eq_batchLWE_of_convolution`, `rgswMinusSecretAdvantage_le_convolution_failure_add_residual_add_batchLWE`, `Native.rgswMinusSecretAdvantage_widenedDiscreteGaussian_le_failure_add_shift_add_batchLWE` | Implemented exactly. Hidden source rows may use a narrow error law while genuine RGSW rows use its convolution with an independent wider error. The heterogeneous compiler experiment has the exact contextual normal form, its LWE advantage reduces without loss to ordinary batch-RLWE with the narrow source error, and translating the convolution costs no more than translating the widening component alone. With the certified discrete Gaussian as the widening component, the final bound is `Pr[selector failure] + levels * N * scalarLinearShiftBound(certificate, B) + Adv_batch-RLWE(source error)`. This removes the same-width self-reference in which one Gaussian both creates and must hide the induced residual. Efficient short selector construction and a correctness-compatible negligible parameter family remain open. |
| Explicit selector-induced noise for `RGSW_S(-S)` | `SelectorNoise.Native.sourcePhase_mem_support_of_contextSampler`, `cInfNorm_weightedSourcePhase_le`, `cInfNorm_inducedShift_le`, `cInfNorm_contextShift_le_on_sampler_support`, `rgswMinusSecretAdvantage_widenedDiscreteGaussian_le_failure_add_explicitNoise_add_batchLWE`, `rgswMinusSecretAdvantage_centeredBinomialSource_widenedDiscreteGaussian_le` | Implemented exactly. If the native ring degree is `N`, each level uses `m` hidden source rows, and the secret, successful selector coefficients, and source errors have coefficient bounds `B_s`, `B_x`, and `B_e`, the compiler shift is at most `N^2 * m * B_s * B_x * B_e`. Support projection from the exact hidden-context sampler proves that every source-row phase is an actual source-error draw, so no separate phase hypothesis remains. The widened-noise endpoint is therefore `Pr[selector failure] + levels * N * scalarLinearShiftBound(certificate, N^2*m*B_s*B_x*B_e) + Adv_batch-RLWE(source error)`. Centered-binomial source errors instantiate `B_e = eta` with probability one. The sole context-dependent quantitative premise is now that successful selectors have coefficient norm at most `B_x`; constructing such an efficient selector with negligible failure in a usable parameter family remains open. |
| Exact affine/bilinear partition of the normalized TFHE BRK | `FormalProof4FHE.TFHE.TGSW.CircularBoundary.gadgetPhase_eq_affine_add_cross`, `crossKeyPhasePart_castSucc`, `crossKeyPhasePart_zero_message` | Implemented; the final gadget block is purely affine, every mask block is exactly `-(ringKey_j * (scalarBit * gadget_l))`, and the cross-key part vanishes at the zero-message cut. This formally identifies why the direct affine theorem covers the baseline but not the intact native cycle |
| Restricted degree-two monomial-KDM classification of the native TFHE BRK | `FormalProof4FHE.TFHE.TGSW.MonomialKDM.scaledProduct_not_affine`, `not_binaryPolynomialScaledProductAffine`, `GrowingNoiseEndToEnd.firstTGSWGadget_ne_zero`, `nativePolynomialMaskBlockPhase_not_affine_on_binaryKeys`, `gadgetPhase_eq_expandedGadgetPhase`, `Native.BootstrapSecurity.MonomialKDM.generateBootstrappingKey_eq_direct`, `advantage_eq_directBilinear`, `Asymptotic.MonomialKDM.adaptiveSecurityGame_secureAgainst_iff_keySwitchFirst` | Implemented exactly. A nonzero mask-block product is provably non-affine in its native ring/scalar coordinates and already on Boolean inputs. The strongest predicate embeds an arbitrary complete binary ring polynomial, permits an alleged affine representation to use every ring-key coefficient and every scalar-key bit, and still derives a contradiction. The concrete growing family proves that its first base-`2N` gadget value is nonzero and specializes this full native-key-support obstruction to its exact security parameters. Adjoining the cross monomials makes every normalized phase an affine body term plus public linear monomial projections. The finite BRK sampler and complete intact-cycle advantage are exactly equal to the existing direct-bilinear presentation; the equality lifts to adaptive asymptotic security and, under the checked post-cut LWE terms, to the KSK-first game. The exact assumption covers only the public gadget-scaled outer-product table `ringKey_j * scalarBit_i`, not arbitrary quadratic functions. Translating a uniform mask coordinate leaves its marginal uniform but changes its body correlation by precisely this product. General degree-two KDM security is sufficient but stronger than necessary. This classification does not apply affine-KDM/subspace-LWE results or BGK's transformed secret-key geometry to native TFHE |
| Complete self-BRK quadratic span | `FormalProof4FHE.TFHE.TGSW.MonomialKDM.FullTable.phase_maskRowCombination_eq`, `phase_selfMaskRowCombination_eq`, `selfQuadraticForm_embedBinarySecret_eq_diagonal_add_offDiagonal`, `phase_selfMaskRowCombination_embedBinarySecret_eq`, `TFHE.Native.FullBRKQuadraticSpan.extractedOuterProduct_coefficient`, `extractedOuterProduct_diagonal_coefficient`, `phase_maskRowCombination_eq` | Implemented exactly. One GSW entry remains a rank-one nonce shift, but publishing one entry for every self-key message coordinate gives the complete outer-product table. At any fixed gadget level, a public linear combination of all mask rows has ideal phase equal to an arbitrary weighted bilinear form, plus the exact combined row error. In the self-key specialization this is an arbitrary weighted quadratic form. For binary secrets the form is now split exactly into an affine diagonal part and a square-free off-diagonal part; the phase theorem retains the exact combined error through that split, and the native diagonal coefficient theorem checks Boolean idempotence inside the actual ring table. Thus the exact TFHE assumption is a fixed-table rather than a general adaptive quadratic-KDM oracle, and its nonlinear content is only the off-diagonal pair table—not arbitrary squares—while a practical complete self-BRK still spans every off-diagonal Boolean monomial. The nonce placement alone does not avoid that restricted degree two |
| Exact diagonal/square-free one-cycle game factorization | `TFHE.Native.FullBRKQuadraticSpan.extractedOuterProduct_eq_diagonal_add_squareFree`, `extractedSquareFreePart_diagonal_coefficient`, `extractedSquareFreePart_coefficient_of_not_diagonal`, `gadgetPhase_self_eq_diagonalAtDegree_add_squareFreeAtDegree`, `SharedRandomnessOneCycle.SquareFreeSecurity.generateBootstrappingKey_evalDist_eq_split`, `realCloudKeyView_evalDist_eq_split`, `oneCircularAdvantage_le_squareFree_add_diagonal`, `oneCircularHardAgainst_of_squareFree_and_diagonal` | Implemented exactly. Every native self-key ring entry is decomposed into its unique Boolean-square coefficient and a remainder containing only products of distinct complete-key coordinates. The split is lifted without distributional loss through the complete shared-randomness BRK and retained real KSK. The original one-circular advantage is at most the sum of a fixed square-free-table advantage and a diagonal coefficient-affine circular advantage. This rules out the need for arbitrary degree-two KDM security while retaining the actual nonlinear obligation. The supplied GSW literature does not discharge it: GSW 2013 assumes circular security for bootstrapping; Gay--Pass 2020 proves only non-circular SRL security from LWE and assumes its 2-circular SRL extension; the current GG-GSW 2026 manuscript marks its main IND-CCA1 proof incorrect. A compatible narrow-noise reduction for the square-free term, and then the native affine diagonal term, remain research targets. |
| Block-binary self-key, no-IKS one-circular boundary | `TFHE.Native.BlockBinarySelfCircular.packedRingSecret`, `embedBits_mul_eq_zero_of_same_block`, `squareFreeCrossAtDegree_packed_eq_crossBlockCross`, `gadgetPhase_packed_eq_splitPhase`, `generateBootstrappingKey_evalDist_eq_split`, `realView_evalDist_eq_splitView`, `oneCircularAdvantage_le_crossBlock_add_diagonal`, `oneCircularHardAgainst_of_crossBlock_and_diagonal`, `realGame_advantage_le_crossBlock_add_diagonal_add_zeroEndpoint`, `pairedBits_implementationKeyEquiv`, `implementationKey_uniform_evalDist` | Implemented exactly. A compact block key is packed coefficientwise into one rank-one negacyclic key and used as both the scalar BRK-message key and the ring encryption key. Distinct selected coordinates in one block are proved to annihilate, and the complete generic square-free polynomial is equal to an explicit polynomial supported only on different-block pairs. The identity is lifted through every native direct phase and the complete honest BRK. The contextual public view has only `(BRK, auxiliary)` and deliberately has no IKS/KSK field; arbitrary same-key auxiliary sampling is retained across real, diagonal, and zero hybrids. The no-IKS one-circular advantage is therefore bounded by exactly the cross-block fixed-table term plus the diagonal coefficient-affine term, and an arbitrary final ideal game adds only the explicit zero-BRK endpoint. The theorem does not falsely split that correlated endpoint into independent RLWE and LWE assumptions. Finally, the inclusive implementation choice (`ell` denotes zero) is proved coordinatewise equivalent to the proof choice (`0` denotes zero), and uniform raw implementation choices transport exactly to the compact-key law. The cross-block and diagonal hardness bounds remain research assumptions. |
| Block-categorical self-circular polynomial-loss reduction | `TFHE.Native.BlockCategoricalSelfCircular.relabelTable_categoryIndicator`, `relabelTable_completeCategoryTable`, `relabelTables_uniform_evalDist`, `candidateStabilizerImage_uniform_evalDist`, `countedWrongCandidateKernel_eq`, `wrongCandidateKernel_eq_identity_uniform`, `predictionCoefficient_eq`, `uniformSource_predictionBaseline`, `realToIndependent_le_sum_categoryPrediction`, `categoricalLeakageRemovalBridge`, `blockCategoricalSelfCircular_le`, `realToIdealBlockCategorical_le`, `reciprocalCoefficients_uniform_evalDist`, `simplexPointPermutationEquiv_vertex`, `simplexPointPermutation_uniform_evalDist`, `futureCategoryLeakageLowerBound`, `no_zeroSource_blackBoxBound` | Implemented for every finite and reduction-theoretic implication in `block_categorical_self_circular_tfhe.tex`. A uniform stabilizer is explicitly reduced to a uniform permutation of the candidate complement, and its wrong-category orbit is proved uniform. Compatible-candidate counting then gives diagonal mass `1/(L-1)`, off-diagonal mass `(L-2)/(L-1)^2`, and kernel `lambda I+(1-lambda)J` with `lambda=(L-1)^(-2)`. For `L>=3`, adjacent prediction costs `(L-1)^2/(L-2)`; telescoping and the checked contextual squared-bias bridge give `coefficient(L) * sum_b sqrt(2 L epsilon_ctx,b)` plus twice the CVZR and correlated-zero source terms and one aggregate defect, with no `L^k` factor. The full-key baseline is still exactly `(ell+1)^k`. Negacyclic sample extraction preserves uniform masks, and an explicit barycentric inverse certifies the original simplex action over any finite additive carrier. The future-leakage lower bound uses pairwise separation of every future tuple: the TeX manuscript's premise that only one category pair has a nonperiodic shift is insufficient for its stated all-category conclusion. A positive opaque-token equality gap with zero ordinary-source term supplies the concrete black-box countermodel. Contextual two-copy native-source hardness remains an explicit cryptographic premise, not a claimed consequence of ordinary block-binary RLWE. See `docs/BlockCategoricalSelfCircular.md`. |
| Hash-CMUX sanitized block-categorical reduction | `TFHE.Native.BlockCategoricalHashCMUXSelfCircular.batchPhase_sanitizeBatch`, `sanitizeBatch_batchAssemble`, `rerandomizedMaskView_evalDist_eq_independent`, `translatedMaskedBatchView_evalDist_eq_canonical`, `tvDist_sanitized_canonical_le`, `tvDist_conditionalSmudging_le`, `tvDist_uniformFinset_sameCard`, `card_centeredIntegerInterval_inter_shifted`, `centeredIntegerBox_overlap_fraction_eq`, `tvDist_uniformBoxSupport_eq`, `centeredBoxTranslationDistance_le_l1`, `correctedError_failure_le_residual_bad`, `no_exact_narrow_covariance_after_independent_residual`, `translatedUniformPairView_evalDist_eq_independent`, `contextualHashLeakageRemoval`, `binaryHashCMUXContextualLoss_sq`, `projectedHiddenModeGap_le`, `sanitizedSelfCircularSecurity_le`, `directProjectedSanitizedSecurity_le`, `nativeNoncePhase_identity` | Implemented for the finite, algebraic, statistical, and reduction-composition claims in Sections 19--26 of `block_categorical_hash_cmux_self_circular_tfhe.tex`. Fresh-zero addition rerandomizes the complete mask exactly and independently of arbitrary retained state; canonicalization uses the full joint context/error law. Equal-size uniform-support TV and centered-interval overlap are proved exactly, and the literal Cartesian support intersection is factorized coordinatewise, yielding the product-box and L1 bounds. Correctness is an event-level theorem. The TeX substitution `R=rho-B` is not justified by its strict premise `B+R<rho`; Lean retains the actual `R` and proves the displayed denominator only under an attained/closed-boundary certificate. Wrong candidates give an exact uniform mask/body table. Contextual leakage removal is game-level, the balanced `r`-bit candidate coefficient is `2^r*sqrt(2^(r+1))` with square `2^(3r+1)`, and the direct projected route avoids the extra `2^r`. Continuous Gaussian translation, discrete/round/wrap comparison, encrypted equality, contextual/projected source hardness, and a source-to-complete-secret-message-BRK compiler remain explicit premises. The canonical widened target is not silently identified with the native narrow law; a PSD covariance no-go proves why independent additive refresh generally cannot do so. See `docs/BlockCategoricalHashCMUXSelfCircular.md`. |
| MP all-but-one hash-trapdoor algebra | `FormalProof4FHE.TFHE.MPAllButOneHashTrapdoor.FullRankDifferenceEncoding.tagDifference_eq_zero_iff`, `tagDifference_bijective`, `MatrixFullRankDifferenceEncoding.toLinear`, `ofLocalMap`, `candidateMask_add_trapdoor_comp_source`, `programmedCandidate_kernelRelation`, `wrongCandidate_normalized_preimage`, `wrongCandidate_normalized_phase`, `allButOneHashCMUXSecurity_le`, `allButOneDirectProjectedSecurity_le` | Implemented for the reusable finite algebra. A full-rank-difference encoding has exactly one zero tag at the programmed digest and a linear equivalence at every wrong digest. Unit determinants instantiate the abstract interface, and a local ring map reflects the required unit property. The MP tagged mask satisfies `B_y + R A = (F(y)-F(yStar))G`; the programmed candidate has an exact kernel relation, while inverse-tag normalization turns every other candidate into an ordinary gadget preimage and removes the tag from its exact phase. Candidate-based and direct-projected security accounting charge a separately supplied tagged-mode defect once. A concrete production-ring tag family, trapdoor-matrix regularity, short-preimage/noise analysis, and a complete native nonce-row compiler remain construction premises. See `docs/MPAllButOneHashTrapdoor.md`. |
| Native diagonal coefficient-affine boundary | `TFHE.Native.CoefficientAffineCircularRLWE.coefficientTransfer`, `rightNegacyclicMulLinear`, `transferredRightMul`, `coefficientEquiv_prefixDiagonalCross_mul`, `coefficientEquiv_prefixConstantBit_mul`, `coefficientAffineNoiseless`, `diagonalCrossAtDegree_rankOne_eq_selectedCoefficientPolynomial`, `coefficientEquiv_diagonalCrossAtDegree_rankOne`, `firstDiagonal_not_ringMultiplicationOnBinary`, `nativeFirstDiagonalCross_not_ringMultiplicationOnBinary`, `AuxiliaryInput.realGame_eq_diagonalOnlyGame`, `zeroGame_eq_bootstrapZeroGame`, `kdmAdvantage_eq_diagonalAdvantage`, `oneCircularAdvantage_le_squareFree_add_circularLwe_add_zeroLwe` | Implemented exactly. The Boolean diagonal left by the square-free hybrid is the elementary coefficient projector `E_(i,i)`, hence a fixed linear map over `ZMod q`; fixed public negacyclic multiplication is also bundled and proved coefficient linear. The native mask and body terms after gadget multiplication are exactly `rightMul ∘ E_(i,i)` and `rightMul ∘ E_(0,i)`. For every nontrivial coefficient ring and negacyclic degree at least two, the first native projector is nevertheless not representable, even on Boolean secrets, as multiplication by any one fixed public ring element. This formally separates full-matrix linear circular LWE from the rank-one RLWE/circulant challenge law: ordinary public challenge translation handles ring-linear messages but does not establish security for this broader coefficient-linear diagonal table. The exact diagonal-only BRK/zero-BRK pair is also packaged as auxiliary-input circular RLWE with the real shared KSK retained; both branch programs and the diagonal advantage agree exactly with the existing one-cycle games. Consequently the refined checked bound is square-free-table plus coefficient-affine CircRLWE plus zero-BRK side-information LWE. A matching negligible bound for the coefficient-affine term remains open. |
| Asymptotic TFHE security from exact restricted circular components | `CoefficientAffineCircularRLWE.AuxiliaryInput.realSecretContinuationGame_evalDist_eq_split`, `nativeCircularLweAdvantage_le_squareFree_add_coefficientAffine`, `Asymptotic.CircularSecurity.circularLWESecurityGame_advantage_le_squareFree_add_coefficientAffine`, `circularLWESecurityGame_secureAgainst_of_squareFree_and_coefficientAffine`, `implementationSecurityGame_advantage_le_squareFree_add_coefficientAffine_add_batchLWE`, `implementationSecureAgainst_of_squareFree_coefficientAffine_and_batchLWE`, `implementationEvaluationSecureAgainst_of_squareFree_coefficientAffine_and_batchLWE` | Implemented exactly. The diagonal/square-free sampler equality and triangle remain valid for secret-dependent continuations, which is the strength needed to generate adaptive FHE challenge ciphertexts under the same master key. At every security parameter, native one-cycle CircRLWE is bounded directly by the fixed square-free table plus diagonal coefficient-affine CircRLWE. Composing with the existing adaptive encryption reduction yields `Adv_TFHE ≤ Adv_square-free + Adv_coefficient-affine + Adv_batch-LWE`, and negligibility of those three selected games proves reusable adaptive encryption security and security after arbitrary public deterministic evaluation. This removes the opaque native CircRLWE premise from the final theorem statement but does not derive the two exact native components from ordinary LWE/RLWE. |
| Security-only statistical removal of the complete one-circular KDM and zero-BRK terms | `SharedRandomnessOneCycle.CircularSmudging.tvDist_tgswEncrypt_encryptZero_le_sum`, `tvDist_generateBootstrappingKey_zero_le_shiftCost`, `secretContinuationAdvantage_le_uniformRowBound`, `secretContinuationAdvantage_discreteGaussian_le`, `FiniteProduct.tvDist_uniform_le_of_addShiftDistance_le`, `CircularSmudging.tvDist_discreteGaussian_uniform_le_universalRowBound`, `Asymptotic.CircularSecurity.discreteGaussianCircularSmudgingBound_negligible_of_window`, `ringErrorGap_discreteGaussian_negligible`, `implementationSecureAgainst_of_discreteGaussianWindow_and_batchLWE`, `implementationEvaluationSecureAgainst_of_discreteGaussianWindow_and_batchLWE` | Implemented exactly. The exact native gadget phase of every real self-BRK row is shifted into its independent body error, and total-variation data processing lifts the row costs through the complete BRK, real shared KSK, arbitrary secret-dependent adaptive continuation, and public evaluation. This simultaneously covers diagonal and square-free components rather than assuming either computationally hard. For certified coefficientwise discrete Gaussian noise the checked finite circular loss is `prefixDimension * rowCount(1,levels) * ringDegree * scalarLinearShiftBound(certificate,q/2)`. A new finite-group averaging theorem shows that a never-failing sampler stable under every additive shift is itself close to exact uniform; applied coefficientwise, the one-draw ring-error gap is bounded by `ringDegree * scalarLinearShiftBound(certificate,q/2)`. Polynomial layout and degree, negligible certificate error, a fitting Gaussian window, and negligible `(q/2)/(window+1)` make both losses negligible. The strongest end-to-end adaptive and public-evaluation theorems therefore retain only ordinary batch LWE: they have neither a circular/KDM premise nor a zero-BRK auxiliary-input premise. No correctness claim is made, since the required shift-tolerant noise may be too wide for refresh correctness. |
| Native monomial KDM as auxiliary-input CircLWE | `FormalProof4FHE.LWE.AuxiliaryInput.kdmAdvantage_le_circularLwe_add_zeroLwe`, `TFHE.Native.BootstrapSecurity.MonomialKDM.AuxiliaryInput.kdmAdvantage_eq_monomial`, `monomialAdvantage_le_circularLwe_add_zeroLwe`, `Asymptotic.MonomialKDM.AuxiliaryInput.adaptiveSecurityGame_secureAgainst_iff_circularLWE` | Implemented exactly. The PKC 2024-style real/zero/uniform game retains the real KSK as fixed secret-dependent side information. Its real and zero endpoints are the existing native monomial games, and both directions of the finite and asymptotic equivalence are checked modulo one explicit zero-message-versus-uniform side-information term for arbitrary continuations. This names the remaining real-versus-uniform native CircLWE endpoint; it does not derive that circular premise from ordinary LWE or RLWE |
| Exact scalar-secret randomization of native CircLWE views | `FormalProof4FHE.TFHE.Native.ScalarSecretRandomization.transformBatch_batchEncrypt_evalDist`, `toggleTGSW_centeredBinomial_encrypt_evalDist`, `transform_realEvaluationKeyPair_centeredBinomial_evalDist`, `maskedSecret_uniform_evalDist`, `sampleMaskedRealScalarView_evalDist`, `sampleMaskedUniformScalarView_evalDist` | Implemented exactly for positive-degree native rings with centered-binomial BRK noise. A fixed binary mask transports the scalar secret simultaneously through the complete real BRK+KSK view and the uniform-BRK+real-KSK endpoint; sampling that mask uniformly is proved to produce a genuinely fresh uniform scalar key and its corresponding view. The public transform is bijective and adds no loss. The transform holds the ring key fixed; the separate checked KSK recovery result below completes it after scalar recovery |
| Exact native auxiliary-input CircLWE search experiment | `FormalProof4FHE.LWE.AuxiliaryInput.Search.game_exactRecoveryProblem_eq_realGame`, `TFHE.Native.BootstrapSecurity.MonomialKDM.AuxiliaryInput.Search.game_eq_nativeRealContinuationGame`, `fixedSecretRealView_evalDist_eq_native`, `sampleMasked_fixedSecretRealView_centeredBinomial_evalDist` | Implemented exactly. A solver receives only the native monomial BRK and correlated real KSK and returns a candidate paired scalar/ring secret; the experiment checks exact recovery and is proved equal to the existing native monomial-KDM real continuation game. The centered-binomial scalar-mask coupling is also connected directly to this search view and yields a fresh scalar key for every fixed ring key. This defines and aligns the search endpoint. The KSK-first row below constructs a solver from its opposite-edge decision endpoint, while the original uniform-BRK decision endpoint remains open |
| Native scalar-mask candidate-view audit | `FormalProof4FHE.TFHE.Native.ScalarSecretRandomization.transform_uniformSecretView_evalDist`, `TFHE.Native.BootstrapSecurity.MonomialKDM.AuxiliaryInput.Search.PairedRecovery.CoordinateRecovery.ScalarMaskCandidateView.transform_realPublicView_centeredBinomial_evalDist`, `coordinateSource_randomizeContext_centeredBinomial_evalDist`, `candidateCheckGap_toCandidateCheck_eq_zero`, `toAveraged` | Implemented exactly for centered-binomial BRK noise and arbitrary KSK noise. Averaging fixed-mask transport over the native uniform scalar and ring keys preserves the complete real BRK+KSK endpoint. The resulting averaged transformer has zero correct-view error, while its wrong-view error is exactly `TV(realPublicView, uniformPublicView)`. Since scalar masking ignores the candidate, every public distinguisher has candidate-check gap exactly zero. This formally rules out treating secret rerandomization alone as search-to-decision and isolates the still-open candidate-dependent shifted-function/rank-freshness step that must make a wrong candidate uniform |
| Exact KSK-first scalar-coordinate search-to-decision | `FormalProof4FHE.TFHE.Native.KeySwitchCandidateRandomization.assembleCandidate_bijective`, `randomizeKeySwitchKey_correct_evalDist`, `randomizeKeySwitchKey_wrong_evalDist`, `CoordinateRecovery.KeySwitchFirstCandidateView.coordinateSource_randomizeContext_wrong_evalDist`, `candidateCheckGap_eq_keySwitchDecisionAdvantage`, `one_sub_sum_keySwitchDecisionError_le_pairedSearchSuccess_centeredBinomial` | Implemented exactly. Fresh randomness is added to one scalar-coordinate row of the complete KSK challenge and the candidate bit times that randomness is added to every body. A correct candidate is a challenge translation and preserves the real KSK law. For a wrong binary candidate the coefficient difference is `±1`; the checked explicit inverse proves that the full transformed KSK is canonical uniform over any finite commutative ring, independently of the fixed gadget messages and error values. With the real BRK retained, the candidate gap equals the real-KSK versus uniform-KSK public advantage exactly. Coordinate assembly and centered-binomial KSK completion yield paired-secret recovery with lower bound `1 - ∑ᵢ ofReal((1 - advantage)/2)`. This is the opposite-edge decision endpoint; it neither makes the BRK uniform nor reduces native circular search hardness to ordinary LWE/RLWE |
| Checked KSK-first paired-search hardness transfer | `CoordinateRecovery.KeySwitchFirstSearchToDecision.publicAdvantage_eq_keySwitchDecisionAdvantage`, `successProbability_ofNativeSolver_eq`, `publicAdvantage_le_searchSuccess_add_oneShotLoss`, `reduction`, `nativePublicHardAgainst_of_nativeSearchHardness` | Implemented exactly for centered-binomial KSK noise under the public decoding margin. The KSK is packaged as the generic challenge and the correlated real BRK as auxiliary input; exact bind-swap laws identify those public and search games with the native BRK-first calling convention. The concrete coordinate solver and KSK decoder form a checked generic `Reduction`. Its loss is the explicit nonnegative deficit `max 0 (advantage - oneShotLowerBound.toReal)`, and native paired-search hardness plus a bound on that loss implies KSK-first public-decision hardness. No negligible bound for the one-shot loss is asserted; amplification or a stronger conditional-gap argument is still required for a production asymptotic claim |
| Fresh-view KSK-first whole-key amplification | `FormalProof4FHE.MajorityAmplification.vectorRecoveryGame_amplify_failure_le_of_common_average`, `CoordinateRecovery.KeySwitchFirstFreshView.fixedCandidateGap_eq_fixedOrientedGap`, `expectedFiberError_eq_keySwitchDecisionError`, `one_sub_freshAmplifiedError_le_pairedSuccess_centeredBinomial`, `nativePublicHardAgainst_of_freshSearchHardness` | Implemented exactly. The generic vector theorem uses independent base trials within each coordinate majority tree and charges one common bad-fiber term for the complete hidden vector: `failure ≤ ∑ᵢ amplifiedError(roundsᵢ, threshold) + averageFiberError/threshold`. An opaque native handle samples independent BRK+KSK views under one fixed key pair. The fixed-secret correct/wrong KSK laws show that all scalar coordinates share one conditional error, and its average is exactly `ofReal((1 - advantage)/2)`. Centered-binomial KSK decoding completes scalar recovery to both native keys without loss. Fresh-view paired-search hardness plus a bound on the explicit schedule-dependent deficit implies KSK-first public-decision hardness. Fresh-view search is a stronger, separately named premise; it is not proved equivalent to the single evaluation-key search problem or to ordinary LWE/RLWE |
| Finite-batch compilation of fresh-view KSK-first recovery | `FormalProof4FHE.FiniteProduct.evalDist_presample_fin_mOfFn`, `FormalProof4FHE.MajorityAmplification.evalDist_sampleMajorityBatch_run`, `CoordinateRecovery.KeySwitchFirstFiniteView.viewCount_eq`, `evalDist_game_amplifiedSolver_eq_freshGame`, `nativePublicHardAgainst_of_finiteSearchHardness` | Implemented exactly. For one common depth `r`, the paired challenge contains exactly `lweDimension * 3^r + 1` independently sampled native BRK+KSK views under one hidden key pair. The first `lweDimension * 3^r` positions fill the coordinate majority trees and the final position supplies the checked KSK completion step. Front-loading the complete finite tape is proved distributionally equal to the fresh-query reduction, so bounded finite-batch paired-search hardness implies KSK-first public-decision hardness with the same explicit amplification loss. This eliminates an unrestricted-oracle premise for the concrete reduction; hardness of the resulting multi-view native circular-search problem is still a separate assumption and is not derived from ordinary LWE/RLWE or a single evaluation key |
| KSK-first finite-search composition to native cloud-key circular security | `generateZeroKeySwitchKey_uniformError_evalDist`, `circularAdvantage_le_decision_add_two_moduleLwe_add_lwe`, `circularHardAgainst_of_finiteSearch_and_lwe` | Implemented exactly for the cloud-key-only game. The checked path is real-BRK/real-KSK to real-BRK/uniform-KSK, then zero-BRK/uniform-KSK, then zero-BRK/zero-KSK. A zero-message KSK with uniform scalar errors is proved exactly uniform. The first hop is bounded by the finite-batch paired-search theorem and its explicit amplification loss; the middle hop costs two conventional binary-secret ring batch-LWE advantages; the last costs one conventional binary-secret scalar batch-LWE advantage. The result is a conditional circular-security theorem with no remaining post-cut circular term. Its nonstandard premise is still bounded multi-view native paired-search hardness, not ordinary LWE/RLWE. The next row gives the transcript-carrying adaptive extension. |
| Finite augmented-search foundation for bounded adaptive TFHE security | `Encryption.Adaptive.KeySwitchFirstSecurity.abs_signedAdvantage_real_le_decision_add_two_moduleLwe_add_inputLwe`, `Encryption.Adaptive.KeySwitchFirstFiniteView.viewCount_eq`, `one_sub_amplifiedErrorBound_le_successProbability`, `hardAgainst_of_finiteSearch_and_lwe` | Implemented exactly. The adaptive eager input tape is an explicit component of every public search view, so the candidate reduction never receives either hidden key. Correct-candidate KSK randomization preserves BRK, KSK, and tape; the wrong candidate makes only the KSK uniform. A common fixed-key fiber justifies majority amplification, and the finite challenge contains exactly `lweDimension * 3^rounds` real BRK+KSK+tape views. The full query-bounded adaptive theorem then adds two ordinary ring batch-module-LWE bounds and one ordinary scalar batch-LWE bound containing exactly `queryCount` input rows. The sole nonstandard premise in this route is bounded augmented native scalar-search hardness; no reduction of that premise from ordinary LWE/RLWE or from one evaluation key is claimed. |
| Asymptotic finite augmented-search TFHE security | `FormalProof4FHE.MajorityAmplification.amplifiedErrorReal_le_warmup_cooldown`, `three_pow_logarithmicRounds_le_polynomial`, `Encryption.Adaptive.KeySwitchFirstFiniteView.decisionAdvantage_le_two_mul_success_add_two_mul_balancedResidual`, `Encryption.Adaptive.Asymptotic.KeySwitchFirstFiniteView.tendsto_pow_mul_balancedResidual_negligibilitySchedule_zero`, `secureAgainst_of_universal_finiteSearch_and_lwe`, `CenteredBinomial.Family.secureAgainst_of_universal_finiteSearch_and_lwe` | Implemented conditionally in VCVio's negligible-function framework, with the amplification residual discharged internally. A polynomial-view schedule carries a majority depth, a nonzero scalar-coordinate witness, and a polynomial bound on the exact `lweDimension * 3^rounds` independent BRK+KSK+input-tape views. Choosing threshold `(2 - decisionAdvantage)/4` proves `decisionAdvantage ≤ 2 * searchSuccess + 2 * summedMajorityError`; capping the error as `min(summedMajorityError, decisionAdvantage / 2)` preserves the bound and handles zero-advantage families. The quantitative recurrence proof uses logarithmically many warm-up rounds to turn any inverse-polynomial advantage into constant bias, then logarithmically many cooling rounds to suppress error. For each exponent in superpolynomial decay it chooses a corresponding schedule, proves `3^rounds` polynomial, absorbs polynomial scalar-dimension growth, and bounds the scaled residual by a constant times `(securityParameter + 1)⁻²`. Consequently, universal polynomial-view augmented scalar-search hardness, two ordinary binary-secret ring batch-module-LWE games after the uniform-KSK cut, and one ordinary scalar batch-LWE game imply adaptive TFHE security; no separate residual-negligibility hypothesis remains. The centered-binomial specialization proves sampler totality and supplies the dimension polynomial exactly. Fixed-schedule residual and coordinate-error endpoints remain available. Universal augmented native search hardness is the sole nonstandard cryptographic premise in this route and is not derived from ordinary LWE/RLWE. |
| Full-transcript circular-decision normalization of augmented search | `LWE.AuxiliaryInput.Search.successProbability_exactRecovery_le_circularLwe_add_uniform`, `probOutput_uniformSecret_recovery_eq_inv_card`, `Encryption.Adaptive.KeySwitchFirstFiniteView.successProbability_le_batchCircularAdvantage_add_guess`, `Asymptotic.KeySwitchFirstFiniteView.searchSecurityGame_secureAgainst_of_batchCircular`, `secureAgainst_of_universal_batchCircular_and_lwe`, `CenteredBinomial.EndToEnd.secureAgainst_of_universal_batchCircular_and_lwe` | Implemented exactly and asymptotically. The finite real challenge is the complete same-secret batch of BRK, KSK, and bounded input-tape views; its comparison endpoint is sampled independently of the scalar key. Every public solver's endpoint recovery probability is therefore exactly `2^(-lweDimension)`, not an assumed search-hardness term. If the scalar dimension dominates the security parameter, this baseline is proved negligible, and universal full-transcript circular decision security plus the three ordinary post-cut LWE games implies adaptive TFHE security. The executable centered-binomial family and exact-rotation `q = 2N` family are instantiated. This remains a useful stronger normalization; the next row gives the sharper separation of its BRK and scalar-LWE components. |
| Native one-challenge CircLWE, BRK batching, and conventional scalar search-LWE decomposition | `LWE.AuxiliaryInput.Batch.advantage_eq_card_mul_randomHybrid`, `MajorityAmplification.evalDist_vectorMajorityBatchEquiv_sample`, `KeySwitchFirstFiniteView.bootstrapBatchCircularAdvantage_eq_viewCount_mul_nativeCircularLwe`, `fixedUniformBootstrapView_evalDist_eq_fixedSideLweView`, `sideLweSearchExperiment_evalDist_eq_flat`, `successProbability_le_bootstrapBatchCircular_add_ordinarySearchLwe`, `LWE.TwoBlock.searchExperiment_evalDist_eq_batch`, `Asymptotic.KeySwitchFirstFiniteView.bootstrapBatchCircularSecurityGame_secureAgainst_of_nativeCircularLWE`, `searchSecurityGame_secureAgainst_of_bootstrapCircular_and_ordinarySearchLwe`, `secureAgainst_of_universal_nativeCircular_ordinarySearchLwe_and_lwe`, `CenteredBinomial.EndToEnd.secureAgainst_of_universal_nativeCircular_ordinarySearchLwe_and_lwe` | Implemented exactly, finitely, and asymptotically. Replacing only the polynomial same-secret batch of real BRKs by uniform BRKs is isolated while real KSK and input-tape side information is retained. A generic randomized hybrid embeds one native auxiliary-input CircLWE challenge at a uniformly selected coordinate, samples uniform BRKs before it and real same-secret BRKs after it, and preserves a fresh correlated auxiliary input at every coordinate. Exact majority-tree flattening proves that the concrete batch advantage equals `viewCount = lweDimension * 3^rounds` times this one-challenge advantage; the certified polynomial view bound absorbs that loss asymptotically. At the uniform-BRK endpoint, all KSK rows become one scalar-LWE matrix with `views * ((ringRank * degree) * keySwitchLevels)` columns and all input rows a second matrix with `views * queryCount` columns under the same recovered binary key. A search-preserving equivalence proves exact equality with conventional heterogeneous two-block binary-secret search LWE. Equal scalar noises concatenate both blocks into one ordinary batch, and the new fixed-schedule and universal theorems preserve that normalization asymptotically. Consequently the exact-rotation adaptive TFHE theorem consumes the existing native one-challenge auxiliary-input CircLWE game, one ordinary combined-batch scalar search-LWE game, and the three post-cut LWE games. The remaining circular boundary is native auxiliary-input CircLWE itself, which is deliberately not claimed to follow from ordinary RLWE. |
| Centered-binomial KSK completion of scalar search | `FormalProof4FHE.TFHE.keyExtractEquiv`, `TFHE.Native.KeySwitchRecovery.recoverRingSecret_eq_of_mem_support_generate_centeredBinomial`, `TFHE.Native.BootstrapSecurity.MonomialKDM.AuxiliaryInput.Search.PairedRecovery.game_completeScalarSolver_eq_scalarGame`, `successProbability_completeScalarSolver_eq` | Implemented exactly under the public margin `2 * keySwitchEta < centeredDistance 0 gadget[level]`. Once a scalar candidate is correct, nearest-codeword decryption of the retained real KSK recovers every extracted ring-key coefficient and `keyUnextract` reconstructs the native ring key. Completing a scalar solver therefore preserves its success probability exactly, despite arbitrary dependence of that solver on the BRK and KSK |
| Scalar coordinate recovery and whole-key union bound | `FormalProof4FHE.FiniteProduct.probEvent_fin_mOfFn_apply`, `FormalProof4FHE.BinaryGuessCheck.successProbability_eq_half_add_orientedGap`, `FormalProof4FHE.MajorityAmplification.recoveryGame_amplify_failure_le`, `TFHE.Native.BootstrapSecurity.MonomialKDM.AuxiliaryInput.Search.PairedRecovery.CoordinateRecovery.PointwiseCandidateViewTransformer.decisionAdvantage_sub_errors_le_pointwiseCandidateCheckGap`, `coordinateGame_amplifiedTesterOfCheck_failureProbability_le_of_pointwiseGap`, `one_sub_sum_coordinateGameError_le_scalarSuccess` | Implemented exactly. Randomized per-coordinate tests share the same real BRK+KSK view and use independent internal draws only after that view is fixed. Their standalone failure probabilities are the exact coordinate marginals of the assembled candidate, and a finite union bound gives whole-scalar-key success at least `1 - ∑ᵢ εᵢ`. The executable majority-of-three tree has exact recurrence `e ↦ e²(1 + 2(1 - e))`; its shared-context theorem soundly iterates the conditional gap `decisionAdvantage - correctError - wrongError` |
| Pointwise-freshness overlap audit and averaged fallback | `PointwiseCandidateViewTransformer.realUniformDistance_le_errors_of_context_overlap`, `FormalProof4FHE.MajorityAmplification.recoveryGame_amplify_failure_le_of_average`, `AveragedCandidateViewTransformer.decisionAdvantage_sub_errors_le_candidateCheckGap`, `amplifiedCoordinateFailure_le_threshold`, `Widened.AveragedCandidateViewTransformerReduction.toPairedSecretReduction` | Implemented. If one fixed public context supports both hidden scalar bits, any pointwise transformer forces the statistical real/uniform endpoint distance to be at most `correctError + wrongError`; this formally exposes when the pointwise contract is too strong. The averaged interface is strictly weaker and always amplifies soundly with the explicit bound `amplifiedError(rounds, τ) + averageError/τ`. That bound is carried through the whole-scalar-key union bound and exact centered-binomial KSK completion. The division term cannot generally be discarded, so an averaged nonnegligible decision advantage is not silently promoted to a uniform conditional gap |
| Narrow centered-binomial search to widened CircLWE decision accounting | `FormalProof4FHE.TFHE.Native.BootstrapSecurity.MonomialKDM.AuxiliaryInput.SearchToDecision.Widened.PointwiseCandidateViewTransformerReduction.toCoordinateSecretReduction`, `AveragedCandidateViewTransformerReduction.toCoordinateSecretReduction`, both `toPairedSecretReduction` adapters, `publicHardAgainst_of_pairedSecretReduction` | Implemented. The source recovery view uses executable centered-binomial errors while the target decision view may use arbitrary wider executable ring/scalar samplers. Pointwise or averaged view errors are subtracted from the target decision advantage, the appropriate shared-context amplification bound is charged coordinatewise, the whole-key union bound and KSK completion are automatic, and narrow search hardness transfers with exactly the resulting additive loss. The pointwise route retains its genuinely used nonnegative support-wise gap premise. The unused effective-gap premise has been removed from the averaged interfaces; that route instead keeps the explicit positive threshold and bad-context division term. No equality of narrow and wide samplers is assumed |
| Native conditional residual smudging and pointwise/averaged candidate-view adapters | `FormalProof4FHE.TFHE.TLWE.tvDist_batchEncryptWithResidual_batchEncrypt_le_sum`, `TGSW.tvDist_directEncryptWithResidual_directEncrypt_le_sum`, `TFHE.Native.ConditionalSmudging.tvDist_generateResidualEvaluationKeyPair_generateMonomial_le`, `TFHE.Native.ResidualCandidateView.tvDist_freshResidualRealView_realPublicView_le`, `tvDist_averagedResidualRealView_realPublicView_le`, `tvDist_freshSampledResidualRealView_realPublicView_le`, `tvDist_averagedSampledResidualRealView_realPublicView_le`, `tvDist_averagedResidualUniformView_uniformPublicView_le`, `ResidualCandidateViewTransformer.toPointwise`, `AveragedResidualCandidateViewTransformer.toAveraged`, `AveragedResidualCandidateViewTransformerReduction.publicHardAgainst_of_search` | Implemented for arbitrary executable finite target-error samplers. For every fixed evaluator residual, body smudging costs at most the sum of scalar translation distances. The native lift accounts separately for every BRK and KSK row; the correct normal form approaches the exact monomial-CircLWE real endpoint, while the wrong normal form keeps an exactly uniform BRK and pays only the KSK residual cost. The correct augmented theorem now also accepts a residual sampled after the fresh secret pair: explicit zero failure and a bound for every supported residual imply the same target distance, without assuming residual independence. The pointwise and averaged fixed-residual adapters remain, while the concrete frontend below bypasses the overly strong exact wrong normal form and uses a sampled-residual-to-direct statistical hierarchy. The concrete residual sampler and its phase law are now fixed; quantitative output-mask/error-law freshness, wrong-branch distance, and residual bounds remain open. |
| Asymptotic averaged-residual CircLWE and growing-family endpoint | `TFHE.Native.ResidualCandidateView.Asymptotic.publicCircularLWE_advantage_le_search_add_loss`, `publicCircularLWESecurityGame_secureAgainst_of_search_and_loss`, `circularLWESecurityGame_advantage_publicContinuationFamily`, `circularLWESecurityGame_secureAgainst_publicContinuations`, `monomialSecurityGame_secureAgainst_publicContinuations_of_publicCircular_and_zero`, `CenteredBinomial.GrowingNoiseEndToEnd.centeredDistance_zero_keySwitchGadget_recoveryLevel`, `keySwitchRecoveryMargin`, `publicCircularLWESecurityGame_secureAgainst_of_search_and_residual`, `nativeMonomialSecurityGame_secureAgainst_publicContinuations_of_search_residual_and_zero` | Implemented conditionally and with the continuation boundary made exact. The security-parameter-indexed public CircLWE advantage is bounded pointwise by success of the generated narrow centered-binomial paired-search solver plus the residual reduction's explicit smudging/threshold/amplification loss. Negligibility of those two terms yields public native CircLWE security. Embedding a public distinguisher as a continuation that ignores both secrets gives exact equality with the pre-existing native CircLWE game, and adding the separately named zero-message branch yields native monomial KDM security for precisely that public image class. In the concrete growing family, level one of the six-level base-`2N` KSK gadget is proved to have centered distance exactly `2N`; the width-`λ+1` paired-recovery margin follows unconditionally. This older endpoint covers the public image class without the adaptive tape; the next row gives the exact tape-carrying bridge to the actual adaptive game. |
| Public augmented CircLWE bridge for the actual adaptive game | `Encryption.Adaptive.PublicAuxiliaryInputCircular.ScalarTransport.transform_sampleRealView_centeredBinomial_evalDist`, `sampleMaskedUniformBootstrapView_evalDist`, `bootstrapReplacementAdvantage_eq_publicKdmAdvantage`, `publicZeroLweAdvantage_toPublic_le_two_jointLwe`, `abs_signedAdvantage_real_le_publicCircular_add_two_jointLwe_add_uniformJointLwe`, `Encryption.Adaptive.Asymptotic.PublicAuxiliaryInputCircular.secureAgainst_of_publicCircular_and_jointLWE`, `Search.PairedRecovery.successProbability_completeScalarSolver_eq`, `CoordinateRecovery.AveragedCandidateViewTransformerReduction.toPairedSecretReduction`, `AugmentedResidual.AveragedResidualCandidateViewTransformer.toAveraged`, `AugmentedResidual.AveragedResidualCandidateViewTransformerReduction.publicHardAgainst_of_search`, `Asymptotic.PublicAuxiliaryInputCircular.AugmentedResidual.publicCircularLWESecurityGame_secureAgainst_of_search_and_loss`, `GrowingNoiseEndToEnd.AdaptivePublicCircular.securityGame_advantage_le_search_add_candidateLoss_add_three_jointLWE`, `secureAgainst_of_search_candidate_and_jointLWE`, `evaluationSecureAgainst_of_search_candidate_and_jointLWE` | Implemented finitely, asymptotically, and for the concrete growing centered-binomial family. The public auxiliary input is exactly `(KSK, bounded zero-message input tape)`, so the distinguisher sees the complete adaptive transcript seed but neither hidden key. Scalar XOR masking transports the BRK, KSK, and every tape row exactly. The honest adaptive real-to-zero BRK hop is the resulting public augmented KDM game; its zero branch is bounded by ordinary actual-context and uniform-BRK-context joint LWE. The augmented candidate frontend averages over the complete `(BRK, KSK, tape)` source, charges the sound threshold/bad-context loss, applies the scalar-coordinate union bound, and completes scalar recovery to paired-key recovery without loss. The concrete pointwise theorem eliminates the circular term entirely in favor of augmented paired-search success, candidate loss, and three ordinary joint-LWE terms. Security-only and publicly evaluated asymptotic endpoints use no correctness proposition. The executable shifted evaluator reaches the exact uniform endpoint conditionally, and its fixed three-term certificate plugs concrete correct-normal-form freshness, residual smudging, and branch-map distance into the same averaged interface. Remaining construction-specific inputs are negligible quantitative bounds for those terms and narrow paired-search hardness; no secret-aware continuation bridge remains. |
| One-coordinate circular prediction to security-only adaptive TFHE | `AveragedCandidateViewTransformer.coordinatePredictionBias_eq_candidateCheckGap`, `publicAdvantage_le_coordinatePredictionBias_add_errors`, `AugmentedCandidate.OneShot.publicCircularLWE_advantage_le_coordinatePrediction_add_error`, `publicCircularLWESecurityGame_secureAgainst_of_coordinatePrediction_and_error`, `AdaptivePublicCircular.securityGame_advantage_le_coordinatePrediction_add_statisticalError_add_three_jointLWE`, `secureAgainst_of_directCertificates_coordinatePrediction_and_jointLWE`, `evaluationSecureAgainst_of_coordinatePrediction_and_statisticalError_and_jointLWE`, `evaluationSecureAgainst_of_directCertificates_coordinatePrediction_and_jointLWE` | Implemented finitely, asymptotically, and for the growing centered-binomial TFHE family. One executable tester predicts a selected scalar-secret coordinate from one narrow augmented `(BRK, KSK, tape)` view. The exact public bound is prediction bias plus that coordinate's correct- and wrong-view errors; composing the checked zero-side hybrid adds three ordinary joint-LWE terms. No repetition, threshold, bad-context division, whole-key union bound, paired-search premise, or correctness proposition occurs. Direct-certificate theorems reduce the statistical premise to negligible selected-coordinate correct/freshness errors for both base and publicly evaluated confidentiality; public cloud-key-dependent evaluation has zero extra advantage loss. This is the preferred security-only endpoint when averaged whole-key amplification cannot be made negligible. Its remaining nonstandard computational premise is explicit one-coordinate native circular-prediction hardness; ordinary LWE/RLWE is not claimed to imply it. |
| Canonical error-only closure and support audit for security-only TFHE | `DiscreteGaussianTarget.GrowingNoise.canonicalCertificate_bound_negligible`, `canonicalWrongViewFiberLoss_le_of_goodFiberSecondMoment`, `CanonicalWrongViewGoodControlCertificate.fiberLoss_negligible`, `canonicalWrongViewNonbijectivityError`, `Native.ShiftedCandidateEvaluator.OffDiagonalNormalForm.errorOnlyResidualSampler_centeredBinomial_evalDist_eq_uniformDigitCoins`, `averagedOffDiagonalErrorOnlyL2Loss_centeredBinomial_ringSampler_eq_digitFiber`, `cInfNorm_centeredBinomialResidualFromGeneratedDigitCoins_le`, `one_sub_targetSupportBallMass_le_tvDist_generatedDigitResidual`, `canonicalAveragedOffDiagonalErrorOnlyL2Error_eq_digitFiber`, `DirectStatisticalCertificate.ofCenteredBinomialErrorOnlyL2`, `canonicalErrorOnlyL2ControlFailureDirectCertificateFamily`, `secureAgainst_of_canonicalErrorOnlyL2Losses_coordinatePrediction_controlFailure_and_jointLWE`, `evaluationSecureAgainst_of_canonicalErrorOnlyL2Losses_coordinatePrediction_controlFailure_and_jointLWE` | Implemented conditionally without a correctness proposition. Exact structured/direct equivalence and phase algebra remove the generated control's public masks, ring secret, and gadget message. Exact gadget capacity then replaces the uniform difference ciphertext by an IID base-digit tensor; centered-binomial sign symmetry removes the Boolean maximum; and source/control errors plus compiled targets are deterministic images of uniform bit-pair/ticket spaces. The complete selected off-diagonal quantity is therefore an explicit finite digit/bit-pair/ticket fiber-count average. Every real residual row also has the checked deterministic bound `eta + ((rank+1)*levels)*N^2*(base-1)*eta`. The norm-threshold theorem proves that one minus any target's mass in this support ball lower-bounds its TV distance from the real residual. This records the obstruction to treating the present exponentially wide Gaussian as a generic statistical-smudging target for a polynomially bounded residual. For the wrong view, the fallback capped-collision estimate permits a high-probability good-control set. The sharper endpoint now uses the exact probability that the single normalized generated-control map is non-bijective: on the complementary event the complete wrong public view is uniform simultaneously, so no BRK-coordinate or TGSW-row multiplier is charged. This exact event is propagated directly into both base and publicly evaluated confidentiality. The canonical theorem remains a sound implication from explicit sharp-diagonal, digit-fiber, control-bijectivity, circular-prediction, and joint-LWE premises; none is silently claimed from ordinary LWE/RLWE. A matching narrow target or a native auxiliary-input circular-security theorem remains necessary, and no correctness statement occurs. |
| Native TGSW internal product and CMux phase/residual normal forms | `FormalProof4FHE.TFHE.TGSW.phase_entry_internalProductWithDigits_eq_gadgetPhase_add_computedResidual`, `phase_entry_cmuxWithDigits_eq_gadgetPhase_add_computedResidual` | Implemented algebraically for arbitrary commutative rings and caller-supplied per-row gadget digits. Internal product exposes exactly the data-row error, decomposition-residual phase, and weighted control-row error; CMux adds the false-branch row error and encodes `m₀ + c·(m₁ - m₀)`, specializing to either branch for Boolean `c`. These theorems do not assert fresh or uniform output masks. |
| Executable native shifted-candidate frontend | `Native.ShiftedCandidateEvaluator.differenceDigits_decomposes`, `structuredBootstrappingKey_homogeneousPart`, `phase_entry_selectBootstrappingKey_correctResidual`, `rowBranchTransform_eq_conjugate`, `rowBranchFresh_iff_controlBranchFresh`, `controlBranchTransform_eq_oneMessageRowTransform`, `branchFresh_of_rowwiseBranchFresh`, `AugmentedResidual.NativeShifted.controlBranchTransform_transported_wrong`, `averagedWrongBranchControlFailure_eq_selectedControlFailure`, `tvDist_averagedWrongTransform_uniformPublicView_le_averagedWrongBranchSelectedControlFailure`, `sampleConditionedBitAndMask_evalDist`, `sampleConditionedBitAndCoin_evalDist`, `phase_transformWithCoin_correct`, `phase_transformWithConditionedCoin_correct`, `averagedUniformized_evalDist_eq_uniformPublicView`, `ConcreteStatisticalCertificate.toDirect`, `ConcreteStatisticalCertificate.toAveraged` | Implemented construction-specifically through the sound statistical security boundary. The selected BRK entry is toggled by the candidate and controls an executable exact-decomposition CMux across the full BRK. Every arbitrary public source BRK is exactly its declared binary gadget message plus a canonical homogeneous remainder, so the correct candidate has an exact rowwise target gadget phase plus the concrete computed residual without a source-generation premise. For the wrong branch, every apparent data-row map is exactly conjugate by translation to one control-only map. Exact recomposition writes that normalized map as identity plus a digit-weighted homogeneous-control perturbation, so all named row failures are the same event rather than a double union. Complementary-candidate toggling cancels scalar transport exactly, and projection leaves only the original hidden bit and selected TRGSW control. The complete wrong view is bounded by this one minimal-marginal failure probability, permitting rare bad controls without a BRK-coordinate or row-count factor. Conditioning the selected uniform mask coordinate on the target bit is an exact distributional reparameterization, including the independent uniform true-branch BRK, and gives a total concrete residual sampler. The direct certificate consumes an overall averaged wrong-view bound; the older support-wise and row-union premises remain compatibility routes. Open work is a negligible bound or sharper direct statistical theorem for the explicit selected-control perturbation, compatible correct-side residual parameters, and paired-search hardness. |
| Quantitative native shifted-residual and certified discrete-Gaussian smudging | `Native.ShiftedResidualBounds.rowError_toggleTGSW`, `cInfNorm_candidateControl_correct_le`, `cInfNorm_correctBootstrappingResidual_le_centeredBinomialBound_of_source`, `cInfNorm_correctBootstrappingResidual_le_universalBound`, `cInfNorm_transformMonomialBootstrappingKey_centeredBinomial_le_eta`, `ModularGaussian.shiftDistance_zsmul_le`, `shiftDistance_torusDistribution_le_natAbs_mul_unit`, `shiftDistance_discreteGaussian_unit_eq_mass_zero`, `shiftDistance_discreteGaussian_unit_le_exp_half_div_nat_succ`, `DiscreteGaussianSampler.scalarLinearShiftBound_le_exp_half_window`, `addShiftDistance_ringSampler_le_exp_half_window`, `Native.ConditionalSmudging.bootstrappingSmudgingCost_discreteGaussian_le_exp_half_window`, `AugmentedResidual.NativeShifted.pairedSource_project_evalDist`, `cInfNorm_correctResidualAtCoupledTarget_le_centeredBinomialBound`, `tvDist_coupledAveragedResidualRealView_realPublicView_le_exp_half_window`, `coupledCenteredBinomialDiscreteGaussianLinearSmudgingError_le_exp_half_window`, `Native.ShiftedDiscreteGaussian.Asymptotic.PolynomialGrowth.centeredBinomialResidualBound_le_polynomial`, `correctSmudgingError_negligible_of_two_pow_window`, `candidateCorrectError_negligible_of_two_pow_window`, `polynomiallyManyCandidateCorrectErrors_negligible_of_two_pow_window`, `GrowingNoise.correctSmudgingError_negligible_of_two_pow_window`, `DirectStatisticalCertificate.ofCoupledCenteredBinomialDiscreteGaussianLinearSmudging` | Implemented through the averaged coupled and asymptotic endpoints. The correct residual is one retained source-row error plus the exact digit-weighted zero-control row error; toggling and scalar-XOR key transport preserve row norms exactly. Translation subadditivity reduces every bounded modular shift to its centered magnitude times one integer-Gaussian unit-shift distance, which is proved exactly equal to the centered discrete Gaussian's mass at zero and bounded by `exp(1/2)/(W+1)` for every natural `W ≤ αq`. Polynomial bounds for degree, rank, dimension, gadget levels/base, and source width now mechanically bound both the complete BRK layout and centered-binomial residual. Negligible ticket-certificate error plus a checked `2^λ ≤ αq` window makes the full correct-side loss negligible, including after addition of negligible normal-form error and polynomially many uses. The growing centered-binomial dimensions instantiate the polynomial-growth certificate. Their current polynomial modulus is explicitly not claimed to support the exponential window; a correctness-compatible wide-Gaussian parameter family and concrete negligible-error ticket tables remain construction inputs. The independent-pair `q / 2` fallback remains sound but generally too loose. |
| Independent-difference audit of the shifted evaluator normal form | `Native.ShiftedCandidateEvaluator.differenceFromSource_uniform_evalDist`, `source_trueBranch_to_independentDifference_evalDist`, `differenceDigits_addDifference`, `correctBootstrappingResidual_addDifference_eq_sourceError_add_controlResidual`, `cInfNorm_independentControlResidual_le`, `AugmentedResidual.NativeShifted.transform_evalDist_eq_transformFromDifference`, `transformWithDifference_challenge_correct_ciphertext`, `phase_transformWithDifference_eq_gadgetPhase_add_sourceError_add_controlResidual` | Implemented exactly. Translation by any positive-degree source BRK bijects the complete finite BRK space, so the evaluator's uniform true branch is equivalently an independent uniform difference. Under that parametrization every gadget digit is source-independent, the correct output retains its transported source ciphertext, and the full phase residual splits into the original source-row error plus a separately bounded zero-control perturbation. The complete adaptive transform distribution is unchanged. This identifies why the earlier full-residual normal form may double-count source noise. The next row closes complete-ciphertext translation for all off-diagonal entries; the selected control coordinate remains correlated with the retained source entry. |
| Whole-key native shifted-CMux residual normal form and averaged diagonal isolation | `FiniteProduct.evalDist_bind_fin_mOfFn_two_coordinates`, `evalDist_bind_fin_mOfFn_pull_coordinate`, `TGSW.Translation.add_directEncrypt_evalDist`, `add_independent_directEncrypt_evalDist`, `Native.ShiftedCandidateEvaluator.OffDiagonalNormalForm.correctKeyExperiment_evalDist_eq_factorized`, `factorizedKeyExperiment_evalDist_eq_residualized`, `correctKeyExperiment_evalDist_eq_residualized`, `offDiagonalReplacedKeyExperiment_evalDist_eq_diagonalCompletion`, `tvDist_residualizedKeyExperiment_offDiagonalReplaced_le`, `tvDist_correctKeyExperiment_generateDirectBootstrappingKey_le_averagedDiagonal`, `tvDist_correctKeyExperiment_generateDirectBootstrappingKey_le_twoSamplers` | Implemented exactly. The selected control is pulled out once while all nonselected source entries and all difference entries become conditionally independent coordinate samplers; every off-diagonal coordinate is then residualized simultaneously by bijective mask translation. Replacing just those off-diagonal residual encryptions costs their support-wise sum and leaves the actual diagonal unchanged. The intermediate key is proved exactly equal to the averaged self-correlated diagonal marginal followed by fresh independent completion, so data processing gives `TV(correct shifted key, fresh direct key) <= TV(averaged diagonal, fresh entry) + sum_(j != i) offDiagonalError(j)`. The strengthened two-sampler form permits distinct source and target error samplers and completes every replaced coordinate with the target sampler. This is strictly sharper than requiring a worst-case bound for every fixed control. The averaged diagonal is the sole explicit self-correlation obligation because its retained base and selected control are the same ciphertext; no independence premise is silently assumed there. |
| Selected-diagonal linear-operator and sharp marginal reduction | `Native.ShiftedCandidateEvaluator.DiagonalNormalForm.homogeneousTransform_batchAssemble_zero`, `diagonalExperiment_evalDist_eq_operator`, `tvDist_transformedChallenge_uniform_le_fiberLoss`, `bind_maskReplacedConditional_evalDist_eq_maskReplacedDiagonal`, `tvDist_operatorDiagonalExperiment_target_le_sharp`, `tvDist_diagonalExperiment_directEntry_le_worstCaseSharpOperatorLoss`, `WholeKeyRankCertificate.ofDiagonalOperatorAndMessageOneControlFiberLoss` | Implemented exactly through an explicit finite quantitative boundary. Fixing the evaluator's uniform difference ciphertext fixes all gadget digits, after which the selected self-correlated diagonal is one linear row operator applied simultaneously to every public TGSW mask column and to the source error vector. The transformed uniform challenge is bounded by the exact fiber-second-moment excess of that operator over the complete power-of-two ring matrix space; no field or linear digitizer premise is used. A sharper two-hop hybrid replaces only the challenge conditionally, then hides the difference inside one mixed transformed-error marginal, preserving smoothing that a conditional error bound would discard. The actual diagonal-to-fresh-entry distance is therefore at most the expected challenge-fiber loss plus the distance of this mixed error marginal from fresh target errors, maximized over the two possible scalar bits. The whole-key constructor installs that bound automatically together with the off-diagonal and message-one wrong-control fiber bounds. Negligibility of the two explicit diagonal terms for a chosen family remains quantitative work; the opaque diagonal-distance premise itself has been removed. |
| Direct selected-diagonal collision with retained transformed-error side information | `ConditionalCollision.tvDist_le_sidewiseL2Loss`, `conditionalFiberCollisionLoss_eq_cardinalityLoss`, `tvDist_uniformJointImage_sideIndependent_le_chiSquare`, `DiagonalNormalForm.tvDist_jointDiagonalPair_jointMaskReplaced_le`, `fixedErrorDiagonalCollisionLoss_eq_cardinalityLoss`, `tvDist_jointDiagonalPair_jointMaskReplaced_le_chiSquare`, `tvDist_operatorDiagonalExperiment_target_le_jointChiSquare`, `tvDist_diagonalExperiment_directEntry_le_worstCaseJointChiSquare`, `WholeKeyRankCertificate.ofDiagonalJointChiSquareAndMessageOneControlFiberLoss` | Implemented exactly. The complete uniform difference ciphertext and public challenge form one extractor input; the error transformed by the same difference is retained as side information. A side-wise finite collision inequality replaces only the transformed challenge by fresh uniform, without conditioning on the difference or assuming row-operator invertibility. Its probability-level loss is now proved equal to a closed normalized sum of joint- and side-fiber cardinalities. A second Pearson chi-square interface gives one global square-root bound suited to rank, codimension, or Fourier estimates; it is a counting-friendly relaxation, not claimed to improve the side-wise numerical bound. Both interfaces are averaged over the actual source errors, reconnected exactly to the executable diagonal operator, lifted to the selected entry, and installed in whole-key certificates. This bypasses the formally proved constant determinant obstruction. A negligible construction-specific estimate for either explicit fiber expression, together with the mixed-error distance, remains open. |
| Paired rectangular normal form and global collision budget for the direct diagonal | `ConditionalCollision.conditionalFiberCollisionPairCount_prod`, `conditionalFiberChiSquare_eq_secondMoment`, `card_div_le_zeroFiberCount_addHom`, `sum_sameSidePairWeight_div_scaledFiberCard_le_total_div`, `DiagonalNormalForm.pairedChallengeCollisionCount_eq_rowZeroFiberCard_pow`, `fixedErrorDiagonalCollisionPairCount_eq_baseline_add_excess`, `fixedErrorDiagonalChiSquare_eq_normalizedPairCollisionExcess`, `fixedErrorDiagonalNormalizedPairCollisionExcess_le_globalBudget`, `averagedSourceErrorDiagonalChiSquareLoss_le_globalDifferencePairCollisionBudget`, `WholeKeyRankCertificate.ofDiagonalGlobalPairCollisionBudgetAndMessageOneControlFiberLoss` | Implemented exactly. Squared conditional fibers are ordered collisions of two independent difference/challenge inputs. For each difference pair, challenge equality is the zero fiber of one additive row operator with twice the input width; its complete challenge zero-fiber cardinality is the row zero-fiber cardinality raised to the challenge dimension. The native conditional count is the uniform baseline plus a nonnegative rectangular-pair excess. Writing `D` for the difference-space size, `C` for the challenge-space size, `K_t` for a retained difference-fiber size, and `E_t` for its summed excess, the fixed-error Pearson divergence is exactly `sum_{K_t > 0} E_t / (D C K_t)`. It is further bounded by the source-error-independent total excess over all ordered difference pairs divided by `D C`. The exact normalized whole-key constructor preserves the `K_t` weights; a separate convenience constructor needs only two candidate-wise global budgets and no source-error-support premise, but can be looser because it replaces every nonempty `K_t` by one. A negligible estimate of the exact retained-fiber-weighted expression remains open. The source-independent global relaxation is now formally obstructed in the exact-capacity even-base regime, as recorded below. |
| Exact binary rectangular rank law, production native lift, and deficient-pair accounting | `DiagonalNormalForm.pairedTransposeMatrixEquiv`, `rqParityEval_mapMatrix_pairedRowMatrix_difference`, `mulVec_surjective_of_map_transpose_mulVec_injective`, `PowerOfTwoLocalRing.quotientCoefficientReduce_kernel_isNilpotent_powerOfTwo`, `rqParityEval_isLocalHom_powerOfTwo`, `differencePairChallengeCollisionExcess_eq_zero_of_binaryFullRank_powerOfTwo`, `differencePairBinaryRankFailureProbability_eq_count_div`, `totalDifferencePairChallengeCollisionExcess_le_rankFailureCount_mul_powerOfTwo`, `globalDifferencePairCollisionBudget_le_rankFailureRatio_mul_powerOfTwo`, `differencePairBinaryRankFailure_le` | Implemented exactly at exact gadget capacity with even base. The two independently uniform square binary reductions concatenate and transpose to an exactly uniform `2m`-by-`m` matrix. The finite-field theorem gives rank-failure probability at most `2 / 2^(m+1)`, while the earlier one-block square failure is at least `1/2`. The concrete rectangle is the transpose of the parity-reduced native paired row matrix. A generic local-homomorphism lift obtains native row surjectivity. The concrete parity map on `ZMod (2^k)[X]/(X^(2^d)+1)`, `k > 0`, reflects units because binary parity and coefficient reduction both have nilpotent kernels. Hence every binary-full-rank production pair has exactly zero collision excess. Deficient-pair magnitude is accounted for explicitly: if `B` is their ordered-pair count, `D` the difference cardinality, and `C` the challenge cardinality, then `B/D^2` is exactly the rank-failure probability, total excess is at most `B C^2`, and the relaxed global budget is at most `(B/D^2) D C`. This proves that rank-failure probability alone is insufficient; the following row gives the stronger rank-by-rank replacement. |
| Concrete growing-family paired-rank obstruction | `FiniteFieldRank.rankFailure_ge_inv_card_pow_rows`, `GrowingNoiseEndToEnd.decomposition_exactCapacity`, `paired_tgsw_rowCount`, `pairedBinaryRankFailure_eq_fixed`, `fixedPairedBinaryRankFailure_exact`, `pairedBinaryRankFailure_ge`, `pairedBinaryRankFailure_not_negligible`, `secureAgainst_and_refreshCorrect_and_pairedRankObstruction_of_nativeCircular_ordinarySearchLwe_cyclotomicRLWE` | Implemented exactly. The growing-noise family has ring rank one and six fixed gadget levels, hence `m = 12` and the paired binary matrix is uniformly `24`-by-`12` for every security parameter. Its failure probability is one fixed exact finite-field product, is at least `2^-24`, and is formally not negligible. A wrapper records this obstruction alongside the conditional cyclotomic-RLWE end-to-end security theorem, whose native auxiliary-input CircLWE premise remains explicit. This rules out using the residue-rank tail itself as a negligible certificate for this family; it does not establish that the actual retained-fiber collision loss is non-negligible. |
| Free native-image lift and rank-weighted zero-fiber budget | `ConditionalCollision.zeroFiberCard_mul_card_range_addHom_eq_card`, `DiagonalNormalForm.mulVec_injective_of_map_mulVec_injective`, `card_pow_mappedRank_le_card_matrixRange_of_local`, `rq_card_pow_differencePairBinaryRank_le_rowImageCard`, `pairedRowZeroFiberCard_mul_rqCard_pow_binaryRank_le_domainCard`, `differencePairChallengeCollisionExcess_le_of_binaryRank_local`, `globalDifferencePairCollisionBudget_le_binaryRankWeighted`, `fixedErrorDiagonalNormalizedPairCollisionExcess_le_binaryRankWeighted`, `globalDifferencePairCollisionBudget_le_binaryRankWeighted_powerOfTwo`, `WholeKeyRankCertificate.ofDiagonalBinaryRankWeightedBudgetAndMessageOneControlFiberLoss` | Implemented exactly. Every paired row operator satisfies `zeroFiberCard * imageCard = domainCard`. A basis of a rank-`r` reduced image is lifted through the surjective parity map; a generic local-homomorphism argument lifts its injectivity and proves that the native image contains at least `|Rq|^r` points. Thus every deficient pair receives the explicit row zero-fiber bound `rowDomainCard / |Rq|^r`, while full-rank pairs retain exact zero excess. Summing the individual rank envelopes gives a normalized source-independent budget that bounds the exact retained-fiber Pearson expression, selected-diagonal distance, and whole-key certificate. The production power-of-two specialization discharges locality automatically. This is strictly sharper than charging every deficient pair `C^2`, but refining this global envelope cannot prove negligibility in the exact-capacity even-base regime because its equal-difference slice already has a constant floor. Direct control of `sum E_t/(D C K_t)` remains open. |
| Diagonal-slice obstruction to the global pair budget | `DiagonalNormalForm.pairedSelfZeroFiberEquiv`, `pairedRowZeroFiberCard_self_eq_card_mul_kernelCard`, `challengeCard_le_differencePairChallengeCollisionExcess_self_of_rankFailure`, `diagonalRowRankFailureProbability_le_globalDifferencePairCollisionBudget`, `one_half_le_globalDifferencePairCollisionBudget`, `GrowingNoise.one_half_le_canonicalPostSmudgedSelectedDiagonalGlobalBudget`, `canonicalPostSmudgedSelectedDiagonalPairCollisionBound_not_negligible` | Implemented exactly. Equal hidden differences leave one complete challenge copy for every kernel element of the square row operator. Every bad equal-difference pair therefore contributes at least one challenge-cardinality unit of excess, so the normalized source-independent global budget is at least the original single-difference rank-failure probability. At exact capacity with positive levels and even base this is at least `1/2`; the canonical square-root convenience bound is at least `1/4` and is formally not negligible. This refutes only the unconditional global relaxation and its canonical compatibility premise. It does not lower-bound the exact retained-fiber loss, whose `K_t` weights may retain cancellation. |
| Exact retained-fiber equal/distinct collision certificates and native cokernel factor | `DiagonalNormalForm.differencePairChallengeCollisionExcess_self_eq_challengeCard_mul_kernelFactor`, `fixedErrorDiagonalNormalizedPairCollisionExcess_eq_self_add_distinct`, `fixedErrorDiagonalNormalizedSelfPairCollisionExcess_eq_kernelFiberAverage`, `pairedRowZeroFiberCard_eq_rowCard_mul_differencePairRowCokernelFactor`, `differencePairChallengeCollisionExcess_eq_challengeCard_mul_cokernelExcess`, `differencePairRowCokernelFactor_eq_one_of_binaryFullRank`, `fixedErrorDifferenceFiberDistinctCollisionAverageBound_of_cokernel`, `fixedErrorDiagonalNormalizedSelfPairCollisionExcess_le_fiberAverage_div_challengeCard`, `fixedErrorDiagonalNormalizedDistinctPairCollisionExcess_le_fiberAverage_div_challengeCard`, `averagedSourceErrorDiagonalSelfChiSquareLoss_le_fiberAverage`, `averagedSourceErrorDiagonalDistinctChiSquareLoss_le_fiberAverage`, `GrowingNoise.CanonicalSelectedDiagonalDistinctCokernelAverageCertificate.distinctMaskLoss_le`, `CanonicalSelectedDiagonalRetainedFiberAverageCertificate.maskLoss_le`, `secureAgainst_of_canonicalPostSmudgedSelectedDiagonalRetainedFiberAverage_coordinatePrediction_controlFailure_and_jointLWE`, `evaluationSecureAgainst_of_canonicalPostSmudgedSelectedDiagonalRetainedFiberAverage_coordinatePrediction_controlFailure_and_jointLWE` | Implemented exactly. The conditional Pearson excess is split into equal- and distinct-difference pairs before discarding any transformed-error fiber. A hidden difference ciphertext factors cardinality-wise into its challenge matrix and body/error vector. For a paired row map with row-space size `N` and image size `I`, the exact zero-fiber identity now yields `kernel = N * (N / I)`, so a fixed pair's complete collision excess is exactly `|Challenge| * ((N / I)^ringRank - 1)`. Full binary rank makes this cokernel factor one. Consequently the distinct certificate can bound the actual conditioned average native cokernel excess, instead of the coarser `|Rq|^corank` envelope; the challenge cardinality cancels exactly. The canonical discrete-Gaussian endpoint now accepts this exact conditioned cokernel statement directly and converts it to the retained collision certificate. A conditional within-fiber self-kernel average `B_self` and this distinct cokernel average `B_distinct` each contribute at most their bound divided by `|Challenge|`. The canonical unit-conditioned self term is now bounded negligibly; the distinct character-moment bound remains open. |
| Distribution-weighted retained-cokernel split and canonical unit-row event | `FiniteProduct.probEvent_fin_mOfFn_forall`, `Native.CenteredBinomialSourceParity.paritySampler_probOutput_zero`, `hasNonzeroParity_exists_isUnit`, `probEvent_not_hasNonzeroParity_sampleIID`, `DiagonalNormalForm.tvDist_jointDiagonalPair_jointMaskReplaced_le_goodBadRetainedCokernel`, `StaticDiagonal.tvDist_averagedPostSmudgedCorrectTransform_realPublicView_le_retainedCokernelGoodBad`, `GrowingNoise.gaussianModulus_eq_two_pow`, `canonicalRqParityEval_isLocalHom`, `canonicalSourceErrorHasNonzeroParity_exists_isUnit`, `canonicalSourceErrorBadProbability_negligible`, `CanonicalSelectedDiagonalNonzeroParityCokernelCertificate.maskLoss_negligible`, `secureAgainst_of_canonicalPostSmudgedNonzeroParityRetainedCokernel_coordinatePrediction_controlFailure_and_jointLWE` | Implemented exactly through the remaining good-event certificate. The proof no longer requires a support-wise cokernel estimate on exceptional centered-binomial source errors. One positive-width native ring error has an exactly fair residue under coefficient reduction and evaluation at one, so the probability that every TGSW source-error row has zero residue is exactly `2^-rowCount` and is negligible for the canonical growing family. The canonical modulus and negacyclic degree are proved to be positive powers of two; locality of the residue map therefore turns every nonzero-residue row into an actual unit of the native coefficient ring. A checked good/bad mixture charges the universal distance bound only with the real probability of the exceptional event and propagates this loss through the complete static mask, adaptive context, wide-noise view, and security-only endpoint. The conditioned self-kernel term is now closed on this event; statistically, the distinct character-moment estimate remains. Computationally, the native bilinear circular-coordinate prediction premise is still not derived from ordinary LWE/RLWE. |
| Exact valid-row product and two-column good/bad kernel moment | `FiniteRowKernelMoment.sum_constrainedFiberCard_pow_eq_sum_prod_simultaneousRowChoiceCard`, `DiagonalNormalForm.completableOmittedDigitTensorEquivRows`, `fixedErrorDifferenceKernelSum_eq_nonzeroSimultaneousRowMoment`, `completableOmittedDigitRow_eq_of_equalOffPivot_of_accepts_of_isUnitMinor`, `no_isUnit_retainedKernelColumnMinor_iff_parityDependent`, `card_retainedParityDependent_mul_two_pow_eq_two_mul_card`, `card_retainedParityDependentTuple_mul_two_pow_eq`, `sum_reconstructedSimultaneousRowChoiceProduct_le_good_add_bad_pow`, `fixedErrorDiagonalDistinctPairCokernelExcess_eq_rowProductPairSum` | Implemented exactly. The selected unit column is reconstructed algebraically from each assignment of the remaining small digit columns, and the retained fiber is an exact product of valid-row subtypes. A second pivot column and one proposed kernel vector give a two-equation system: when the selected/pivot minor is a unit, accepting rows inject into the digit space with both columns omitted. Over the production local ring, every such minor is nonunit exactly when the proposed value's binary parity vector lies on the two-element line generated by the source parity vector. Surjective parity evaluation gives the integral density identity `badCount * 2^m = 2 * valueCount`, and the simultaneous bad-tuple density is its exact power. The complete row-kernel moment is bounded by the two-column count off that event plus the one-column count on the exactly counted bad event. This is an absolute moment bound; converting it into the required retained-fiber average still needs a distribution-aware estimate that preserves each valid-fiber denominator, and the distinct-pair cokernel term remains. The separate intact TFHE circular-coordinate prediction reduction to ordinary LWE/RLWE also remains open. |
| Adaptive lift of whole-key diagonal isolation | `AugmentedResidual.NativeShifted.transformDirectBootstrappingKey_centeredBinomial_evalDist`, `averagedCorrectTransform_evalDist_eq_coupledDirectCorrectView`, `coupledDirectTargetView_evalDist_eq_realPublicView`, `tvDist_averagedCorrectTransform_realPublicView_le_offDiagonalIsolation`, `DirectStatisticalCertificate.ofCenteredBinomialOffDiagonalIsolation`, `maskedBranchExperiment_evalDist_eq_maskedUniform_of_wrongBranchFresh`, `tvDist_maskedBranchExperiment_maskedUniform_eq_zero_of_wrongBranchFresh`, `tvDist_averagedWrongTransform_uniformPublicView_le_averagedWrongBranchSelectedControlFailure` | Implemented exactly through the remaining statistical premises. Centered-binomial scalar transport converts the real source BRK exactly to the direct sampler under the masked scalar secret. Independent sampler reordering identifies the actual averaged correct evaluator with the fixed-secret coupling, while unused source/true-branch coins erase and the target monomial presentation identifies the target coupling exactly with the ordinary augmented real public view. The retained transported KSK and bounded input tape add no loss. The direct statistical certificate is constructed from one averaged diagonal bound per selected coordinate, conditionally independent off-diagonal source-to-target bounds, and one fully averaged wrong-view bound. The diagonal operator constructor now supplies that averaged diagonal bound from its explicit challenge-fiber and mixed-error quantities. When exact fixed-mask `WrongBranchFresh` is available, the wrong-view term is zero. Otherwise it can be supplied by the minimal hidden-bit/selected-control failure probability; the joint context/mask and row-union versions remain proved compatibility bounds. The target sampler is arbitrary, so certified discrete Gaussian is an immediate instantiation at the type level. Quantitative challenge-fiber, mixed-error, off-diagonal, and selected-control estimates remain open for native parameters. |
| Native whole-key rank premise through final adaptive TFHE security | `AugmentedResidual.NativeShifted.WholeKeyRankCertificate`, `DiscreteGaussianWholeKeyRankCertificate`, `WholeKeyRankCertificate.ofWrongBranchFresh`, `WholeKeyRankCertificate.ofMaskedRowBranchDistance`, `WholeKeyRankCertificate.ofAveragedRowwiseFailure`, `WholeKeyRankCertificate.ofAveragedControlFailure`, `WholeKeyRankCertificate.ofDiagonalOperatorAndMessageOneControlFiberLoss`, `averagedWrongBranchControlFailure_eq_selectedControlFailure`, `WholeKeyRankCertificate.toDirect`, `toAveragedReductionSameKeySwitch`, `Asymptotic.PublicAuxiliaryInputCircular.AugmentedCandidate.publicCircularLWE_advantage_le_search_add_loss`, `publicCircularLWESecurityGame_secureAgainst_of_search_and_loss`, `GrowingNoiseEndToEnd.AdaptivePublicCircular.secureAgainst_of_search_candidate_and_jointLWE` | Implemented conditionally and end to end. The named certificate records exactly the correct-side, off-diagonal, and wrong-branch statistical distances and explicitly asserts no generic ordinary-LWE implication. Its exact-freshness constructor accepts fixed-mask wrong-branch bijectivity and makes the freshness error definitionally zero. Its compatibility constructors accept mask-averaged row-map defects or the joint rowwise bad event. The normalized-control constructor uses the minimal original hidden-bit/selected-control marginal, and the new combined constructor replaces the opaque diagonal premise by the exact challenge-fiber plus mixed-error reduction while also installing the message-one wrong-control fiber loss. The certificate builds the finite averaged paired-search reduction once amplification rounds and a positive threshold schedule are supplied; there is no separate averaged effective-gap premise. The general asymptotic adapter bounds public augmented CircLWE by narrow paired-search success plus the direct candidate loss and proves negligibility composition. The concrete growing centered-binomial endpoint combines this with ordinary joint LWE to conclude adaptive confidentiality without a correctness premise; public evaluation is lossless, and refresh remains an independent optional conclusion. The unresolved cryptographic work is quantitative: bound the wrong-control fiber excess, the diagonal challenge-fiber and mixed-error terms, and the off-diagonal loss for a chosen family. The whole-key route also needs paired-search hardness and negligible thresholded loss; the one-shot row above needs only the selected-coordinate errors and its explicit circular-prediction premise. |
| Adaptive auxiliary-input zero side to ordinary LWE | `FormalProof4FHE.TFHE.Native.BootstrapSecurity.generateZeroBootstrappingKey_uniformError_evalDist`, `MonomialKDM.AuxiliaryInput.adaptiveZeroLweAdvantage_le_two_jointLwe`, `adaptiveZeroLweAdvantage_le_two_batchLwe_of_same_noise`, `Asymptotic.MonomialKDM.AuxiliaryInput.adaptiveZeroLWESecurityGame_secureAgainst_of_batchLWE`, `adaptiveSecurityGame_secureAgainst_of_circularLWE_and_batchLWE` | Implemented exactly for continuations induced by query-bounded adaptive TFHE adversaries. A zero BRK with uniform ring errors is exactly uniform by fixed-translation and transcript-assembly bijections. Factoring through its fair hidden-bit game bounds the zero-side advantage by two scalar joint-LWE games, one in the actual zero-BRK context and one in the uniform-BRK context; equal KSK/input noise flattens both to ordinary binary-secret batch LWE. Thus native adaptive monomial-KDM follows from auxiliary-input CircLWE plus batch LWE without an independent zero-side assumption |
| Native BRK replacement after cutting the opposite KSK edge | `FormalProof4FHE.TFHE.Native.BootstrapCutSecurity.cutBootstrapReplacementAdvantage_le_two_batchModuleLwe`, `FormalProof4FHE.TFHE.Encryption.CutCycleSecurity.oneTimeCutBootstrapReplacementAdvantage_le_two_batchModuleLwe` | Implemented from two conventional binary-secret ring batch-LWE advantages, each with `lweDimension * TGSW.rowCount` samples. Native sampler regrouping, uniform gadget translation, and parallel-to-combined flattening are exact; no circular premise is used after the KSK messages are zero |
| Opposite TFHE circular-hybrid order and first-hop equivalence | `FormalProof4FHE.TFHE.Circular.continuationCircularAdvantage_le_keySwitchFirst_add_bootstrapAfter`, `Encryption.CutCycleSecurity.keySwitchFirstReplacementAdvantage_le_directBilinear_add_postCutLwe`, `Encryption.Adaptive.CutCycleSecurity.keySwitchReplacementAdvantage_le_two_jointLwe`, `keySwitchFirstReplacementAdvantage_le_directBilinear_add_postCutLwe`, `directBilinearAdvantage_le_keySwitchFirst_add_postCutLwe`, `Asymptotic.CutCycleSecurity.adaptiveFirstHop_secureAgainst_iff` | Implemented for one-time, sequential adaptive, and asymptotic games. BRK-first and KSK-first intact-cycle costs bound one another after adding the two checked post-cut edges: two conventional binary-secret ring batches and two query-counted joint-LWE reductions. Under negligible post-cut advantages, the two assumptions are equivalent for polynomial-query adaptive adversary families |
| Alternative-order native TFHE one-time bound | `FormalProof4FHE.TFHE.Encryption.CutCycleSecurity.abs_signedAdvantage_real_le_keySwitchFirst_add_two_batchModuleLwe_add_jointLwe` | Implemented; the honest advantage is bounded by one explicit KSK-first intact-cycle term, two conventional post-cut binary-secret ring batch-LWE terms, and the zero-cloud joint-LWE term |
| Paper-aligned native intact-cycle KDM interface and adversary-class composition | `FormalProof4FHE.TFHE.Circular.KeySwitchFirstHardAgainst`, `Encryption.CutCycleSecurity.NativeIntactCycleKDMHardAgainst`, `nativeIntactCycleKDMHardAgainst_of_continuation`, `oneTimeHardAgainst_of_nativeIntactCycleKDM_and_batchLwe`, `oneTimeHardAgainst_of_nativeIntactCycleKDM_and_standardBatchLwe_same_noise` | Implemented conditionally. The exact native fixed-hint KDM first hop is named separately from the cited transformed KDM-secure schemes; together with two conventional ring batch-LWE bounds and the zero-cloud joint-LWE bound it implies `Encryption.Security.OneTimeHardAgainst`. With equal scalar noises, the last term is exactly one conventional scalar batch-LWE assumption on all KSK rows plus the challenge row |
| Alternative-order sequential adaptive TFHE bound | `FormalProof4FHE.TFHE.Encryption.Adaptive.CutCycleSecurity.abs_signedAdvantage_real_le_keySwitchFirst_add_two_batchModuleLwe_add_jointLwe`, `hardAgainst_of_nativeIntactCycleKDM_and_batchLwe` | Implemented conditionally. The complete query-bounded oracle continuation is retained through one KSK-first intact-cycle hop; after that cut, two conventional ring batch-LWE reductions and the exact zero-cloud joint-LWE reduction finish the proof. The cloud-key loss is paid once, not per adaptive query. Equal scalar noises flatten the endpoint to one standard scalar batch with `keySwitchSamples + queryCount` rows |
| Native TFHE one-time encryption up to direct bilinear KDM | `FormalProof4FHE.TFHE.Encryption.Security.abs_signedAdvantage_real_le_bootstrap_add_jointLwe`, `bootstrapReplacementAdvantage_eq_directBilinear`, `oneTimeHardAgainst_of_directBilinear_and_jointLwe`, `oneTimeHardAgainst_of_directBilinear_and_batchLwe_same_noise`, `oneTimeHardAgainst_of_directBilinear_and_batchLwe_input_convolution` | Implemented conditionally; explicit direct-bilinear-KDM and joint/batch-LWE bounds compose to the honest one-time bound for reduction-closed adversary classes, including distinct noises related by convolution |
| Fixed-batch query-counted native TFHE encryption | `FormalProof4FHE.TFHE.Encryption.MultiQuery.abs_signedAdvantage_real_le_bootstrap_add_jointLwe`, `abs_signedAdvantage_real_le_bootstrap_add_batchLwe_of_same_noise`, `bootstrapReplacementAdvantage_eq_directBilinear`, `hardAgainst_of_directBilinear_and_jointLwe`, `hardAgainst_of_directBilinear_and_batchLwe_same_noise` | Implemented conditionally for `queryCount` non-adaptive left-or-right challenges under one cloud key and one hidden bit. The circular/direct-bilinear replacement is paid once; the joint-LWE second block contains exactly `queryCount` rows, and equal noises flatten to ordinary batch LWE on `keySwitchSamples + queryCount` rows |
| Query-bounded adaptive native TFHE encryption oracle | `FormalProof4FHE.TFHE.Encryption.Adaptive.sourceReduction_isQueryBoundP`, `uniformAdaptive_probOutput_true`, `abs_signedAdvantage_real_le_bootstrap_add_jointLwe`, `abs_signedAdvantage_real_le_bootstrap_add_batchLwe_of_same_noise`, `hardAgainst_of_directBilinear_and_batchLwe_same_noise` | Implemented conditionally. One shared hidden bit governs a sequential oracle; later message pairs may depend on earlier ciphertexts. A bounded eager tape consumes exactly one LWE row per encryption query, the adaptive uniform branch is exactly fair, the cloud-key/circular replacement is paid once, and equal noises yield conventional batch LWE on `keySwitchSamples + queryCount` rows |
| Finite TFHE error-sampler replacement and paper-model loss accounting | `FormalProof4FHE.TFHE.SamplerReplacement.tvDist_generateCloudKey_le`, `tvDist_adaptiveRealGame_le`, `adaptiveReplacementCost_le`, `abs_signedAdvantage_implementation_le_directBilinear_add_batchLwe_add_replacement`, `SamplerReplacement.CutCycleSecurity.abs_signedAdvantage_implementation_le_keySwitchFirst_add_three_batchLwe_add_replacement`, `adaptiveHardAgainst_implementation_of_reference` | Implemented for any two executable finite sampler triples. The exact loss is `BRKrows·TV_ring + KSKrows·TV_ksk + queryCount·TV_input`, where `BRKrows = lweDimension * TGSW.rowCount` and `KSKrows = (ringRank * degree) * keySwitchLevels`; shared randomness, deterministic assembly, and adversarial postprocessing add no loss. Both BRK-first and KSK-first conditional bounds transfer to implementation samplers. A concrete truncation/discretization must still prove one-draw distances from the original paper's torus-Gaussian model |
| Certified finite modular-discrete-Gaussian sampler bridge | `FormalProof4FHE.FinitePMFCompiler.TicketTable.probOutput_sampler`, `etvDist_outputPMF_eq_certificateError`, `Certificate.ofPointwise`, `tvDist_map_sampler_le_outputPMF`, `tvDist_samplers_le_of_common_target`, `FormalProof4FHE.TFHE.DiscreteGaussianSampler.certificateOfPointwise`, `addShiftDistance_scalarSampler_le`, `addShiftDistance_ringSampler_le_sum_ideal`, `tvDist_ringSampler_le`, `adaptiveReplacementCost_le_certificates` | Implemented as a proof-carrying compiler interface. Repeated entries in a nonempty uniform ticket table encode exact rational weights; a finite per-residue proof certifies TV distance to the exact torus-scaled modular discrete Gaussian. Besides common-target replacement, translating an executable scalar table is bounded by the ideal modular-Gaussian shift cost plus twice its certificate error, and the ring theorem sums this bound coefficientwise. This directly instantiates the conditional smudging costs above. Parameter-specific ticket tables, numerical bounds, and residual-size estimates must still be supplied and checked; the ideal PMF is not asserted executable |
| End-to-end native TFHE security with explicit circular and sampler premises | `FormalProof4FHE.TFHE.DiscreteGaussianSecurity.abs_signedAdvantage_le_monomialKDM_add_batchLWE_add_certificates`, `FormalProof4FHE.TFHE.Encryption.Adaptive.Asymptotic.MonomialSamplerReplacement.implementationSecurityGame_advantage_le_monomialKDM_add_batchLWE_add_replacement`, `implementationSecurityGame_secureAgainst_of_monomialKDM_and_jointLWE`, `implementationSecurityGame_secureAgainst_of_monomialKDM_and_batchLWE` | Implemented conditionally. The finite implementation advantage is bounded by the exact native degree-two monomial-KDM first hop, one ordinary query-counted binary-secret batch-LWE advantage, and the complete certified discrete-Gaussian replacement loss. The asymptotic theorem proves negligible adaptive implementation advantage from negligible monomial-KDM, LWE, and sampler-gap functions plus polynomial evaluation-key growth. The monomial-KDM premise is the native circular-security assumption; no ordinary-LWE reduction for this intact distribution is known or claimed |
| Asymptotic implementation/reference sampler transfer | `FormalProof4FHE.TFHE.Encryption.Adaptive.Asymptotic.bootstrappingErrorCount_le_polynomial`, `keySwitchErrorCount_le_polynomial`, `replacementSecurityGame_advantage_negligible`, `implementationSecurityGame_secureAgainst_of_directBilinear_and_batchLWE`, `CutCycleSamplerReplacement.implementationSecurityGame_secureAgainst_of_keySwitchFirst_and_two_ringBatchLWE_and_jointLWE`, `implementationSecurityGame_secureAgainst_of_keySwitchFirst_and_three_batchLWE` | Implemented. Polynomial witnesses cover every BRK and KSK error draw and the adversary carries its query polynomial; negligible one-draw ring/KSK/input TV gaps therefore give a negligible complete replacement game. Reference circular/KDM plus post-cut LWE security transfers in either hybrid order to the implementation sampler family. Equal scalar noise is required only in the reference batch-LWE games, not between the two implementation samplers |
| Asymptotic query-bounded adaptive TFHE encryption | `FormalProof4FHE.TFHE.Encryption.Adaptive.Asymptotic.securityGame_advantage_le_directBilinear_add_jointLWE`, `secureAgainst_of_directBilinear_and_jointLWE`, `securityGame_advantage_le_directBilinear_add_batchLWE`, `batchSampleCount_le_polynomial`, `secureAgainst_of_directBilinear_and_batchLWE` | Implemented conditionally in VCVio's negligible-function framework. Adversary families carry an explicit polynomial query witness; the exact finite bound lifts pointwise to `ℝ≥0∞`. Distinct scalar errors retain the exact heterogeneous joint-LWE game, while equal errors flatten to ordinary batch LWE. Negligible native direct-bilinear KDM plus negligible LWE advantage imply negligible honest adaptive TFHE advantage, and polynomial KSK-parameter witnesses prove polynomial total sample growth |
| Asymptotic KSK-first cut-cycle TFHE security | `FormalProof4FHE.TFHE.Encryption.Adaptive.Asymptotic.CutCycleSecurity.securityGame_advantage_le_keySwitchFirst_add_two_ringBatchLWE_add_jointLWE`, `secureAgainst_of_keySwitchFirst_and_two_ringBatchLWE_and_jointLWE`, `secureAgainst_of_keySwitchFirst_and_three_batchLWE` | Implemented conditionally. The alternative-order finite theorem lifts pointwise to `ℝ≥0∞`; negligible native intact-cycle KDM, two post-cut binary-secret ring batch-LWE games, and the zero-cloud joint-LWE game imply negligible adaptive TFHE advantage. Under equal scalar noise, all three non-circular games are ordinary batch LWE |
| Finite centered-binomial TFHE family instantiation | `FormalProof4FHE.TFHE.CenteredBinomial.scalarBounded_of_mem_support`, `scalar_probOutput_neg`, `Family.parameters`, `Family.tgswGadget_recompose`, `Family.keySwitchGadget_recompose`, `Family.batchSampleCount_le_polynomial`, `Family.securityGame_advantage_le_monomialKDM_add_batchLWE`, `Family.securityGame_advantage_le_circularLWE_add_three_batchLWE`, `Family.secureAgainst_of_monomialKDM_and_batchLWE`, `Family.secureAgainst_of_circularLWE_and_batchLWE`, `Family.secureAgainst_of_keySwitchFirst_and_three_batchLWE`, `linearModulusFamily_polynomialEvaluationKeyGrowth` | Implemented conditionally. Both scalar and ring samplers are executable finite distributions with deterministic support bounds and negation symmetry; exact gadgets reconstruct. The strongest named-CircLWE pointwise bound adds three ordinary scalar batch-LWE terms: the actual-context reduction twice and the uniform-BRK-context reduction once. Its asymptotic theorem requires auxiliary-input CircLWE and ordinary batch LWE, but no independent zero-side or sampler-replacement premise. A scalable linear-modulus witness has explicit polynomial BRK and KSK dimensions. This is a centered-binomial finite variant, not the torus-Gaussian/approximate-gadget parameter set from the original TFHE paper |
| Diagnostic `q = 2N` Boolean security-and-refresh family | `FormalProof4FHE.TFHE.CenteredBinomial.EndToEnd.exactRotationFamily_q_eq_two_mul_degree`, `exactRotationFamily_polynomialEvaluationKeyGrowth`, `exactRotation_nativeLinearNoiseBudget_eq`, `not_exactRotation_linearOutputMargin_of_pos`, `secureAgainst_and_refreshCorrectLinear_of_nativeCircular_ordinarySearchLwe` | Implemented. The family remains a shared exact interface for conditional adaptive confidentiality and margin-parameterized refresh. The fully sharpened budget theorem proves a stronger negative fact: at `q = 2N`, no positive deterministic BRK row-error bound can satisfy the output margin, regardless of output-code choice. This formally diagnoses why a nonzero-noise construction must decouple the coefficient modulus from the `2N` rotation group; further trace-bound sharpening cannot repair this family |
| Feasible divisible-modulus centered-binomial TFHE family | `FormalProof4FHE.TFHE.CenteredBinomial.LargeModulusEndToEnd.rotationOrder_dvd_coefficientModulus`, `polynomialEvaluationKeyGrowth`, `outputMargin`, `refreshCorrect`, `secureAgainst_and_refreshCorrect_of_nativeCircular_ordinarySearchLwe` | Implemented conditionally for security and unconditionally for correctness. At `N = λ + 1`, the construction uses `q = 16N^4 = (2N)^4`, exact base-`2N` decomposition with four levels, and centered-binomial width one for BRK, KSK, and fresh-input errors. For every `λ ≥ 7`, the checked sharp budget fits the quarter-modulus code distance and fresh Boolean refresh succeeds with probability one, with no residual arithmetic hypotheses. The combined theorem pairs this with negligible adaptive confidentiality from native auxiliary-input CircLWE, one ordinary combined scalar search-LWE batch, and three post-cut LWE games. Native CircLWE is not reduced to ordinary LWE or RLWE, and this exact divisible-modulus variant is not the original torus-Gaussian TFHE parameter set |
| Direct security-only endpoint for the growing centered-binomial TFHE family | `FormalProof4FHE.TFHE.CenteredBinomial.GrowingNoiseEndToEnd.concreteBatchSampleCount_eq`, `concreteBatchSampleCount_le_polynomial`, `concreteBatchLWESecurityGame_eq_batchLWE`, `securityGame_advantage_le_nativeMonomialKDM_add_concreteBatchLWE`, `secureAgainst_of_nativeMonomialKDM_and_concreteBatchLWE`, `evaluationSecureAgainst_of_nativeMonomialKDM_and_concreteBatchLWE`, `securityGame_advantage_le_nativeCircularLWE_add_three_concreteBatchLWE`, `CircularConfidentialityFoundation`, `secureAgainst_of_circularConfidentialityFoundation`, `evaluationSecureAgainst_of_circularConfidentialityFoundation` | Implemented conditionally. The shortest pointwise bound is exact native degree-two monomial-KDM advantage plus one explicit binary-secret LWE advantage; this is the normalized intact TFHE key cycle and contains no statistical off-diagonal replacement. The literature-aligned auxiliary-input CircLWE form replaces that monomial term by one real-versus-uniform native circular term plus the two ordinary LWE games that discharge its zero-message side, yielding three calls total to the explicit LWE problem with modulus `64N^6`, dimension `N`, `6N+Q` rows, and centered-binomial width `λ+1`. This game is exactly the generic batch-LWE reduction target, and its row count is bounded by `96(λ+1)+Q(λ)`. `CircularConfidentialityFoundation` packages exactly native CircLWE, concrete LWE, and the two efficiency-closure facts; its type has no decoding, refresh, noise-margin, or correctness field. It implies both adaptive confidentiality and arbitrary public-evaluation confidentiality. The native monomial/CircLWE game remains an explicit scheme-specific circular assumption; binary-secret LWE is not silently replaced by uniform-secret LWE. |
| Growing-noise power-of-two-cyclotomic TFHE family and coefficient-explicit post-cut structured LWE | `FormalProof4FHE.RLWE.PowerOfTwoCyclotomic.cyclotomic_two_pow_succ_eq`, `executableToCyclotomic_bijective`, `executableToCyclotomic_mul`, `FormalProof4FHE.TFHE.CenteredBinomial.GrowingNoiseEndToEnd.ringDegree_isPowerOfTwo`, `cyclotomic_two_mul_ringDegree_eq`, `coefficientCyclotomicQuotientOf_bijective`, `coefficientCyclotomicQuotientOf_mul`, `coefficientModulus_le_polynomial_eval`, `polynomialEvaluationKeyGrowth`, `inputMargin`, `nativeLinearNoiseBudget_eq`, `outputMargin`, `refreshCorrect`, `Native.CoefficientStructuredLWE.card_ringBinarySecret`, `probOutput_sampleRingSecret`, `problem_noiseless_eq_negacyclicVecMul`, `coefficientErrorSampler_centeredBinomial`, `advantage_eq_binarySecretRLWE`, `postCutRingSecret_pointProbability`, `postCutCoefficientErrorSampler_eq_centeredBinomial`, `ringBatchLWESecurityGame_secureAgainst_of_coefficientStructuredLWE`, `secureAgainst_and_refreshCorrect_of_nativeCircular_ordinarySearchLwe_coefficientStructuredLWE` | Implemented conditionally for security and unconditionally for correctness. With `w = λ + 1`, the scalar dimension and ring degree `N` are the least power of two at least `8w`, hence `8w ≤ N < 16w`; the defining polynomial is proved literally equal to `Φ_(2N)`, the negacyclic and cyclotomic quotient ideals coincide, and the executable carrier maps bijectively and multiplicatively to that quotient. All three centered-binomial widths are `w`, and `q = 64N^6 = (2N)^6` has six exact base-`2N` levels and an explicit polynomial upper bound. The input-region and complete worst-case BRK output margins hold for every `λ`, so fresh Boolean refresh succeeds with probability one without residual hypotheses. The post-cut game is normalized all the way to coefficient matrices over `ZMod q`: the binary secret coefficients are independent, the rank-`r` secret space has exact size `2^(rN)` with point probability `2^(-rN)`, multiplication is explicit negacyclic convolution, errors are independent signed sums of `2w` bits, and real/uniform games and advantages are transported exactly. One coefficient-game hardness class discharges both post-cut reductions. This is an exact problem statement and a loss-zero representation bridge, not a proof from uniform-secret RLWE or a coefficient-to-canonical-embedding error theorem. Existing entropic RLWE results still require Gaussian target error and DSPR/noise-lossiness hypotheses and do not derive the binary-coefficient rank-one case from entropy alone; the cited binary-secret Module-LWE theorem requires growing module rank and explicitly leaves this rank-one distribution open. Its fixed six-level decomposition also makes the paired residue-rank tail a non-negligible constant, so that certificate cannot discharge the intact-cycle loss. Native auxiliary-input CircLWE remains open. |
| Game-level power-of-two cyclotomic RLWE bridge and growing-family specialization | `FormalProof4FHE.RLWE.PowerOfTwoCyclotomic.real_evalDist`, `uniform_evalDist`, `reduction_advantage_eq`, `ofExecutableAdversary_advantage_eq`, `hardAgainst_of_executable`, `executableHardAgainst_of_cyclotomic`, `FormalProof4FHE.TFHE.CenteredBinomial.GrowingNoiseEndToEnd.postCutBinarySecretRLWE_advantage_eq_cyclotomic`, `postCutBinarySecretRLWESecurityGame_secureAgainst_of_cyclotomic`, `securityGame_advantage_le_nativeCircular_add_ordinarySearchLwe_add_finiteLoss_add_two_cyclotomicRLWE_add_inputLWE`, `secureAgainst_of_nativeCircular_ordinarySearchLwe_cyclotomicRLWE`, `secureAgainst_and_refreshCorrect_of_nativeCircular_ordinarySearchLwe_cyclotomicRLWE` | Implemented with zero representation loss. Arbitrary executable secret and error laws are pushed through the exact equivalence between degree-`2^k` coefficient vectors and `(Z/qZ)[X]/(Φ_(2^(k+1)))`; the complete real and uniform transcript distributions agree, inverse adversary maps preserve every advantage, and finite hardness transfers in both directions. The growing TFHE family specializes this to its rank-one binary secret, width-`λ+1` centered-binomial error, and native post-cut sample count. Its pointwise theorem exposes the full finite reduction: scheduled-view count times one native CircLWE advantage, ordinary scalar search LWE, explicit amplification loss, two exact cyclotomic-RLWE advantages, and adaptive input LWE. The security-only theorem applies negligibility to conclude adaptive confidentiality; the combined theorem independently adds refresh correctness. Native auxiliary-input CircLWE remains the explicit intact-cycle premise. This does not prove binary-secret centered-binomial RLWE hardness, canonical-embedding Gaussian correspondence, or native auxiliary-input CircLWE. |
| Hardness of TFHE's direct bilinear gadget-phase KDM distribution from ordinary LWE/RLWE | `FormalProof4FHE.TFHE.Native.BootstrapSecurity.DirectBilinearHardAgainst` | Explicit assumption interface; no generic reduction is claimed, consistently with the circular-security boundary in `docs/TFHECircular.md` |
| Exact and residual-aware TFHE external-product and key-switch phase identities | `FormalProof4FHE.TFHE.TGSW.phase_externalProduct_eq_mul_add_error`, `phase_externalProduct_eq_mul_add_computedDecompositionError_add_rowError`, `TGSW.KeySwitch.phase_apply_eq_phase_sub_error` | Implemented over arbitrary commutative rings; TGSW row errors and the decomposition residual contribution are explicit |
| Executable finite-modulus TFHE gadget decomposition | `FormalProof4FHE.TFHE.Gadget.Base.recompose`, `ring_recompose`, `extendedDigits_decomposes`, `ringExtendedDigits_decomposes` | Implemented; fixed-length unsigned base digits are bounded by `B`, reconstruct `ZMod q` exactly when `q ≤ B^ℓ`, and lift coefficientwise to the executable negacyclic `Rq` carrier |
| Native TFHE blind-rotation recurrence | `FormalProof4FHE.TFHE.BlindRotation.phase_step`, `phase_runBits`, `phase_nativeBlindRotate` | Implemented; the public evaluator uses rounded `X^{-a_i}` controls only, while a ghost binary trace proves the exact selected-factor product plus the suffix-weighted sum of all transformed TGSW row errors |
| Native TLWE sample extraction | `FormalProof4FHE.TFHE.SampleExtraction.constantCoefficient_mul`, `phase_apply`, `phase_apply_embedRingSecret` | Implemented for positive ring degree; the checked executable negacyclic-convolution formula proves that the scalar phase is exactly the constant coefficient of the ring phase under native coefficient `keyExtract` |
| Quantitative native TFHE noise propagation | `FormalProof4FHE.TFHE.SharpRotationNoise.cInfNorm_mul_le_linear`, `cInfNorm_externalProductError_ringDigits_le_linear`, `cInfNorm_rotationMonomial_mul_le`, `cInfNorm_rotationMonomial_sub_one_mul_le_two`, `BootstrappingCorrectness.cInfNorm_nativeStepError_le_linear`, `cInfNorm_nativeAccumulatedError_le_linear` | Implemented deterministically. The executable negacyclic coefficient formula gives an `N`-term product bound; native signed monomials are signed coefficient permutations; and `(X^a - 1)` costs at most twice the input norm. The resulting native one-step estimate uses the linear digit-row convolution bound, while historical errors are charged once and total trace propagation is linear. It retains only the deterministic worst-case sum over gadget rows and digits |
| Native blind rotation, sample extraction, and decryption margin | `FormalProof4FHE.TFHE.BootstrappingCorrectness.centeredDistance_phase_apply_nativeBlindRotate_le_linearBudget`, `decode_nativeBlindRotate_apply_linear` | Implemented conditionally on bounded BRK row errors and an explicit ideal lookup equation; a strict two-codeword margin then proves nearest-codeword decryption under the sharp linear budget. The older geometric theorems remain as compatibility interfaces |
| Concrete signed rotations and Boolean test-vector lookup | `FormalProof4FHE.TFHE.RotationLookup.rotationMonomial_mul`, `idealExtractedPhase_exactRoundExponent`, `coefficientLookup_bitTableTestVector`, `decode_nativeBlindRotate_apply_bitTable_linear`, `FormalProof4FHE.TFHE.RotationLookup.nativePhaseExponent_divisibleRoundExponent`, `decode_nativeBlindRotate_apply_bitTable_divisible_linear` | Implemented. Signed monomials add exponents modulo `2N`, and arbitrary first-half tables materialize as executable anti-periodic test vectors. The lookup theorem is closed both at `q = 2N` and at every larger `q` divisible by `2N`: the latter uses an exact additive quotient `ZMod q → ZMod (2N)`, so body and mask coordinates reduce independently with no rounding accumulation. Approximate modulus switching is still required only to align with non-divisible production-style coefficient moduli |
| Centered-binomial BRK correctness probability | `FormalProof4FHE.TFHE.CenteredBinomialCorrectness.rowError_mem_support_of_mem_support_encrypt`, `cInfNorm_bootstrappingKey_rowError_le_eta`, `bitTableBootstrappingResult_eq_of_mem_support_linear`, `probEvent_bitTableBootstrappingResult_eq_one_linear` | Implemented. A structured TGSW row error is exactly its sampled homogeneous error; support membership projects through TGSW and BRK product sampling; centered-binomial support gives every row `cInfNorm ≤ eta`. Thus the exact-`q = 2N` Boolean-table correctness event has probability one under the public linear code-distance margin, with no sampler-tail loss |
| Fresh centered-binomial Boolean refresh correctness | `FormalProof4FHE.TFHE.CenteredBinomialRefresh.probEvent_fresh_bitTableBootstrappingResult_eq_one_linear`, `FormalProof4FHE.TFHE.CenteredBinomialDivisibleRefresh.antiPeriodicThreshold_inputCode_add_of_scalarBounded`, `probEvent_fresh_bitTableBootstrappingResult_eq_one`, `FormalProof4FHE.TFHE.CenteredBinomial.LargeModulusEndToEnd.refreshCorrect`, `FormalProof4FHE.TFHE.CenteredBinomial.GrowingNoiseEndToEnd.refreshCorrect` | Implemented. The exact-`q = 2N` support proof is lifted to every coefficient modulus divisible by `2N`: casting to the rotation modulus preserves antipodal input codes and every bounded scalar error, then the sharp BRK theorem proves complete fresh Boolean refresh with probability one. Concrete families discharge both margins first for unit width at `λ ≥ 7` and then for the growing width `λ + 1` at every `λ` |
| Shared-randomness LWE is a nested generalized-SLWE instance | `FormalProof4FHE.GeneralizedSubspaceLWE.shared_problem_eq_generalized`, `sharedSpec_isNested` | Implemented |
| Generalized presentation reduces to ordinary LWE | `FormalProof4FHE.GeneralizedSubspaceLWE.shared_zmod_advantage_eq_batch` | Implemented |
| Adaptive affine-projection SLWE oracle and uniform-response independence | `FormalProof4FHE.GeneralizedSubspaceLWE.Adaptive.queryImpl`, `noisyInnerProduct_eq_secretAffine`, `evalDist_queryImpl_uniform_of_admissible` | Implemented. Every fixed-randomness response is explicitly a public affine function of the one hidden secret; combined with the native full-binary-support non-affinity theorem, this excludes treating the TFHE secret-secret product as a direct SLWE query |
| Per-row subset-KSK overlap boundary | `FormalProof4FHE.TFHE.JointSubsetKeyBRK.prefixRandomPart_comp_suffixEmbedding`, `prefixRandomPart_comp_prefixEmbedding` | Implemented exactly. In the orientation that samples the BRK prefix and hides the suffix, the KSK random-mask projection composed with the suffix embedding is the zero linear map. In the opposite orientation it equals the complete prefix embedding. This rules out only the direct per-row full-overlap simulator, not a whole-batch factorization |
| Constrained batch KSK algebra and full-joint failure/noise replacement | `FormalProof4FHE.TFHE.JointSubsetKeyBRK.Factorization.apply_real`, `simulatedKSKValue_real`, `tvDist_simulated_target_le_noise_add_failure`, `DefectCertificate.targetAdvantage_le_two_source_add_joint_errors` | Implemented conditionally. A certificate `L.comp A = G` proves `L(AZ + E) = GZ + LE`. The statistical premise compares the complete retained joint derived-error law with the prescribed KSK error law; a branch-independent fallback charges factorization failure once per real branch. Combined with the direct subset-key constructor, the joint BRK/KSK advantage is bounded by twice the source advantage, twice each factorization/noise defect, and the single uniform plus auxiliary defects. Constructing a noise-compatible factorization remains explicit |
| Finite-field existence of the constrained KSK factorization | `FormalProof4FHE.TFHE.JointSubsetKeyBRK.factorizationOfInjective`, `exists_factorization_of_rank_eq_width`, `factorizationFailure_le_rankFailure`, `factorizationFailure_le` | Implemented. Full column rank gives a linear left inverse and hence a solution for every public gadget map; factorization failure is contained in the exact rectangular rank-failure experiment and inherits its standard bound. No coefficient-norm or derived-error claim follows from this algebraic existence theorem |
| Corrected approximate KSK factorization and ternary Mahalanobis accounting | `FormalProof4FHE.TFHE.JointSubsetKeyBRKRefined.ApproximateFactorization.apply_real`, `correctedKSKValue_real`, `ExactCorrectionNoiseCertificate.tvDist_assembled_eq_zero`, `tvDist_mixture_le_half_sqrt_expectedEnergy`, `expectation_iidTernaryResidualEnergy_eq`, `targetAdvantage_le_mahalanobis` | Implemented through an explicit analytic boundary. `L A = G + R` gives the exact total error `RZ + LE + F`; correction is compared on the complete retained solver state and is stable under every public assembly map. Pointwise equal-covariance shift bounds average to `sqrt(E energy)/2`, and IID uniform centered ternary coordinates have the exact residual energy `(2/3) * sum R_ij^2`. Thus the two-branch noise charge becomes one square-root trace-energy term. Producing the continuous, wrapped, rounded, or discrete Gaussian correction sampler from PSD covariance domination remains an explicit certificate field |
| Centered-mixture cancellation and covariance-matched ternary residual | `FormalProof4FHE.TFHE.JointSubsetKeyBRKCenteredMixture.CenteredMixtureChiSquareCertificate.tvDist_le_pairSecondMoment`, `pairExpectation_sq_iidTernaryBilinearInteraction_eq`, `secondMoment_fixedWeightTernaryWeightedSum_eq`, `pairExpectation_sq_fixedWeightTernaryBilinearInteraction_eq`, `transformed_add_matchedCorrection_add_residualCovariance`, `CovarianceMatchedCenteredMixtureCertificate.tvDist_le` | Implemented through the exact Gaussian pair-density boundary. Centering cancels the linear exponential term, and interactions of absolute value at most one give `TV <= sqrt(E interaction^2)/2`. The independent-pair moments are exactly `(2/3)^2 * sum B_ij^2` for IID uniform ternary and `(weight/dimension)^2 * sum B_ij^2` for the canonical uniform exact-weight support-plus-sign sampler. The latter sampler is also proved to have exact Hamming weight and isotropic weighted second moments. Correction covariance subtracts both `L Sigma_E L^T` and `R Sigma_Z R^T`, and the three covariance contributions sum exactly to the target. Instantiating the continuous, wrapped, rounded, or discrete Gaussian pair-kernel/convolution identities remains explicit |
| TFHEpp subset-key covariance/factorization screen | `FormalProof4FHE.TFHE.TFHEppSubsetJointScreen.covarianceCompatibility_forces_signedSelectors`, `covarianceCompatibility_forces_zeroResidual`, `Parameters.topRow_zeroPostprocess_rejects_covariance`, `iidTernaryInteraction_small_of_zero_residual`, `signedSelectorFactorizationSuccess_le` | Implemented as a necessary-condition rejection of the current equal-covariance centered-mixture instantiation, not as an insecurity claim. Equal positive source/target noise and PSD correction force each nonzero integral postprocessing row to be one signed selector and force its residual to zero. A zero top-gadget row instead contributes more IID-ternary residual variance than the nominal target budget. With suffix dimension 394 over `ZMod (2^16)` and at most `2^127` source rows, even one fixed gadget row has signed-selector factorization probability at most `2^-6176`; complete factorization succeeds no more often. The interaction is exactly zero on the only covariance-compatible nonzero branch. The rounded C++ normal error law still requires a finite pair-kernel model or explicit approximation charge |
| Delayed large-modulus subset-KSK projection | `FormalProof4FHE.TFHE.JointSubsetKeyBRKDelayedProjection.ScaledApproximateFactorization.project_real`, `TFHEpp.roundedHighWord32To16_scale_add`, `FiniteError.probOutput_roundedJointErrorSampler_eq_mass`, `FiniteError.roundedJointError_evalDist_eq_independent_iff_mass`, `FiniteError.projectedCorrectedReal_tvDist_prescribed_le_jointError`, `Counting.imageAwareTwoBudgetFactorizationSuccess_le`, `Counting.exists_powerOfTwoStratum`, `Counting.powerOfTwoRowValuation_stratum`, `Counting.automaticPowerOfTwoStrataFactorizationSuccess_le` | Implemented through explicit remaining analytic obligations. A scaled approximate factorization gives `project(L(AZ+E)) = GZ + project(RZ+LE)` after combining at the large modulus, and the concrete `ZMod (2^32) -> ZMod (2^16)` rounded high-word operation is proved exactly translation-equivariant. The continuous covariance proxy scales both `L` and `R` by the inverse modulus ratio. The count is exact for arbitrary postprocessing rows: only residuals compatible with a row's additive image contribute, each with probability equal to the inverse image cardinality. Every row over `ZMod (2^k)` on a nonempty finite index type is automatically assigned its least bounded stratum `2^v u`; its image has cardinality `2^((k-v)n)`, yielding a witness-free mixed-stratum union bound. The complete finite secret/projected-error/correction law has an exact triple-convolution mass formula; pointwise equality with the independent target-error table is equivalent to exact distributional equality, while data processing carries any explicit TV approximation charge through gadget assembly. The companion solver module closes the finite box-count and exact-factorization obligations |
| Exact disjoint-block solver for delayed projection | `FormalProof4FHE.TFHE.JointSubsetKeyBRKDelayedProjection.CenteredIntervalCount.card_centeredInterval_filter_modEq`, `card_centeredInterval_filter_modEq_le`, `CompatibleBox.card_compatibleResidualBox_eq_prod`, `card_compatibleResidualBox_le_pow`, `ExactCompatibleProbability.probEvent_powerOfTwoStratum_residualBox_eq`, `PowerOfTwoMinor.exists_exact_publicBlockPostprocess_of_binary_rank`, `BlockRankProbability.powerOfTwoBlockSolverFailure_le`, `CenteredBlockNoise.abs_centeredLift_apply_le_half`, `abs_centeredBlockPostprocess_mulVec_le`, `iidDerivedCovariance_centeredBlockPostprocess_psd_le`, `ScaledRingSolver.scaledPublicBlockFactorization_project_real`, `FiniteError.projectedCorrectedReal_evalDist_eq_prescribed_derivedTargetError` | Implemented. Compatible centered-box counts have the exact floor/ceiling formula, the target-independent `1 + floor(2B/q)` bound, and coordinatewise exact-product and power upper bounds. Full binary rank in every disjoint block selects a square minor that is a unit over the power-of-two target ring and gives an exact gadget product with zero residual-secret map. Solver failure is at most `outputCount * 2 / 2^(slack+1)`. Rows have support size at most the suffix dimension, distinct row supports are disjoint, and centered modular coefficients have the automatic magnitude bound `targetModulus/2`. Thus bounded source errors give `|derivedError| <= dimension * (targetModulus/2) * sourceErrorBound`, while IID transformed covariance is exactly diagonal with simultaneous PSD bound `sourceVariance * dimension * (targetModulus/2)^2 * I`. Any larger isotropic target variance has a PSD correction covariance. A ring-compatible target solution lifts through delayed projection, leaving only transformed source error. Prescribing that exact derived finite error law gives distributional equality and zero noise defect. The ellipsoid-volume estimate, Gaussian covariance realization, efficient executable pivot extraction, and comparison with the implementation sampler are not asserted by these finite algebraic theorems |
| Current TFHEpp delayed-projection technical boundary | `FormalProof4FHE.TFHE.TFHEppSubsetTechnical.Parameters.exactTargetRingFactorization_rejects_currentCovariance`, `highModulusRadius_3104_fits`, `highModulusRadius_3105_fails`, `FullSecretKSK.fullSecretKSKBody_eq`, `ShortPreimageCapacity.suffixTernaryCandidates_capacity`, `fullSecretTernaryCandidates_capacity` | Implemented. The lifted target-ring/invertible-minor solver is incompatible with the current covariance budget because every nonzero integral derived-error row retains at least the source variance, which is already larger than the target variance. This does not reject genuinely short 32-bit preimages: exact arithmetic accepts row norm at most `3104` and rejects `3105`. A native subset-KSK row is exactly a public linear row under the complete prefix-plus-suffix secret, whose production dimension is `1024`. The older raw ternary-capacity inequalities remain true, but they count both signs and do not include the complete target-family failure charge; the cluster-aware row below is the operative information-theoretic result. |
| Canonical-ternary short-preimage second moment, disjoint Gram, and SIS boundary | `FormalProof4FHE.TFHE.TFHEShortPreimageSecondMoment.ClusteredMoment.zeroHitSeedRatio_le`, `someTargetZeroSeedRatio_le`, `PairClassification.pairCombination_surjective_of_different_ternary_support`, `exists_unit_two_minor_of_same_support`, `scalarParity_reduceCoefficient_eq_of_same_support`, `DisjointGram.mul_transpose_eq_diagonal`, `gram_psd_le`, `SISBoundary.geometricPreimages_give_sis` | Implemented through the exact finite-moment and algebraic boundaries. Singleton mass `1/M`, ordinary distinct-pair mass `1/M^2`, and clustered distinct-pair mass `C/M^2` imply zero-hit fraction at most `(M-1)/N + (C-1)H/N^2`; the finite target-family theorem then charges the target multiplicity exactly once. For canonical ternary rows over a power-of-two ring, different supports expose an odd unit minor; equal supports have identical coefficient parity and a common-positive/sign-flip pair exposes a `±2` minor. Disjoint blocks make `L Lᵀ` exactly diagonal and prove the simultaneous PSD energy bound. The source-bound exact script instantiates the closed forms and finds least 128-bit all-target block sizes `8044` (suffix) and `20764` (full secret), both inside the noise radius. This proves information-theoretic existence and Gram compatibility, not an efficient simulator. Two adjacent geometric-target preimages yield a nonzero bounded homogeneous SIS vector under the same public matrix, isolating efficient public search as the main research problem. The remaining exact C++ sampler comparison is separate. |
| Conditional NTRU lossy dual-mode bridge for subset-key views | `FormalProof4FHE.LWE.AuxiliaryInput.SearchToDecision.HeterogeneousCrossReduction`, `publicHardAgainst_of_heterogeneousCrossReduction`, `FormalProof4FHE.RLWE.RankOneHNFLossinessRLWENTRU.SometimesLossyCertificate.bound_ne_top`, `FormalProof4FHE.TFHE.SubsetKeyNTRUDualMode.hnfRecovery_successProbability_eq`, `publicAdvantage_le_hnf_add_reductionLoss`, `kdmAdvantage_le_hnf_add_reductionLoss_add_zero`, `kdmAdvantage_le_jointNTRU_add_reductionLoss_add_zero`, `kdmAdvantage_le_maskedNTRU_add_reductionLoss_add_zero` | Implemented conditionally. The exact HNF auxiliary-secret recovery experiment is packaged as a search problem and proved equal in law to the existing rank-one HNF game. A checked heterogeneous reduction may compile a complete TFHE public view into the differently typed HNF search view; its loss is added once. Real-versus-zero security composes through the common uniform endpoint, retaining the genuine zero-message term. The joint-ratio and masked DSPR/NTRU corollaries invoke the existing HNF lossiness theorems and convert their finite `ENNReal` bounds to real advantages. The hidden NTRU descriptor is not public auxiliary input. A concrete full-view TFHE-to-HNF compiler, its reduction-loss analysis, the Gaussian lossiness certificate, the NTRU/DSPR assumption, and the zero-message endpoint remain explicit premises; therefore this bridge alone does not certify current TFHEpp parameters or alter the implementation. |
| Hidden-NTRU posterior identity and affine compiler barrier | `FormalProof4FHE.TFHE.SubsetKeyNTRUTrapdoor.conditionalGuessingProbability_revealedHNF_eq_averageLossiness`, `guessingSuccess_revealedHNF_le_sometimesLossyBound`, `coefficientRecoveryAdvantage_eq_abs_success_sub`, `publicCoefficient_bind_evalDist_eq_of_projection_eq`, `CoordinateRatioWitness.scale_bijective`, `scale_coefficientChannel`, `denominator_mul_maskedRatioChannel`, `kdmAdvantage_le_hiddenNTRU_four_losses`, `affineNoiselessCorrect_iff_offsets_eq_and_factorization`, `factorizationOfAffineNoiselessCorrect` | Implemented exactly. Explicit translations between arbitrary randomized estimators prove equality, not merely an inequality, between posterior recovery of the HNF auxiliary secret with the descriptor revealed and posterior recovery of the entropic secret from the complete lossy observation. The smoothing/good-event certificate therefore bounds even descriptor-aware estimators. The induced public coefficient advantage is exactly the absolute uniform/structured recovery gap, while an erasure theorem proves that public computations depend only on the public coefficient marginal. Hidden denominator scaling is a bijective channel transformation and yields the exact DSPR and masked-ratio equations. The primitive composition theorem charges coefficient pseudorandomness, conditional lossiness, compiler loss, and the zero-message endpoint once each. Conversely, exact correctness of every affine noiseless KSK compiler is equivalent to offset equality plus `L ∘ A = G`, and constructs the existing factorization certificate. Thus a hidden descriptor can justify the lossy branch but cannot supply the still-missing public full-view compiler. |
| Consolidated trapdoor and source-aligned subset-key theorem chain | `FormalProof4FHE.TFHE.SubsetKeyTrapdoorTheorems.reconstructionSuccess_ge_one_sub`, `affineFactorizationNecessity`, `taggedPhase`, `nativeSuffixMaskErasureNecessity`, `taggedJointSecurity`, `primitiveDerivedError_close_to_idealUniform`, `projectedSolverCorrectness_le`, `BuiltInPreimage.sampler_tvDist_ideal_le`, `samplerBlocks_tvDist_ideal_le`, `realPreimage_weightedEnergy`, `blockPreimage_mul_transpose_eq`, `SourceAligned.FactorCiphertext.keySwitch_phase`, `randomGadgetJointSecurity` | Implemented for the reusable finite probabilistic and algebraic claims. A joint simulator for a hidden witness yields a consistency-test inverter with success at least one minus TV distance. Exact affine compilation forces `L ∘ A = G`; tagged compilation has the stated exact phase, and native suffix-mask erasure forces a fresh gadget preimage. Complete-view regularity and noise defects are each charged in both real branches, while the auxiliary uniform defect is charged once. Fixed-weight built-in preimages form a two-universal hash family, giving the tight `sqrt((|G|-1)/choose)/2` one-block defect and its linear independent-block hybrid for possibly distinct targets; their Gram matrix is exactly `(weight+1) I`, with the stated heterogeneous variance energy. Factor-carrying ciphertexts key-switch exactly and remain closed under public linear operations. The projected-error implication takes the primitive-vector TV defect and uniform-image law explicitly; its concrete power-of-two inverse-minor orbit/counting specialization is not asserted here. Likewise, continuous Gaussian existence uses the existing exact-correction certificate, source-aligned security takes an installed exact public constructor, and the final short factor-preserving bootstrap remains an explicit property rather than an implementation theorem. |
| Source-aligned TFHE factor propagation | `FormalProof4FHE.TFHE.SourceAlignedFactorPropagation.FactorCiphertext.phase_linearCombination`, `externalProduct_factor`, `cmux_factor`, `run_factor`, `Native.blindRotationStep_eq_add_externalProduct`, `blindRotationRun_eq_runCMUX`, `nativeBlindRotate_eq_runCMUX`, `Extraction.phase_apply`, `Energy.factorEnergy_cmux_eq`, `factorEnergy_linearCombination_le`, `factorEnergy_cmux_le`, `factorEnergy_run_le_traceBound` | Implemented for the operation-level technical layer. Public external products carry the exact digit-weighted factor and phase, CMUX adds that factor to the accumulator, and a data-dependent control fold recomputes digits from every intermediate public ciphertext. The executable native blind-rotation step and complete native trace are equal at complete-ciphertext level to this identity-plus-external-product normal form. Signed-monomial rotation propagates by public scaling. Sample extraction has an exact complete-phase theorem conditional only on the stated equality between the extracted ring gadget and scalar gadget. The exact CMUX energy identity retains the factor cross-correlation term; Cauchy--Schwarz separately supplies one-step and uniform deterministic squared-energy bounds. The following row discharges the finite gadget compatibility and native column-alignment premises. |
| Concrete source-aligned gadget, extraction, native-row alignment, and uniform marginal | `FormalProof4FHE.TFHE.SourceAlignedFactorPropagation.Extraction.inducedScalarGadget_compatible`, `keySwitch_after_apply_phase`, `ColumnAlignment.columnGadget_mulVec_unitFactor`, `linearCombination_alignedRow_factor`, `factorEnergy_linearCombination_alignedRow`, `NativeAlignment.commonScalarGadget_compatible`, `alignedControlRow_materialize`, `linearCombination_alignedControlRow_factor`, `factorEnergy_controlFactor`, `sum_controlFactor_eq_traceFactor`, `factorEnergy_sum_controlFactor`, `directEncrypt_mask_evalDist_eq_uniform`, `generateBootstrappingKey_mask_evalDist_eq_uniform`, `flattenMask_uniform_evalDist`, `generateBootstrappingKey_commonRingGadget_evalDist_eq_uniform` | Implemented for the complete finite algebra and native mask marginal. Reciprocal coefficient extraction is an additive equivalence, so conjugating a ring gadget gives a concrete scalar matrix and proves compatibility automatically. The source-aligned KSK body eliminates the extracted suffix with the exact constant-coefficient ring phase and explicit KSK error. Taking all native BRK/TGSW row masks as gadget columns recovers every complete native row exactly. Unit columns make a control's external-product factor its digit block; distinct controls are disjoint, and accumulated real energy is exactly the sum of digit energies. Direct TGSW generation, finite-product BRK assembly, the exact native/direct reparameterization, and a flattening equivalence prove that the resulting common ring gadget is jointly uniform for every fixed secret/message. This construction still widens and correlates the KSK with the BRK. This module alone does not identify that view with the independently sampled native KSK; the next row proves the conditional modified-format theorem and the exact obstruction to a deterministic fresh-law native bridge. |
| Source-aligned complete BRK/KSK joint law and native-compiler barrier | `FormalProof4FHE.TFHE.SourceAlignedBRKKSKJointLaw.Algebra.inducedScalarGadget_transpose_mulVec`, `CompleteView.alignedJointSecurity_le_hardness`, `alignedJointSecurity_correlated`, `NativeCompiler.tvDist_compiledMask_uniform_eq_image_ratio`, `tvDist_compiledMask_zmod_uniform_ge_inv_width_gap`, `nativeGadget_mulVec_evaluatorResidual_eq_zero`, `EvaluatorTail.Certificate.absTail`, `reachableUnionTail` | Implemented for the finite reduction, algebra, exact support count, and MGF-to-tail argument. The corrected adjoint uses reciprocal coefficients on masks/factors and ordinary coefficients on secrets/bodies. Explicit complete-view constructors give the conditional modified-format bound `2 ε_Z + 4 ε_P + 2 ε_sm + ε_aux`, or no smudging term for the exact correlated-error law. A deterministic native compiler has the exact phase under `HD = G`, but its mask is uniform only on its row-image power; the exact TV formula and width-gap lower bound rule out silently replacing it by a fresh aligned KSK. Native and compiled evaluators differ by an explicit kernel-vector/error inner product, with finite certified subgaussian and union bounds. Concrete constructors/hardness instances, the actual finite sampler MGF, reachable-factor covariance bounds, and the final implementation correctness budget are not discharged, so this row does not certify a TFHE parameter. |
| Suffix-RLWE and seeded-mask proof boundary | `FormalProof4FHE.TFHE.SuffixRLWEPRG.KnownPrefix.addOffset_bijective`, `independentPrefix_uniform_evalDist`, `PublicSeed.recognizer_advantage_eq`, `ProgrammableRandomOracle.programmedTableView_evalDist_eq_honest`, `priorQueryBad_uniform_le`, `WholeView.compactAdvantage_le_dense_add`, `CorrelatedError.reusedError_cancels`, `ConditionalSecurity.endpointAdvantage_le` | Implemented for all finite transport and game-accounting claims in the suffix/seeded-mask note. Adding or removing an independently sampled known prefix is an exact public batch permutation. Publishing a deterministic expansion with its seed is distinguishable from an independent uniform output with exact advantage `1 - 1 / |Output|`. In the finite random-oracle model, an injectively addressed block can instead be programmed with exact whole-table law after splitting off an independent complement; prior seed guesses cost at most `Q / |Seed|`. The final complete-view loss is `2 ε_Z + 2 ε_P₁ + 2 ε_P₂ + ε_aux`, with no row-count factor. The actual ternary suffix-subspace RLWE assumption, a concrete standard-model public-seed structured-matrix LWE assumption when ROM is not used, and implementation sampler/correctness certificates remain premises rather than Lean axioms. |
| Exact dense source-aligned constructors and balanced lvl02 source instance | `FormalProof4FHE.TFHE.SourceAlignedDenseJointLaw.randomPrefixFinish_pairEquiv`, `randomPrefixPair_uniform_evalDist`, `randomPrefixBuild_real_evalDist`, `randomPrefixBuild_uniform_evalDist`, `secondPrefixBuild_real_evalDist`, `secondPrefixBuild_uniform_evalDist`, `endpointAdvantage_le_three_sources`; `FormalProof4FHE.TFHE.TFHEppCandidateLvl02DenseSecurity.endpointAdvantage_le_three_sources`, `endpointAdvantage_le_hardness` | Implemented for the modified dense aligned-KSK format. One affine permutation of the complete uniform suffix-body/displayed-mask pair gives the first dense-prefix constructor, and fixed translations give both uniform branch equalities and the second prefix constructor. All constructors reproduce the whole correlated view exactly, yielding one suffix-source and two dense prefix-LWE advantages without statistical or rowwise losses. The candidate specialization fixes a uniform rank-one ring gadget scalarized over the complete aligned width, a binary 1024-coordinate prefix, and a centered-ternary 1024-coordinate suffix embedded with a zero prefix in the degree-2048 key. The resulting conditional loss is `2 ε_Z + 4 ε_P`. The suffix-subspace hardness premise, finite BRK/correction error laws, concrete BRK contribution map, widened generator/evaluator, sampler MGF bridge, and full correctness budget remain open. |
| TFHEpp correlated source-aligned correctness and parameter screen | `FormalProof4FHE.TFHE.TFHEppSourceAlignedParameterScreen.CorrelatedCorrectness.error_pairing_cancels`, `keySwitch_phase_eq_message_sub_fresh`, `AdaptiveFreshNoise.Certificate.adaptiveIndependentAbsTail`, `covarianceEnergy_spherical`, `Parameters.brkRowCount_eq`, `alignedWidth_eq`, `factorEnergy_le_bound`, `nominalSphericalCovarianceEnergy_le`, `nativeSubsetWidth_lt_alignedWidth`, `nominalFreshExponent_eq` | Implemented for the exact cancellation, independent-fresh-noise conditioning argument, and current non-bundled parameter arithmetic. If the pre-switch phase contains `<factor,brkError>` and the aligned KSK error is `brkError+freshError`, the reused BRK error cancels exactly. The factor may depend on the complete earlier transcript: independently sampling the fresh correction afterwards permits conditioning on the transcript and averaging one uniform MGF tail bound, with no reachable-factor union loss. The current shape has 3780 BRK rows and 3870720 aligned scalar columns versus 5516 native subset-KSK rows. Centered base-64 digits give factor-energy bound 3963617280; at integer fresh sigma 128 and threshold `2^28`, the isolated fresh term has exact Chernoff exponent `524288/945`. This does not certify TFHEpp: the widened correlated format is not implemented, the finite C++ sampler MGF bridge and ordinary bootstrap noise terms remain explicit, and the required hardness assumptions remain. The companion source-bound script and lattice-estimator proxy are maintained in Parameter-Selection. |
| Balanced correlated lvl02 candidate arithmetic | `FormalProof4FHE.TFHE.TFHEppSourceAlignedParameterScreen.CandidateLvl02.suffixDimension_eq`, `decompositionCoverage_eq`, `brkRowCount_eq`, `alignedWidth_eq`, `factorEnergyBound_eq`, `factorEnergy_le_bound`, `nominalSphericalCovarianceEnergy_le`, `nominalFreshExponent_eq` | Implemented for the selected modified-format candidate. The 64-bit degree-2048 target is split into a 1024-dimensional binary prefix and 1024-dimensional ternary suffix. Eighteen base-4 levels preserve 36 decomposition bits and give 36864 BRK rows, 75497472 aligned scalar columns, and worst-case factor energy 301989888. Fresh sigma `2^42` at threshold `2^60` has exact isolated Chernoff exponent `1024/9`. The companion full BDGL16 screen estimates the prefix, conservative suffix proxy, and input TLWE above the 131-bit per-term allocation. Those estimates are not Lean theorems; the structured suffix assumption, finite sampler MGF, full error composition, and widened correlated evaluator remain open. |
| Exact q27/CBD executable correlated format | `FormalProof4FHE.TFHE.SourceAlignedExecutableJointFormat.sourceBodyFromBRK_real`, `reuseBRKAssemble_real_eq_assemble`, `reuseBRKAssemble_kskBody_eq_rowFormula`, `executableRealSampler_eq_view`, `CandidateCBD27.candidateExecutableRealSampler_eq_candidateReal`, `literalKSKBytes_eq` | Implemented for the exact modified-format row algebra and sampling order. Fixing a complete real BRK, then drawing an independent dense prefix mask and CBD correction, produces exactly the real endpoint of the dense source-aligned theorem. Under the advertised contribution split, each KSK body is the implementation formula `<U,p> + brkBody - messagePhase + correction`; the corresponding streamed TFHEpp generator and weighted key-switch mechanics have an executable conformance test. A literal uncompressed q27 key is exactly 223556403200 bytes, so the generator uses a sink and introduces no seeded-compression premise. This does not establish that native secret-message TRGSW nonce rows provide the theorem's public linear BRK-contribution map: their message phase contains secret-product terms, although key generation can evaluate those terms using its private secrets. That native-map identification is the remaining cryptographic construction boundary; full bootstrap error composition and the stated RLWE/LWE assumptions also remain. |
| Native secret-message TRGSW barrier and diagonal-spectral boundary | `FormalProof4FHE.TFHE.NativeTRGSWBarrierAndSpectralBoundary.nonceRow_booleanPolynomial`, `no_separable_nonce_of_suffix_variation`, `no_affine_nonce_of_unit_cross_embedding`, `rawMaskRecoverySuccess_le_half`, `nativeBRKNormalization`, `diagonalFourierIdentity`, `orbitFilteredCorrelation_eq_fourierCoefficient`, `lowFrequencyCount_eq_binomialLowFrequencyCount`, `finiteRangeLeakageRemoval_binaryBound`, `completeChannelPosteriorEnergy_formula`, `completeChannel_fourier_le_posteriorSpectralRadius`, `completeChannel_conditionalNativeCircularSecurity` | Implemented for all unconditional finite/algebraic claims and the exact conditional composition theorem. Native body rows are public-linear, whereas nonce rows have a suffix/control product and mixed derivative `-hE_j`; the displayed mask is independent of the control bit and every displayed-mask-only raw-mask estimator succeeds with probability at most one half. Private cancellation does not remove that public-simulation barrier. Complete TGSW/BRK xor normalization, diagonal Walsh mass, orbit filtering, the exact binomial low-degree count, finite leakage removal, and the complete-channel posterior certificate are checked. The final bound keeps the low-degree complete affine-source compiler, random/zero endpoint, and `NativeDiagonalSpectralDecay` as explicit premises. No spectral decay or native TFHE parameter security is asserted. See `docs/NativeTRGSWBarrierAndSpectralBoundary.md`. |
| Complete native shared-prefix/suffix BRK+KSK channel | `FormalProof4FHE.TFHE.NativeTRGSWCompleteChannel.diagonalNativeView_evalDist_eq_realCloudKeyView`, `transform_fixedPrefixMessageView_evalDist`, `vecMul_add_gadgetPhase_add_error_eq_knownMessageAffine`, `card_supportLeakage`, `LowDegreeAffineSourceCertificate.lowFrequencyBound`, `one_sub_two_mul_le_posteriorSpectralRadius_of_decoder`, `realCloudKey_conditionalNativeCircularSecurity` | Implemented for the exact native finite channel and conditional composition. The diagonal channel is literally the existing real cloud-key law; the comparison samples an independent BRK message while preserving the same suffix/KSK construction. Public xor normalization retains the KSK and its correlation. Conditioning on the BRK message converts every direct TGSW body to an affine ring-LWE body; exact support restriction derives the `sqrt(2^(d+1) delta)` loss automatically. A successful parity decoder gives a matching posterior-radius lower bound. The joint shared-law affine-source game certificate, high-degree posterior decay, and random/zero endpoint remain premises, so no current TFHE parameter security is asserted. See `docs/NativeTRGSWCompleteChannel.md`. |
| Native suffix-KSK recovery and statistical spectral infeasibility | `FormalProof4FHE.TFHE.NativeTRGSWSpectralInfeasibility.probEvent_exhaustiveKSKDecoder_keyed_failure_le_zmod`, `binomial_spectralTail_lowerBound_of_pairDecoder`; `FormalProof4FHE.TFHE.NativeTRGSWConcreteSuffixSeparation.lvl10SuffixSeparated_centeredBall`, `probEvent_lvl10_exhaustiveKSKDecoder_failure_le_explicit`, `lvl10_radius127_falseCandidate_le_inv_twoPow`, `probEvent_lvl10_centeredBinomial_exhaustiveKSKDecoder_failure_le_inv_twoPow`; `FormalProof4FHE.TFHE.NativeTRGSWConcreteBRKRecovery.decodeLvl01BRK_eq_of_mem_support`, `probEvent_decodeLvl01BRK_ne_eq_zero` | Implemented for the finite conditional theorem, the concrete native TFHEpp lvl10 KSK layout, and native lvl01 correct-key BRK recovery. A top base-four unit row separates distinct centered-ternary suffix digits by at least `2^14`; centered radius `127` is therefore valid. The actual KSK dimensions give 630 binary prefix coordinates, 394 ternary suffix coordinates, and 5516 rows. For independent row errors the failure bound is `5516 tau + (2^630-1)3^394(255/2^16)^5516`; the collision term is formally at most `2^-42710`. For executable CBD width at most 127 the KSK tail is exactly zero. On the BRK side, a selected base-64 top body row carries codewords `0` and `2^26`; executable CBD width satisfying `2 eta < 2^26` makes coordinatewise recovery of the complete 630-bit BRK message fail with probability exactly zero, independently of whether the ring key is binary, ternary, or shared-prefix/ternary-suffix. Thus the statistical-decay premise is concretely incompatible with the proof-aligned CBD model, not merely abstractly so. Only the exact `std::normal_distribution`/conversion law remains if one insists on the current sampler. The complete heterogeneous affine source remains a joint computational premise: an exact xor counterexample rules out inference from marginal BRK/KSK security. A reduction of that joint source, a complete native instantiation of the aggregate theorem, and improvement of its full-key concentration loss are the remaining research boundary. See `docs/NativeTRGSWSpectralInfeasibility.md`. |
| Native aggregate high-pass security and full-key complexity leveraging | `FormalProof4FHE.TFHE.NativeTRGSWAggregateSecurityAndComplexityLeveraging.walshTransform_highPassWeight`, `aggregateNormalization_bounds`, `aggregateAcceptance_true_sub_false`, `diagonalGap_le_lowCount_mul_add_aggregate`, `pointOracle_aggregateGap_pos`, `fullKeyConcentration_le_leakageGamma`, `fullKeyAggregateAdvantage_le_sqrt_matchSquare`, `nativeCircularSecurity_with_complexityLeveraging`, `fullKeyConcentration_uniform_binary_ternary` | Implemented for the complete finite aggregate algebra and the generic complexity-leveraged reduction. The Jordan laws of the canonical high-pass measure are nonnegative and normalized for `d<t`; their gap selects every high frequency with the common factor `1/lambda_d`, and the sharp bound `1-N_{<=d}/2^t <= lambda_d <= (1+sqrt(N_{<=d}))/2` is proved. Hence one aggregate game represents the signed high-degree tail exactly. The point-oracle zero query has a strictly positive aggregate gap, so no black-box implication from only the low-degree source and endpoint is available. Instantiating the two-copy squared-bias theorem with the complete key gives `sqrt(2 C_half(K) epsilon)` and proves the square-root fake-key tilt optimal within the method. Uniform binary-prefix/ternary-suffix keys have exact concentration `2^t 3^r`. The final composition keeps complete-view construction defects, low-degree joint-affine security, doubled zero-row source security, and the endpoint explicit. Constructing the actual complete native aggregate view from an accepted full-key RLWE problem and avoiding the exponential concentration factor remain research obligations. See `docs/NativeTRGSWAggregateSecurityAndComplexityLeveraging.md`. |
| Concrete native aggregate cloud-key channel | `FormalProof4FHE.TFHE.NativeTRGSWAggregateConcreteChannel.aggregateOrbitExperiment_acceptance_eq_weightedOrbitMean`, `nativeAggregateView_acceptance_eq_aggregateAcceptance_of_probabilityMass`, `nativeAggregateView_acceptance_sub_aggregateAcceptance_le_certificate`, `realCloudKey_gap_le_low_add_nativeAggregate`, `realCloudKey_gap_le_low_add_certifiedNativeAggregate`, `realCloudKey_conditionalCertifiedAggregateSecurity` | Implemented for the complete native experiment and finite sampler bookkeeping. The challenger samples a uniform binary prefix, keeps a Jordan mask private, and invokes the existing complete BRK plus correlated suffix-KSK kernel at message `prefix xor mask`. Its acceptance is exactly the abstract weighted orbit mean. Exact point-mass samplers have zero defect. A mathematical PMF exists for each Jordan law, while a proof-carrying ticket-table approximation contributes at most twice its certified TV error per sign. The final theorem exposes only the low-degree affine-source certificate, concrete positive/negative native aggregate advantage, and endpoint. Reducing that concrete advantage to accepted full-key zero-row RLWE and improving the exponential full-key concentration loss remain research obligations. See `docs/NativeTRGSWAggregateConcreteChannel.md`. |
| Projected aggregate leakage and translation-only lower bound | `FormalProof4FHE.TFHE.NativeTRGSWAggregateProjectedLeakage.projectedAggregateAdvantage_le_sqrt_matchSquare`, `nativeAggregateGap_le_of_approximateErasure`, `diagonalFunctionalRatio_inverseWeightWitness_eq`, `halfRenyiConcentration_map_le`, `commonAggregateTranslationInvariant_iff_walsh_eq_one`, `commonAggregateTranslationInvariant_iff_evenWalshParity`, `prefix_eq_of_equal_leakage_phaseOblivious`, `two_le_projectedLeakageConcentration_of_phaseOblivious_lastCutoff`, `twoPow_card_le_projectedLeakageConcentration_of_phaseOblivious` | Implemented for the exact known-message zero-row translation, uniform-source sign erasure, arbitrary deterministic projected leakage, approximate erasure, exact diagonal norm, finite Walsh stabilizer, and concentration lower bound. The square-root tilted fake law is sharp for the diagonal method. Common invariance of the two canonical aggregate laws is equivalent to every retained Walsh character being one; the stabilizer is trivial for `d+2<=t` and is the even-parity subgroup for `d=t-1`. Hence an exact phase-oblivious public-translation builder with uniform binary prefix has `C_half(L(K)) >= 2^t` in the usual cutoff regime and the sharp residual parity lower bound `C_half(L(K)) >= 2` at the exceptional cutoff. Nonlinear source processing, KSK synthesis/correlation, and dual-mode or trapdoor simulation are outside this barrier and remain cryptographic construction questions. See `docs/NativeTRGSWAggregateProjectedLeakage.md`. |
| Native complete-view auxiliary zero-row source | `FormalProof4FHE.TFHE.NativeTRGSWCompleteViewAuxiliarySource.simulator_over_jointSource_evalDist_eq_targetView`, `simulatedIndependentView_sign_erasure`, `nativeKnownMessage_mapRows_exact`, `nativeCompleteView_uniform_sign_erasure`, `completeViewPrefixConcentration_uniform_binary`, `nativeCompleteViewAggregateGap_le_prefixMarginal`, `nativeCircularSecurity_with_completeViewPrefix`, `extractionBasedSourceAdvantage_lowerBound` | Implemented for the complete row-only native simulator, arbitrary real BRK/KSK/auxiliary correlations, explicit conditionally IID two-copy source, exact body/nonce translation, exact uniform sign erasure with independent uniform rows and jointly forwarded side state, prefix-only match-and-square loss, approximate erasure, final Fourier integration, and the extraction-source lower bound. The construction removes the suffix concentration factor: the exact loss is the Renyi-half concentration of the prefix marginal and equals `2^t` for a uniform binary prefix. Uniform row marginals alone are insufficient; independence from the forwarded KSK/auxiliary state is encoded in the uniform sampler. In this module the CVZR source is auxiliary-input zero-row RLWE with the genuine correlated side transcript; the following known-suffix reduction conditionally discharges that premise. Removing the remaining prefix match-and-square factor still requires a non-extractive programmable or dual-mode construction. See `docs/NativeTRGSWCompleteViewAuxiliarySource.md`. |
| Known-suffix prefix-RLWE reduction for CVZR | `FormalProof4FHE.TFHE.NativeTRGSWCVZRReduction.addKnownSuffixBlock_real`, `addKnownSuffixBlock_uniform_evalDist`, `addKnownSuffixCoefficientBlock_real`, `addKnownSuffixCoefficientBlock_uniform_evalDist`, `negacyclicProduct_prefix_apply_eq_dotProduct`, `prefixExtractedMask_uniform_evalDist`, `extractKSKBatch_real`, `knownSuffix_uniform_disjointBlock_branch_erasure`, `ExactCVZRCompiler.reduction_advantage_eq_half_targetAdvantage`, `approximateCVZR_targetAdvantage_le`, `cvzrAdvantage_le_prefixRLWE`, `twoCopyCVZRAdvantage_le_prefixRLWE`, `completeViewZeroRowReductionAdvantage_le_prefixRLWE`, `nativeCompleteViewAggregateGap_le_prefixRLWE` | Implemented for the exact algebra and game reduction in `sketch/CVZR.md`. Adding the known suffix transports the complete BRK zero-row block in one permutation; this is proved both ring-generically and directly for the coefficient-form prefix-RLWE source. One coefficient of each disjoint prefix-RLWE row yields an exactly uniform scalar prefix mask and the exact affine native KSK equation; the batched identity retains the full joint extracted-error vector. The uniform-source complete-block branch-erasure theorem permits an arbitrary common KSK/auxiliary builder because only its source blocks, not its output components, must be disjoint from the BRK block. The exact reduction has source advantage exactly half the CVZR advantage, hence factor two; complete-view TV defects are charged once, and the same theorem covers two local views in one source game. The canonical target is proved equal to the prior `completeViewZeroRowReductionAdvantage`, and the final prefix-marginal aggregate theorem is composed with twice the explicit prefix-RLWE advantage. The real-source side builder law and any complete-vector error-law comparison remain explicit. If the binary prefix occupies a proper coefficient block, the residual cryptographic premise is prefix-subspace RLWE rather than ordinary full-dimensional RLWE. See `docs/NativeTRGSWCVZRReduction.md`. |
| Concrete native CBD instantiation of CVZR | `FormalProof4FHE.TFHE.NativeTRGSWCVZRConcreteInstantiation.sourceIndexEquiv`, `selectedErrorVector_cbd_evalDist`, `extractedNativeKSKSampler_evalDist_eq_generateKeySwitchKey`, `buildNativeZeroBRK_independent_uniform_evalDist`, `extractedNativeZeroCloudKeySampler_evalDist_eq_generateBootstrapZeroCloudKey`, `nativeCVZRBuild_uniform_evalDist_eq`, `sourceAlignedNativeCVZRView_evalDist_eq_native`, `nativeCVZRAdvantage_le_two_prefixRLWE`, `nativeCVZR_reduction_advantage_eq_half` | Implemented exactly for the native shared-prefix/suffix zero-BRK cloud-key endpoint with coefficientwise CBD. The BRK and KSK row sets are explicitly disjoint and exhaustive. Complete coefficient extraction gives the joint scalar-CBD KSK law, known-suffix transport plus representation conversion is a whole-BRK bijection, and the fixed-key combined builder equals the native zero-BRK plus genuine KSK law. Deferred sampling identifies the source order with literal native key-generation order in both the real-zero and uniform-BRK branches. The final bound is one factor-two reduction to the explicit binary prefix-supported RLWE problem, and the constructed source advantage is exactly half the native CVZR advantage. No KSK side-builder, joint-error, representation, or sampler-order premise remains. Hardness of proper-prefix subspace RLWE remains a cryptographic assumption, and secret-message nonce rows are outside this zero-row theorem. See `docs/NativeTRGSWCVZRConcreteInstantiation.md`. |
| Parity-prefix CVZR discharge to ordinary binary RLWE | `FormalProof4FHE.RLWE.EvenOddDecomposition.joinRq_commRing_mul_even`, `FormalProof4FHE.RLWE.EvenSecretReduction.advantage_eq_smallRLWE`; `FormalProof4FHE.TFHE.NativeTRGSWCVZRParityPrefix.addParityKnownSuffixRow_real`, `addParityKnownSuffixRow_uniform_evalDist`, `evenSecretProduct_evenCoefficient_eq_dotProduct`, `parityExtractedMaskMatrix_uniform_evalDist`, `pairedEvenErrorVector_cbd_evalDist`, `extractParityKSKBatch_real`, `parityPrefixAdvantage_eq_smallBinaryRLWE`, `targetAdvantage_le_two_smallBinaryRLWE`, `cvzrOrdinaryRLWEReduction_advantage_eq_half` | Implemented for the exact game, coefficient, mask, and CBD transport layers. An even-supported binary secret in degree `2n` splits bijectively into two ordinary degree-`n` binary-RLWE blocks, so there is no residual prefix-subspace assumption for this layout. Known odd-suffix transport is exact on real rows and permutes uniform rows; KSK masks and selected CBD errors are proved jointly uniform/IID for the complete batch. Any exact parity CVZR compiler therefore has target advantage at most twice one ordinary binary-RLWE advantage, and the selected source advantage is exactly half the target advantage. The existing concrete native compiler remains a contiguous-layout instantiation; a literal interleaved cloud-key format must instantiate the final compiler record. This zero-row theorem does not solve secret-message nonce rows. See `docs/NativeTRGSWCVZRParityPrefix.md`. |
| Native restricted quadratic KDM from half-ring RLWE | `FormalProof4FHE.TFHE.NativeTRGSWQuadraticKDMAndTFHET.nativeNonceRow_eq_normalized`, `translateBRK_real`, `translateBRK_uniform_evalDist`, `nonceKDMMessage_eq_sum`, `parityJoin_mul`, `assembleParityZeroRow_real`, `assembleParityZeroRow_uniform_evalDist`, `aggregateNonceBody_eq_square`, `ExactDirectSourceCompiler.reduction_advantage_eq_targetAdvantage`, `halfRingMatchSquareReduction_advantage_eq`, `nativeRestrictedQuadraticKDMGap_le_halfRingRLWE`, `uniformBinaryControlConcentration` | Implemented for the exact nonce/body algebra, complete-BRK public translation, parity-split half-ring row construction, public quadratic aggregation, direct match-and-square source equality, source-count accounting, and control-length interpretation in `sketch/native_trgsw_quadratic_kdm_and_tfhe_t.tex`. The direct compiler maps real RLWE to the squared-bias game and uniform RLWE to its fair endpoint, avoiding the separate CVZR branch-selection factor. The final conditional bound is `sigma_real + sigma_zero + sqrt(2 C_half(P) Adv_half-RLWE)`. The compiler record explicitly requires the complete disjoint BRK/KSK/auxiliary sampler law; existing parity KSK-mask, batched extraction, and paired-CBD theorems discharge its representation components. The result is complexity-leveraged (`C_half(P)=2^t` for a uniform binary control prefix), uses the parity-split key law rather than claiming an implementation default, and treats `t` as the BRK control length rather than the key-switch digit count. See `docs/NativeTRGSWQuadraticKDMAndTFHET.md`. |
| Minimal complete-view circular-assumption hierarchy | `FormalProof4FHE.TFHE.CircularSecurityMinimalAssumption.affineTranslateRow_homogeneous`, `affineTranslateBatch_uniform_evalDist`, `affineTargetAdvantage_le_two_mul_sourceBound`, `aggregateNativeBodyRows_phase_linear`, `aggregateNegativeNativeNonceRows_phase_square`, `CoefficientProductExperiment.oneCircularAdvantage_le_minimalCorrelation`, `SquareExperiment.ofCoefficientProjection_correlationAdvantage_eq`, `minimalCorrelationSecurity_le`, `squareKeySecurity_le` | Implemented for the exact internal claims of `sketch/tfhe_circular_security_minimal_assumption.tex`. Public affine translation installs every ring-affine plaintext and permutes the whole uniform batch; an exact two-branch hybrid gives the factor-two standard source endpoint. Native body and negated nonce aggregation yield scaled `S` and `S^2` phases with exact errors. Complete-view self, independent-copy, and zero experiments separate coefficient-product correlation from the standard endpoint; the direct, minimal-correlation, and modified-square end-to-end bounds charge every defect once. Public projection transfers coefficient-product correlation to square correlation only in the forward direction. The direct one-circular, coefficient-product correlation, and square-correlation conditions are exposed as named propositions rather than proved from ordinary RLWE, so this entry does not assert current TFHE parameter security. See `docs/CircularSecurityMinimalAssumption.md`. |
| Concrete native minimal-correlation instantiation | `FormalProof4FHE.TFHE.NativeCircularSecurityInstantiation.nativeCloudKeyExperiment_selfSampler_eq_diagonalNativeView`, `nativeCloudKeyExperiment_independentSampler_eq_independentMessageNativeView`, `nativeCloudKeyExperiment_zeroSampler_eq_zeroMessageNativeView`, `nativeCloudKeyExperiment_selfSampler_evalDist_eq_realCloudKeyView`, `nativeCloudKeySecurity_le_correlation_add_standard`, `nativeCompleteViewSecurity_le_correlation_add_standard` | Implemented for the literal shared-prefix native channel. The generic self/independent/zero hybrid is factored through `ThreeGameExperiment`; its standard endpoint may be bundled without changing the split loss. The concrete experiment definitionally uses the genuine native BRK, independently sampled suffix, and same-key suffix KSK in every game. Its self distribution equals the existing real cloud-key law. A prescribed encryption-prefix-dependent payload, including an independently sampled base ciphertext challenge, can be retained in the same complete view. The compact bound is `Adv_native <= epsilon_correlation + epsilon_standard`; the first term is the exact diagonal-to-independent native premise, while the second bundles independent-message hiding and the zero-to-ideal endpoint. The correlation term remains an explicit nonstandard cryptographic assumption. See `docs/NativeCircularSecurityInstantiation.md`. |
| Hash-compressed and block-cycle alternatives to the full-prefix loss | `FormalProof4FHE.TFHE.NativeTRGSWHashCompressedSecurity.hasUniformOutput_of_surjectiveF2LinearHash`, `hashedBinaryPrefixConcentration_eq_twoPow`, `hashOnlyNativeGap_le`, `hashLossyDualModeNativeGap_le`, `no_short_uniformHash_phaseObliviousBuilder`, `blockCycleSecurity_le`, `exactPartitionBinaryBlockCycleSecurity_le`, `blockSourceRequirement_sufficient`, `vectorLWE_xorTransport_exact`, `nativeScalarAffineXorTransport_iff_constant` | Implemented for all conditional reduction and algebraic claims in `sketch/tthpowerof2.md`. Conditioned on a fixed balanced `r`-bit public hash, the leakage concentration is exactly `2^r`, so a digest-only builder has loss `sqrt(2^(r+1) sourceBound)`; the complete dual-mode theorem adds the two mode switches and sampler defect. The builder type can inspect only the digest and its public source view. The natural exact phase-oblivious translation builder is proved unable to use a balanced shorter hash at cutoff `d+2<=t`, so constructing the claimed complete-view hash-lossy mode remains a genuine cryptographic premise. The alternative acyclic block architecture has the exact sum-of-local-gaps and `t/b` bounds, with algebraic source requirement `epsilon <= 1/(2^(2 lambda+b+1) k^2)`. Vector-LWE XOR transport is exact and uniform-preserving; native ring scalar-affine transport admits only identity and global complement above characteristic two. See `docs/NativeTRGSWHashCompressedSecurity.md`. |
| Hash-lossy complete-view reduction and no-go boundary | `FormalProof4FHE.TFHE.NativeTRGSWHashLossyCompleteView.hashFiberLossyView_evalDist_eq_of_hash_eq`, `lossyUniformPrefixView_evalDist_eq_ordinary`, `averagedConditionalDigestConcentration_eq_twoPow`, `averagedUniformBinaryDigestMatchSquareGap_le`, `uniformBinaryHashLossyCompleteViewComposition_le_of_exactErasure`, `phaseObliviousHash_injective`, `approximatePhaseObliviousHash_defect_lowerBound`, `hashFactorizedDecodingProbability_le_cardRatio`, `binaryHashStatisticalModeSwitch_lowerBound_of_factorizedView` | Implemented for the finite theorem package in `sketch/hash_lossy_complete_view_native_tfhe.tex`. Uniform affine-fiber resampling gives exact digest factorization and preserves the unconditioned complete-view marginal. The source-coupled scalar theorem has loss `sqrt(2^r (2 sourceAdvantage + erasureDefect^2))`, and the final hybrid adds both mode switches, both diagonal defects, and one sampler defect. Exact phase-oblivious translation forces `r>=t`; approximate translation has TV defect at least `1/(4 lambda_d)`. A digest-factorized complete view permits prefix decoding with probability at most `2^(-(t-r))`, yielding the statistical mode-switch lower bound by TV data processing. No native ordinary/lossy generator is constructed: computational indistinguishability and source-coupled joint BRK/KSK/auxiliary generation remain the explicit cryptographic research premise. See `docs/NativeTRGSWHashLossyCompleteView.md`. |
| Conditional native hash-lossy dual-mode synthesis | `FormalProof4FHE.TFHE.NativeTRGSWProofDualMode.target_tvDist_le_of_sourceIndependent_erasure`, `completeConditionalDigestComposition_le`, `averagedUniformBinaryCompleteDigestComposition_le`, `averagedUniformBinaryCompleteDigestComposition_le_of_exactErasure`, `factorizedResidual_add_nonce_not_factorsThroughDigest`, `hiddenRank_nonceResidual_identity`, `factorizedHiddenRankResidual_add_nonceKDMMessage_not_factorsThroughDigest` | Implemented for every finite implication in `sketch/proofdualmode.md`. Source-independent construction forces the target branches to be close by the sum of diagonal and erasure defects. The complete native-to-ordinary-to-lossy hybrid includes both fidelity costs, both mode-switch costs, the source-coupled `2^r` radical, and one sampler cost. The exact-erasure specialization is `sqrt(2^(r+1) sourceAdvantage)`. A digest-factorized hidden-rank residual ceases to factor whenever a same-digest collision changes the nondegenerate native nonce KDM message; the existing expanded nonce theorem exhibits the prefix/prefix and prefix/suffix products. The translation and statistical-decoding no-go results are inherited from the preceding checked module. The concrete computational ordinary/lossy BRK/KSK/auxiliary generator is not specified by the sketch and remains a research premise. See `docs/NativeTRGSWProofDualMode.md`. |
| Support-sensitive aggregate accounting and robust leakage barrier | `FormalProof4FHE.TFHE.NativeTRGSWAggregateRobustLeakage.sum_lowSubsetFamily_supportBound_eq_binomial`, `supportSizeLowFrequencyBound_of_certificate`, `diagonalGap_le_affineCertificateSupportBounds_add_aggregate`, `diagonalGap_le_binomialSupportBounds_add_approximateAggregate`, `two_le_normalization_mul_sum_translationL1Defects`, `prefix_eq_of_equal_leakage_of_four_mul_normalization_mul_defect_lt_two`, `prefix_eq_of_shared_stochasticLeakageValue_of_small_pointwise_defect`, `two_mul_stochasticLeakageOverlap_le_normalization_mul_averageDefects` | Implemented exactly. Individual support-size bounds are retained as `sum_(j=1)^d choose(t,j) delta_j` rather than replaced by the count times one maximum; approximate Jordan samplers and an endpoint compose without losing this refinement. The installed affine-source certificate specializes this to `sum_(j=1)^d choose(t,j) sqrt(2^(j+1) delta)`, paying actual support size rather than the cutoff in every summand. A shift flipping one retained character has signed high-pass `L1` defect at least two, hence `2 <= lambda_d(D_plus+D_minus)` for the normalized Jordan laws. Four pointwise plaintext defects bounded by `eta` therefore cannot coexist at a nontrivial leakage collision when `4 lambda_d eta < 2`. The result extends to stochastic leakage: sufficiently accurate kernels have prefix-disjoint supports, and for average accuracy, twice the pairwise overlap is at most `lambda_d` times the four average `L1` defects. Approximate or randomized leakage thus does not provide a negligible-error escape from the natural public-translation barrier. See `docs/NativeTRGSWAggregateRobustLeakage.md`. |
| Native hard-theorem game composition | `FormalProof4FHE.TFHE.NativeTRGSWHardTheoremComposition.idealGap_le_two_mul_source_add_compilerDefects`, `abs_signedHighDegreeSum_le_of_completeViewCompiler`, `abs_signedHighDegreeSum_le_polynomialNormalization`, `constrainedBatchCompiler_advantage_le`, `scaledTernaryPreimages_yield_shortKernel`, `card_mul_one_sub_failure_sq_le_halfRenyiJointMass_of_uniformPrefix`, `hiddenModeComposition_advantage_le`, `jointSecurity_le_supportSum_add_polynomialSourceLoss` | Implemented for every implication whose premises are supplied in the hard-TRGSW note. One public complete-view aggregate compiler yields the one-shot signed-tail loss `2 lambda_d`, bounded exactly by `1+sqrt(N_{<=d})`; the support-sensitive low-frequency sum and endpoint are composed without reverting to a worst-case cutoff. A constrained-batch compiler yields the advertised joint BRK/KSK advantage accounting, while scaled ternary preimages yield a nonzero public-map kernel vector with coefficient bound `B+1`, exposing the SIS obstruction. Decoder success `1-beta` for a uniform prefix forces `C_half(L) >= |P|(1-beta)^2`. The ordinary/lossy hidden-mode assumptions imply the full hybrid bound including the total sampler defect. None of these theorems asserts the existence of the public aggregate compiler, the short noise-compatible factorization, or the witness-independent hidden lossy mode. Those three existential constructions remain the cryptographic research boundary. See `docs/NativeTRGSWHardTheoremComposition.md`. |
| Short constrained-factorization counting obstruction | `FormalProof4FHE.TFHE.JointSubsetKeyBRKRefined.probEvent_rowCombination_eq`, `shortFactorizationSuccess_le_card_pow`, `hasUnitCoordinate_of_rowCombination_eq_of_mappedTarget_ne_zero`, `shortFactorizationSuccess_le_primitive_filter` | Implemented exactly. A fixed unit-coordinate coefficient vector maps a uniform public matrix to a uniform gadget row, so any finite short family `C` succeeds with probability at most `|C| / |R|^n`. If the target is nonzero in a residue field, every representing vector is automatically unit-coordinate and arbitrary candidate families may be filtered without changing success. This is a feasibility barrier, not a construction of a short solver; higher 2-adic gadget-valuation strata require separate instantiation |
| Power-of-two local-ring constrained factorization | `FormalProof4FHE.TFHE.JointSubsetKeyBRKRefined.exists_matrix_factorization_of_map_rank_eq_width`, `zmodPowerOfTwo_exists_linearMap_factorization_of_binary_rank`, `zmodPowerOfTwo_factorizationFailure_le_binaryRankFailure`, `zmodPowerOfTwo_factorizationFailure_le` | Implemented. Injectivity after a surjective residue-field local homomorphism lifts to `L A = G` over the source ring. For scalar `ZMod (2^k)`, coefficientwise parity reduction of a uniform matrix is exactly uniform, factorization failure is contained in binary rank failure, and `rows = dimension + slack` gives the standard `2 / 2^(slack+1)` bound. This proves algebraic existence and failure probability, not coefficient shortness |
| Exact finite-field full-rank count and rectangular rank-failure bound | `FormalProof4FHE.FiniteFieldRank.rankFailure_exact`, `rankFailure_le` | Implemented |
| Fixed high-rank overlap reduces to the uniform rectangular rank experiment | `FormalProof4FHE.FiniteFieldRank.rankMulFailure_le_rectangular`, `FormalProof4FHE.GeneralizedSubspaceLWE.Adaptive.fixedRankLossBound_pietrzak` | Implemented |
| Adaptive first-bad rank-loss bound with an independent transcript tape | `FormalProof4FHE.GeneralizedSubspaceLWE.Adaptive.adaptiveRankLossWithTape_le_pietrzak` | Implemented |
| Concrete affine-fiber LWE simulator and exact real/uniform full-rank branch laws | `FormalProof4FHE.GeneralizedSubspaceLWE.Adaptive.goodSimulator`, `evalDist_goodSimulator_real`, `evalDist_goodSimulator_uniform` | Implemented |
| Actual adaptive logged-transcript rank-loss bound | `FormalProof4FHE.GeneralizedSubspaceLWE.Adaptive.probEvent_honestRankLoss_le_pietrzak`, `probEvent_affineHonestRankLoss_le_pietrzak` | Implemented |
| Bounded online LWE source compiles to ordinary matrix batch LWE | `FormalProof4FHE.GeneralizedSubspaceLWE.Adaptive.batchReduction`, `evalDist_onlineRealGame_eq_batch_game0`, `evalDist_onlineUniformGame_eq_batch_game1` | Implemented |
| End-to-end adaptive SLWE security from ordinary batch LWE | `FormalProof4FHE.GeneralizedSubspaceLWE.Adaptive.advantage_le_batchLWE_add_rankLoss`, `advantage_le_of_batchLWE` | Implemented; only the public query bound and ordinary-LWE bound remain as theorem hypotheses |

| Canonical native wrong-control marginal | `AugmentedResidual.NativeShifted.generatedControlSampler`, `canonicalWrongBranchControlSampler`, `wrongBranchSelectedControlSampler_evalDist_eq_canonical`, `averagedWrongBranchControlFailure_eq_canonical`, `tvDist_averagedWrongTransform_uniformPublicView_le_averagedCanonicalControlFailure`, `WholeKeyRankCertificate.ofCanonicalControlFailure` | Implemented exactly. Expanding the actual scalar-secret, ring-secret, BRK, KSK, and input-tape generators proves that every selected-control marginal has the same law: one uniform hidden bit, one uniform ring secret, and one native generated TRGSW control. The KSK, tape, unselected scalar bits, unselected BRK entries, scalar-coordinate name, key-switch gadget, and query count disappear with zero statistical loss. Consequently the whole wrong-view freshness budget is one coordinate-free scalar probability, which the canonical certificate constructor installs uniformly at every coordinate. This is a normalization of the remaining native rank/freshness premise, not a proof that its probability is negligible. |
| Direct canonical-control statistical fallback | `Native.ShiftedCandidateEvaluator.controlBranchDistance`, `rowBranchDistance_eq_controlBranchDistance`, `branchDistance_le_card_mul_controlBranchDistance`, `AugmentedResidual.NativeShifted.averagedCanonicalWrongBranchControlDistance`, `tvDist_averagedWrongTransform_uniformPublicView_le_card_mul_averagedCanonicalControlDistance`, `WholeKeyRankCertificate.ofCanonicalControlDistance` | Implemented exactly. Translation conjugacy removes every false/data row from the one-row TV defect, not only from bijectivity. The complete wrong public-view distance is at most `lweDimension * TGSW.rowCount` times the expected normalized row defect under the coordinate-free canonical control law. This gives the final certificate a sound route that does not require a high-probability permutation event. The row multiplier is explicit and must be absorbed by the eventual quantitative bound; no negligible bound is asserted yet. |
| Centered-binomial message-one normalization | `candidateControl_generatedControl_centeredBinomial_wrong_evalDist`, `canonicalMessageOneControlSampler`, `canonicalWrongBranchControl_candidateControl_evalDist_eq_messageOne`, `averagedCanonicalWrongBranchControlFailure_eq_messageOne`, `averagedCanonicalWrongBranchControlDistance_eq_messageOne`, `tvDist_averagedWrongTransform_uniformPublicView_le_averagedMessageOneControlFailure`, `tvDist_averagedWrongTransform_uniformPublicView_le_card_mul_averagedMessageOneControlDistance`, `WholeKeyRankCertificate.ofMessageOneControlFailure`, `WholeKeyRankCertificate.ofMessageOneControlDistance` | Implemented exactly. Centered-binomial negation symmetry identifies a generated encryption of the hidden bit, toggled by its complement, with one generated native TRGSW encryption of message one under the same ring secret. Averaging erases the uniform hidden-bit draw, so both the zero-one failure probability and direct normalized TV expectation are quantities over only a uniform ring secret and one message-one control. The full wrong-view endpoints and whole-key certificate constructors expose those normalized quantities without extra loss. This still does not prove either quantity negligible; that explicit identity-plus-digit-perturbation estimate is the remaining quantitative task. |
| Nonlinear wrong-control fiber/collision bound over the production row space | `LeftoverHash.fiberSecondMoment`, `collisionProbability_map_uniform_eq_fiberSecondMoment`, `tvDist_map_uniform_le_sqrt_fiberExcess`, `AugmentedResidual.NativeShifted.messageOneControlFiberSecondMoment`, `messageOneControlDistance_le_cappedFiberLoss`, `averagedCanonicalMessageOneControlCappedFiberLoss_le_of_goodFiberSecondMoment`, `tvDist_averagedWrongTransform_uniformPublicView_le_card_mul_averagedMessageOneControlCappedFiberLoss`, `WholeKeyRankCertificate.ofMessageOneControlCappedFiberLoss` | Implemented exactly. The selected message-one map is analyzed as an arbitrary deterministic endomorphism of the finite TLWE row space. Its collision probability is the normalized second moment of its exact fibers, and its distance from uniform is bounded by the minimum of one and half the square root of the relative excess above the permutation baseline. This requires neither linear digit decomposition nor a field coefficient ring, so it applies soundly to power-of-two `ZMod q`. The capped loss is averaged under the actual nonuniform generated-control sampler, multiplied by the explicit transformed-row count, and installed in the whole-key certificate. A second-moment bound `M2 <= |Row| * (1 + epsilon)` on good controls gives `sqrt(epsilon) / 2`, while all other controls cost only their exact bad-event probability. The canonical Gaussian-target endpoint now uses this capped obligation. No negligible estimate for the resulting explicit good-control error plus bad-control probability is claimed yet. |
| Symmetric compiled discrete Gaussian for native message-one normalization | `DiscreteGaussianSampler.TicketNegationSymmetric`, `scalarSampler_negationSymmetric`, `ringSampler_negationSymmetric`, `Native.ScalarSecretRandomization.transformBootstrappingKey_generate_of_negationSymmetric`, `canonicalWrongBranchControl_candidateControl_evalDist_eq_messageOne_of_negationSymmetric`, `averagedCanonicalWrongBranchControlDistance_eq_messageOne_of_negationSymmetric`, `tvDist_averagedWrongTransform_uniformPublicView_le_symmetricDiscreteGaussianFiberLoss`, `transformDirectBootstrappingKey_symmetricDiscreteGaussian_evalDist` | Implemented exactly. Equal finite ticket counts for each residue and its inverse make a certified executable Gaussian sampler exactly negation symmetric without discarding its approximation-to-ideal certificate. Symmetry lifts coefficientwise to the ring sampler, scalar XOR transport of native BRKs is exact, the hidden wrong-candidate bit is eliminated exactly, and the complete nonlinear fiber bound applies under the same Gaussian source sampler used for smudging. This is a compatibility interface; construction of negligible-error symmetric tables and negligible estimates for the wrong-control and selected-diagonal finite quantities remain explicit obligations. |
| Explicit native post-evaluation smudging and residual-first selected-diagonal composition | `Native.ConditionalSmudging.smudgeBootstrappingKey`, `tvDist_fixedMaskResidualSmudgedKey_fixedMaskWideKey_le`, `StaticDiagonal.tvDist_correctKeyExperiment_mask_fresh_le_jointChiSquare`, `StaticDiagonal.tvDist_correctStaticMaskJoint_independent_le_worstCaseStatic`, `StaticDiagonal.tvDist_averagedPostSmudgedCorrectTransform_realPublicView_le_selectedDiagonal`, `canonicalPostSmudgedResidualErasureCost_le_linearSmudgingError`, `canonicalPostSmudgedSelectedDiagonalMaskLoss_le_pairCollisionBound`, `secureAgainst_of_canonicalPostSmudgedSelectedDiagonal_coordinatePrediction_controlFailure_and_jointLWE`, `evaluationSecureAgainst_of_canonicalPostSmudgedSelectedDiagonal_coordinatePrediction_controlFailure_and_jointLWE` | Implemented exactly and asymptotically. The evaluator first computes the native shifted view and then adds independent wide noise to every BRK body. The proof erases the complete narrow residual by a fixed-mask translation hybrid. It then proves that every off-diagonal public mask is an exact additive one-time pad, even while retaining the transformed scalar/ring secrets and transported KSK/input tape; only the selected diagonal remains. Data processing reduces that coordinate to the existing joint diagonal chi-square law, and the complete adaptive mask law is obtained by exact fresh-mask completion. The expected residual-erasure cost is bounded by the checked centered-binomial/discrete-Gaussian linear-smudging budget and is negligible for the growing window. The selected-diagonal endpoint consumes the exact retained-fiber mask loss. The source-independent global pair-collision compatibility corollary remains logically valid, but its canonical negligibility premise is now formally refuted by a constant lower floor. Preferred base and arbitrary public-evaluation endpoints are security-only and contain no decoding, refresh, noise-margin, or correctness premise. Remaining obligations on this stronger statistical route are negligibility of the exact retained-fiber selected-diagonal loss, the exact generated-control failure estimate, native circular coordinate-prediction security, ordinary joint LWE, and reduction-class closure. The direct native CircLWE/KDM route remains the practical conditional security foundation; ordinary LWE/RLWE alone is not claimed to prove the intact TFHE cycle. |
| Unit-conditioned native retained-fiber slice | `digitTensor_eq_of_equalOffColumn_of_fixedError_eq_of_isUnit`, `fixedErrorDifferenceFiberProjection_injective`, `fixedErrorDifferenceFiberCard_le_pow_of_isUnit`, `canonicalUnitColumnFiberBoundFailureProbability_le` | Implemented exactly at full gadget capacity. If one retained source-error entry is a unit, then after every other block/level digit column is fixed, the transformed error determines the selected small-coefficient digit polynomial uniquely in every matrix row. The exact ciphertext-to-digit equivalence transfers this to an injection of each native retained-error fiber into the tensor with one column removed, giving cardinality at most `base^(m * (m - 1) * (degree + 1))`, where `m` is the TGSW row count. In the canonical centered-binomial family this existential slice property fails with probability at most `2^-m`. This is a genuine conditioned-fiber bound, not whole-ring uniformity. It does not by itself bound the self-kernel or paired-cokernel weights inside those fibers. |
| Unit-conditioned denominator-preserving self slice | `FiniteNormalizedRowMoment.sum_normalizedProduct_eq_sum_prod_rowNormalizedSums_constFiber`, `fixedErrorDifferenceNormalizedRowMomentSum_eq_sum_prod_rows`, `fixedErrorDiagonalNormalizedSelfPairCollisionExcess_eq_normalizedRowMoment_sub_nonempty`, `reconstructedRowNonemptyFiberCountAt_le_centeredSupport`, `fixedErrorDiagonalNormalizedSelfPairCollisionExcess_le_centeredSupportMomentRatio`, `fixedErrorDiagonalNormalizedSelfPairCollisionExcess_le_invTwoPow`, `canonicalSelfCollisionBound_negligible` | Implemented exactly and quantitatively. Totalized division by a product fiber factors rowwise, the transformed-error sum factors into row-local normalized acceptance sums, and the native equal-difference loss is exactly the resulting normalized moment minus one for every nonempty fiber, divided by the full difference-ciphertext cardinality. Every nonempty row fiber has a genuine witness, and its reconstructed target lies in an explicit centered polynomial box; choosing witnesses gives an injection of reachable targets into that finite support. For the canonical rank-one, six-level centered-binomial family, twice the coefficient support fits inside the modulus. After all twelve rows and the full native ciphertext denominator are retained, the actual fixed-error self-collision excess is at most `2^-N` for every supported source-error vector with a selected unit coordinate. The resulting envelope is formally negligible. The retained-fiber distinct-cokernel term and the independent native quadratic circular-coordinate reduction remain open. |
| Denominator-preserving distinct-pair character moment | `FiniteAdditiveCokernel.natCard_div_natCard_range_eq_natCard_annihilator`, `FiniteDistinctPairWitnessMoment.sum_distinct_card_common_sub_one_eq_nonzeroWitnessMoment`, `differencePairRowCokernelFactor_eq_card_commonAnnihilator`, `differencePairRowCokernelFactor_pow_eq_card_commonCharacterTuples`, `fixedErrorDiagonalDistinctPairCokernelExcess_eq_characterFactorialMoment'`, `fixedErrorDiagonalNormalizedDistinctPairCollisionExcess_eq_characterFactorialFiberAverage`, `fixedErrorDifferenceFiberDistinctCollisionAverageBound_of_characterFactorialMoment`, `CanonicalSelectedDiagonalDistinctCharacterMomentCertificate.toCokernel`, `CanonicalSelectedDiagonalNonzeroParityCharacterMomentCertificate.maskLoss_negligible` | Implemented exactly as a normal form and security-certificate bridge. Finite additive duality identifies each paired native row cokernel factor with the number of characters annihilating both row images. Taking the `ringRank` power counts tuples of such characters. In the retained distinct-pair sum, subtracting the uniform baseline removes precisely the trivial tuple, so the remaining excess is `sum_{chi != 0} N_chi * (N_chi - 1)`. Here `N_chi` is the number of retained differences accepted by the tuple in that transformed-error fiber. The normalized identity keeps the actual fiber cardinality and full difference-ciphertext denominator and cancels the challenge cardinality exactly. A pointwise bound `sum N_chi(N_chi-1) <= fiberCard * B` now feeds the existing Pearson security reduction directly. The canonical discrete-Gaussian and high-probability nonzero-parity certificate layers consume this character statement with no relaxation and inherit the selected-mask negligibility bridge. Deriving a negligible canonical `B` is the remaining statistical research obligation; this identity alone is not that estimate and does not address the separate native quadratic-KDM reduction. |
| Retained-character row convolution and centered Fourier factorization | `FiniteRowConvolution.card_mul_rowSumZeroFiberCard_eq_sum_prod_rowCharacterSum`, `FiniteRowConvolution.card_mul_rowSumZeroFiberCard_sub_rowChoiceCardProduct_eq_nontrivialFourierSum`, `FiniteRowConvolution.rowSumZeroFiberCard_le_add_nontrivialRowFourierNormSum_div_card`, `FinitePiAddCharDual.sum_ne_zero_evaluationEquiv`, `rowCharacterTupleAccepts_reconstruct_iff_rowPulledTupleSum_eq_zero`, `fixedErrorDifferenceCharacterTupleAcceptanceCard_eq_rowSumZeroCard`, `fixedErrorDifferenceCharacterFactorialMoment_eq_rowSumZeroMoment`, `card_mul_reconstructedCharacterTupleRowSumZeroCard_eq_sum_prod_rowFourierCoefficient`, `reconstructedCharacterTupleRowTestFourierCoefficient_ringRank_one`, `reconstructedRowOperatorEntry_eq_retainedOffset_add_minorSum`, `norm_reconstructedCharacterTupleRowTestFourierCoefficient_ringRank_one_eq_minorSum`, `reconstructedCharacterTupleRowTestFourierCoefficient_sourceError_eq_card_mul_character`, `card_mul_reconstructedCharacterTupleRowSumZeroCard_sub_validRowProduct_eq_sourceMode_add_remainder`, `sum_nontrivial_rankOneCharacterTuple_norm_one_add_apply_sq_eq_sourceFactor`, `reconstructedCharacterTupleRowSumZeroCard_sq_le_phaseAware`, `sum_nontrivial_reconstructedCharacterTupleRowSumZeroCard_sq_le_phaseAware`, `fixedErrorDifferenceCharacterFactorialMoment_le_rankOnePhaseAwareSquareMoment`, `CanonicalSelectedDiagonalNonzeroParityPhaseAwareFourierCertificate.toCharacterMoment`, `secureAgainst_of_canonicalPostSmudgedNonzeroParityPhaseAwareFourier_coordinatePrediction_controlFailure_and_jointLWE` | Implemented exactly through the canonical security-certificate bridge. Reconstructing a retained difference from its independent valid rows makes its complete native row operator the sum of single-row additive operators. Pulling back every accepting character therefore turns tuple acceptance into one zero-sum condition in the tuple-character group, so every `N_chi` is an exact dependent-row convolution zero fiber. Finite Pontryagin orthogonality transforms that fiber again and factors each coefficient as a product of row-local sums. The centered theorem removes the trivial dual character exactly, contributing the actual valid-row product rather than an ambient substitute, and its norm inequality preserves the complete target-group cardinality. Finite biduality then reindexes the abstract second-dual characters by unique concrete test-value tuples; for native ring rank one, each row coefficient is exactly a finite sum of the original native character evaluated on one reconstructed row-operator entry. Eliminating the forced selected digit expresses that entry as a fixed offset plus explicit small digit polynomials weighted by the selected/column minors. The fixed offset factors out with character norm one, so the coefficient norm is exactly a pure minor-phase character-sum norm. The nonzero source-error test tuple makes every minor vanish and yields a full-cardinality coefficient, proving that uniform cancellation over all nonzero test tuples is false. Its phase is exact: the complete row product is the retained-fiber cardinality times the outer character evaluated on the transformed error. A phase-aware centered identity separates this mode before norms are taken. Exact outer-character `L²` orthogonality evaluates the complete structured mode after the trivial character is removed: its squared mass is `4|G|-4` at zero transformed error and `2|G|-4` otherwise. A pointwise square inequality and its aggregate leave only the `L²` mass of the named non-source second-dual remainder opaque, and the resulting bound controls the exact factorial moment. On the canonical nonzero-parity event, Lean selects a unit column and converts this phase-aware moment into the character, cokernel, selected-mask, negligibility, and security interfaces with no further relaxation. The remaining statistical task is a quantitative minor-sum bound for the non-source remainder in the canonical centered-binomial or discrete-Gaussian family. This statistical factorization does not resolve the independent native degree-two cross-key KDM reduction. |

"Implemented" means the declaration is checked with warnings treated as errors, which rejects
`sorry`; final axiom information is recorded by `FormalProof4FHETest/AxiomAudit.lean`.

The generalized specialization result covers two static, heterogeneous secret views with
independent matrix batches and view-specific errors. The adaptive affine-projection development is
a separate oracle model and does not alter that exact specialization. Its concrete reduction now
closes the formerly named fixed-overlap and simulator-correctness obligations and exposes the
resulting ordinary batch-LWE adversary directly.

The block-binary development checks the finite computational reduction without adopting the
lattice estimator's heuristic attack costs as a theorem. Its strongest theorem uses one signed
matrix distinguisher and one randomized row reduction, so it does not separately absolute-value the
two masking sides or the individual row gaps. It also exposes the unsplit distance
`jointStatisticalGap`, which may be smaller than the sum of noise absorption and extraction.

The strongest split analytic route no longer assumes any bound on `noiseAbsorptionGap`. It proves
that gap is at most `nonlinearNoiseAbsorptionCost`, the exact finite expectation of a multiplicative
product bound over the actual key and narrow-error matrix. Each per-sample TV is evaluated after the
selected narrow errors have been summed, so additive cancellation is retained. The product remains
on the probability scale, and the formal dominance theorem
`nonlinearNoiseAbsorptionCost_le_min_expected_blocks` proves it is never worse than
`min(1, m * kℓ / (ℓ+1) * δ_scalar)`. The older shift-moment result is only an optional coarser
corollary.

`nonlinearNoiseAbsorptionCost` is an upper bound, not an asserted equality with
`noiseAbsorptionGap`: conditioning on the shared context, deterministic postprocessing, and the
universal independent-product overlap inequality can each be strict for a particular distribution.
The exact quantities remain `noiseAbsorptionGap` and, most sharply for the combined statistical
hop, `jointStatisticalGap`. Likewise, the smaller PMF `convolutionDistance` is applicable when the
summed shift is hidden; it is not substituted into the transcript reduction, where the public
challenge can carry information about the narrow-error matrix.

The paper itself uses a continuous Gaussian on the real torus. The concrete module instead gives
an exact ideal *discrete* specialization suitable for a `ZMod q` model: sample the centered integer
Gaussian with standard deviation `αq`, then reduce modulo `q`. This matches the direct standard-
deviation convention of the TFHE parameter entries in `lattice-estimator`; heuristic attack costs
from the estimator are not treated as proof assumptions. Because ideal discrete Gaussians have
infinite support while `ProbComp` computations have finite support, the formalization does not make
a false exact-sampler identification. The finite reduction is instantiated by the actual executable
sampler; `ModularGaussian` separately specifies the ideal PMF and its exact shift/convolution costs.

The remaining hypotheses in `advantage_le_of_ordinaryLWEBounds_nonlinear` are precisely bounds on
the two ordinary-LWE adversaries. They are cryptographic hardness premises, not statistical or
Gaussian lemmas, and cannot be removed by an information-theoretic reduction.

The shared-IKSK comparison is stronger than merely reusing the shared-randomness LWE assumption.
For a conventional independent input key `unusedPrefix || suffix`, projecting away the IKSK
entries for `unusedPrefix` leaves exactly the optimized IKSK for the nested key
`retainedKey || suffix`. The equality holds because the published shared IKSK never encrypts a
coordinate of `retainedKey`; its message encoder is typed to receive only the independently
sampled suffix. The scalar error and unused-prefix samplers are required to be total only where
their discarded draws must be marginalized in `ProbComp`'s subprobability semantics. This is an
operational sampler property, not a hardness or circular-security hypothesis. The explicit
`sharedIKSK_hardAgainst_of_fullIndependent` theorem transfers the same bound whenever the chosen
full-IKSK adversary class contains the suffix-projection reduction. BRK ciphertexts are not in
these projection games.

The `TFHE.Circular` module represents the joint `(BRK, IKSK)` view without pretending that its
components are independent, and `TFHE.Native` instantiates its abstract generators with the
concrete finite-modulus layouts. `TFHE.Encryption.Security` carries the same hidden scalar key into
an adaptive challenge selected after the cloud key is visible. Its joint-LWE reduction places the
entire zero/real-message KSK block and the challenge row in one transcript; this is necessary to
preserve their hidden-key correlation. Consequently the direct-TLWE obligations are discharged.

`TFHE.BootstrappingSecurity` additionally proves that native `Z + μH` TGSW sampling is exactly a
fresh direct module-LWE batch carrying the gadget-phase messages. The mask-coordinate rows carry
the bilinear cross-key values `-(s_j * (μ * g_l))`; the last block carries the affine values
`μ * g_l`. This equality is lifted through the real KSK and arbitrary downstream continuation,
with no statistical loss. The remaining premise is therefore the explicit
`DirectBilinearHardAgainst` KDM assumption, not an unspecified structured-ciphertext gap.
`oneTimeHardAgainst_of_directBilinear_and_jointLwe` composes it with the checked joint-LWE bound.
`TFHE.MultiQuerySecurity` additionally carries the same argument through a fixed vector of
`queryCount` challenges chosen after the cloud key is visible. Its second LWE block has exactly
that many rows, the cloud-key replacement occurs once for the entire vector, and equal scalar
noises give conventional batch LWE on `keySwitchSamples + queryCount` rows.
`TFHE.AdaptiveEncryptionSecurity` supplies the sequential strengthening: the adversary is a
query-bounded oracle computation and may choose later message pairs from earlier ciphertexts.
The checked source reduction uses one eager LWE row per charged query, and its uniform branch is
proved bit-independent for the complete adaptive computation.
`TFHE.CutCycleSecurity` further proves that after the opposite KSK messages have been zeroed, BRK
replacement reduces to two parallel binary-secret module-LWE advantages by a shared uniform
transcript translation. Thus both post-cut directions are standard LWE/module-LWE obligations;
the direct-bilinear premise is localized to the first replacement while the two-way cycle remains
intact. The abstract and concrete alternative-order theorems additionally show that selecting the
KSK as the first replacement yields an equivalent intact-cycle premise up to those same post-cut
terms, and provide a complete one-time bound in that ordering.
Ordinary LWE/RLWE and the direct-affine theorem do not by themselves establish this bilinear KDM
assumption. The exact scope and next steps are documented in `docs/TFHECircular.md`.

### Exact selected-diagonal rank-failure route

The selected self-correlated diagonal now also has an exact alternative to its finite-fiber
bound. Once the uniform difference ciphertext is fixed, bijectivity of its induced row operator
lifts to bijectivity on the complete public challenge matrix, so the uniform mask law is
transported exactly. Averaging zero cost on good differences and the universal unit bound on bad
differences proves that the whole mask hop is at most the probability of a non-bijective row
operator under the actual difference distribution. Combining this with the existing mixed
transformed-error distance gives the rank-sharp diagonal theorem and a whole-key certificate
constructor. This is valid over the production power-of-two coefficient ring and uses neither a
finite-field assumption nor a linear digitizer. The induced operator now has a canonical square
matrix whose entries are proved to be the identity plus the candidate-signed gadget digits.
Bijectivity is proved equivalent—not merely related—to its determinant being a unit, so the exact
bad-rank probability is exactly a determinant non-unit probability. A bounded whole-key
constructor accepts any candidate-wise estimate of this algebraic event. The exact-capacity
even-base case is now resolved negatively: a checked reduction modulo two and evaluation at
`X = 1` maps the row matrix to an exactly uniform square binary matrix. Its rank failure is at
least `1/2`, which forces the original determinant non-unit probability and the rank-sharp
diagonal loss to be at least `1/2` for either candidate. This rules out the determinant route for
the native power-of-two family. The direct side-information collision hybrid is now connected to
the whole-key certificate in exact side-wise and normalized Pearson forms. The Pearson term is now
also bounded by one source-error-independent total rectangular-pair excess, divided by the exact
difference/challenge normalization. The free native-image lift now bounds that total rank by rank
and connects the resulting normalized expression to the whole-key certificate. The equal-
difference slice is now proved to force this global relaxation above the original square
rank-failure probability, hence above `1/2` at exact capacity with even base. The global
pair-collision convenience premise is therefore formally non-negligible for the canonical family.
This does not lower-bound the exact retained-fiber loss. The equal-difference slice now has an
exact denominator-preserving row-normalized moment identity and a canonical `2^-N` upper bound
obtained from the centered support of every actually reachable reconstructed row target. The
distinct retained-fiber moment is now an exact centered row-Fourier product. Its unavoidable
source-error Fourier mode is split off with exact transformed-error phase; exploiting that phase
and bounding the remaining minor-weighted coefficients remain open, while the direct native
CircLWE/KDM route remains a sound conditional security endpoint.
