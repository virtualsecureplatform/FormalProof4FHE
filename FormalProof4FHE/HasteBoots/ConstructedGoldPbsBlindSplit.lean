module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsNttLinks
public import FormalProof4FHE.HasteBoots.AccumulatorTrace
public import FormalProof4FHE.HasteBoots.BlindRotationMonomial
@[expose] public section

/-! Deterministic split of the blind-rotation event of the calibrated native
Goldilocks PBS verifier along the checks that precede the final key switch.

The verifier commits, under the main-source parameter object (role index 0,
19 variables, width 4, `2*1024*1024` scalars), four accumulator sources
(input, product, difference, output), seventeen coefficient sources (sixteen
digits and the external product), seventeen evaluation sources, two radix
input sources and two monomial evaluation sources; the sixteen bootstrapping
key sources are public roots. A source is read here from the candidate table
`table` of its key (context digest, root) in a history, as a packed array of
polynomials: polynomial `row`, half `half` occupies the scalars
`index + 1024*(row + 1024*half)` (`poly`).

Claimed: the pure identity `blind_cases` (a final accumulator that is not the
reference blind rotation contradicts one of eleven link relations between
arbitrary proposed tables), and `split`: for every standard-entry context,
world, history, reference and primitive root, `BlindResidual` implies `Links`,
one named sub-residual per link, on the candidate tables of the run's roots.

Not claimed: any probability bound; that an accepted run enforces any link
(the verifier's checks are listed in the status file, not proved here); that
the native array layout of the accumulator, NTT, radix and Hadamard checks is
the layout `poly` (it is the layout of `PackedAccumulatorTrace.scalar_address`
and of `NativeGoldNttLinkEvents.block`); a view of any source. `split` uses
neither acceptance nor the history. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindSplit
open ConstructedGoldPbsExperiment (Reference claimedAccumulator)
open ConstructedGoldPbsStageSplit (BlindResidual)
open ConstructedGoldClassicalStandardEntry (Context)
open ClassicalGoldRoleBundle (Bundle)
open NativeGoldRelationCandidates (reading)
open NativeGoldNttLinkEvents (block)
open NativeGoldKeySwitchMeaning (address)
open NativeCanonicalLookupWire (Source)
open NativeFieldRepresentation (goldValue)
open NativeBlindRotation (Poly Cipher Control digit)
open BlindRotationNTT (transform)
open BlindRotationMonomial (powers)
open AccumulatorTrace (Shape Arithmetic Linkage active)
open NativeFields (Goldilocks goldilocksModulus)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World sha512)
noncomputable section

/-- A proposed final accumulator that is not the reference blind rotation
contradicts one link of the chain, for arbitrary proposed tables. -/
theorem blind_cases {q log levels : ℕ} [Fact q.Prime] (psi : ZMod q) (primitive : IsPrimitiveRoot psi (2^(log+1)))
    (bits : ℕ) (shape : Shape) (tables : AccumulatorTrace.Tables q (2^log) shape.padded)
    (initial final : Cipher q (2^log)) (controls : Fin shape.rounds → Control q (2^log) levels × ℕ)
    (inputImage productImage result : Fin shape.rounds → Cipher q (2^log))
    (radix : Fin shape.rounds → Bool → Cipher q (2^log))
    (digits digitImages keys : Fin shape.rounds → Bool → Fin levels → Cipher q (2^log))
    (wrong : final ≠ NativeBlindRotation.run bits (List.ofFn controls) initial) :
    ¬Arithmetic tables ∨ ¬Linkage shape tables initial final ∨
      (∃ round half, inputImage round half ≠ transform log psi (tables.input (active shape round) half)) ∨
      (∃ round half, productImage round half ≠ transform log psi (tables.product (active shape round) half)) ∨
      (∃ round half, productImage round half ≠ inputImage round half * powers log psi (controls round).2) ∨
      (∃ round source half, radix round source half ≠ tables.difference (active shape round) source) ∨
      (∃ round source level half, digits round source level half ≠ digit bits level (radix round source half)) ∨
      (∃ round source level half, digitImages round source level half ≠ transform log psi (digits round source level half)) ∨
      (∃ round source level half, keys round source level half ≠ transform log psi ((controls round).1 source level half)) ∨
      (∃ round half, result round half ≠
        ∑ source : Bool, ∑ level : Fin levels, digitImages round source level half * keys round source level half) ∨
      (∃ round half, result round half ≠ transform log psi (tables.external (active shape round) half)) := by
  by_contra absent
  push Not at absent
  obtain ⟨arithmetic,linkage,inputLink,productLink,monomial,duplicate,canonical,digitLink,keyRows,product,resultLink⟩ := absent
  apply wrong
  refine AccumulatorTrace.output_eq_run shape tables initial final arithmetic linkage bits controls (fun round => ?_) (fun round => ?_)
  · funext half
    refine BlindRotationMonomial.rotate_of_pointwise log psi primitive _ _ (controls round).2 ?_
    rw [← productLink round half,← inputLink round half]
    exact monomial round half
  · refine BlindRotationNTT.externalProduct_of_pointwise log psi primitive bits _ _ _ (fun half => ?_)
    rw [← resultLink round half,product round half]
    refine Finset.sum_congr rfl (fun source _ => Finset.sum_congr rfl (fun level _ => ?_))
    rw [digitLink round source level half,canonical round source level half,duplicate round source half,keyRows round source level half]

/-- Parameter-only representative of an opening of a main source. -/
def target (bundle : Bundle) : NativeGoldPcsExecution.Context where
  tables := ⟨fun _ => false, fun _ => false, fun _ => none⟩
  parameters := ClassicalGoldRoleBundle.parameters bundle .coefficients
  transcript := ⟨[], fun _ => 0⟩
  root := fun _ => 0
  query := ⟨[], by decide⟩
  claimed := ⟨[], by decide⟩
  opening := ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩
  fieldFuel := 0

/-- Construction origin of the main-source parameter object. -/
def origin (bundle : Bundle) : CacheBackedSingleOpening.Origin (target bundle) :=
  AllocatedSingleOpeningOrigin.ofEntry (ClassicalGoldRoleBundle.entry bundle (ClassicalGoldRoleBundle.roleIndex .coefficients))
    (ClassicalGoldRoleBundle.entry_good bundle (ClassicalGoldRoleBundle.roleIndex .coefficients)) (target bundle) rfl

/-- Calibrated decoder radius of the main-source role. -/
def radius : ℕ := ConstructedGoldArithmeticCalibration.radius .coefficients

/-- Candidate table of the committed main source `key` (context digest, root)
in `history`: the common decoder of the main-source parameter object with the
owner log selected by `history`, in natural cell/lane order. -/
def table (bundle : Bundle) (dummy : Digest) (history : List Observation) (key : Source) (width : ℕ) : ℕ → Fin width → Goldilocks :=
  reading (ClassicalGoldRoleBundle.parameters bundle .coefficients)
    (GoldCommonSourceTable.rectangular (ClassicalGoldRoleBundle.parameters bundle .coefficients) (origin bundle).primitive
      (origin bundle).capacity dummy key.1 key.2 (SourceHistoryOwnerLog.selected history key.1 key.2) radius) width

/-- Context digest of the main-source parameter object in `world`. -/
def contextDigest (bundle : Bundle) (world : World) : Digest :=
  sha512 world (NativeGoldPbsParameters.contextInput (ClassicalGoldRoleBundle.parameters bundle .coefficients))

/-- Candidate table, at width 4, of the main source with root number `slot` of `roots`. -/
def rootTable (bundle : Bundle) (dummy : Digest) (world : World) (history : List Observation) (roots : List Digest) (slot : ℕ) :
    ℕ → Fin 4 → Goldilocks :=
  table bundle dummy history (contextDigest bundle world,roots.getD slot dummy) 4

/-- Polynomial `row`, half `half` of a packed main source: the scalars
`index + 1024*(row + 1024*half)` of the flat table. -/
def poly (flatTable : ℕ → Fin 4 → Goldilocks) (row : ℕ) (half : Bool) : Poly goldilocksModulus (2^10) :=
  block 10 flatTable (row+2^10*(if half then 1 else 0))

/-- Root slot of digit `level` of ciphertext half `source`. -/
def slot (source : Bool) (level : Fin 8) : ℕ := (if source then 8 else 0)+level.val

/-- Flat tables of all committed sources of the blind rotation. -/
structure Tables where
  input : ℕ → Fin 4 → Goldilocks
  product : ℕ → Fin 4 → Goldilocks
  difference : ℕ → Fin 4 → Goldilocks
  output : ℕ → Fin 4 → Goldilocks
  external : ℕ → Fin 4 → Goldilocks
  radix : Bool → ℕ → Fin 4 → Goldilocks
  digit : Bool → Fin 8 → ℕ → Fin 4 → Goldilocks
  digitImage : Bool → Fin 8 → ℕ → Fin 4 → Goldilocks
  key : Bool → Fin 8 → ℕ → Fin 4 → Goldilocks
  result : ℕ → Fin 4 → Goldilocks
  monomial : Bool → ℕ → Fin 4 → Goldilocks

variable {Memory : Type}

/-- Candidate tables of the sources of a standard-entry context in a history:
accumulator roots 0..3, coefficient roots 0..16, evaluation roots 0..16,
input roots 0..1, bootstrapping-key roots 0..15, monomial evaluation roots 0..1. -/
def tables (dummy : Digest) (world : World) (history : List Observation) (ctx : Context Memory) : Tables where
  input := rootTable ctx.bundle dummy world history ctx.proof.payload.sources.accumulators.val 0
  product := rootTable ctx.bundle dummy world history ctx.proof.payload.sources.accumulators.val 1
  difference := rootTable ctx.bundle dummy world history ctx.proof.payload.sources.accumulators.val 2
  output := rootTable ctx.bundle dummy world history ctx.proof.payload.sources.accumulators.val 3
  external := rootTable ctx.bundle dummy world history ctx.proof.payload.sources.coefficients.val 16
  radix := fun source => rootTable ctx.bundle dummy world history ctx.proof.payload.sources.inputs.val (if source then 1 else 0)
  digit := fun source level => rootTable ctx.bundle dummy world history ctx.proof.payload.sources.coefficients.val (slot source level)
  digitImage := fun source level =>
    rootTable ctx.bundle dummy world history ctx.proof.payload.sources.evaluations.val (slot source level)
  key := fun source level => rootTable ctx.bundle dummy world history ctx.binary.roots.val (slot source level)
  result := rootTable ctx.bundle dummy world history ctx.proof.payload.sources.evaluations.val 16
  monomial := fun last => rootTable ctx.bundle dummy world history ctx.monomialProof.evaluations.val (if last then 1 else 0)

/-- The 728 active rounds in 1024 padded rows. -/
def shape : Shape := ⟨728,1024,by decide,by decide⟩

/-- The five accumulator arrays of all padded rows. -/
def trace (source : Tables) : AccumulatorTrace.Tables goldilocksModulus (2^10) shape.padded where
  input := fun row => poly source.input row.val
  product := fun row => poly source.product row.val
  difference := fun row => poly source.difference row.val
  external := fun row => poly source.external row.val
  output := fun row => poly source.output row.val

/-- Public inputs computed by the verifier from the statement. -/
def publicInputs (ctx : Context Memory) : Option NativeGoldPbsPublicInputs.Output :=
  NativeGoldPbsPublicInputs.build (ConstructedGoldPbsHadamardEntry.config ctx.lutStep ctx.repetitions) ctx.statement

/-- The verifier's public initial accumulator; zero if unavailable. -/
def publicInitial (ctx : Context Memory) : Cipher goldilocksModulus (2^10) :=
  fun half index => goldValue ((((publicInputs ctx).map NativeGoldPbsPublicInputs.Output.initial).getD []).getD (address (2^10) half index) 0)

/-- The verifier's public rotation of a round; zero if unavailable. -/
def publicRotation (ctx : Context Memory) (round : ℕ) : ℕ :=
  ((((publicInputs ctx).map (fun out : NativeGoldPbsPublicInputs.Output => out.plan.rotations)).getD []).getD round 0).val

/-- Reference frontend of the statement. -/
def front (reference : Reference) : NativePublic.Frontend goldilocksModulus 728 1024 :=
  NativePublic.frontend (n := 1024) reference.stride reference.input.1 reference.input.2

/-- The verifier's public initial accumulator or a public rotation is not the reference frontend's. -/
def WrongFrontend (ctx : Context Memory) (reference : Reference) : Prop :=
  publicInitial ctx ≠ NativePBS.initial (front reference) ∨
    ∃ round : Fin 728, publicRotation ctx round.val ≠ (front reference).rotations round

/-- Some row violates `difference = product - input` or `output = input + external`. -/
def WrongArithmetic (source : Tables) : Prop := ¬Arithmetic (trace source)

/-- The input array does not start at the public initial accumulator, the
output array does not end at the claimed final accumulator, or some input row
is not the preceding output row. -/
def WrongLinkage (source : Tables) (ctx : Context Memory) : Prop :=
  ¬Linkage shape (trace source) (publicInitial ctx) (claimedAccumulator ctx)

/-- A monomial evaluation source is not the transform of its accumulator source. -/
def WrongMonomialTransform (psi : Goldilocks) (source : Tables) : Prop :=
  (∃ (round : Fin 728) (half : Bool),
      poly (source.monomial false) round.val half ≠ transform 10 psi (poly source.input round.val half)) ∨
    ∃ (round : Fin 728) (half : Bool),
      poly (source.monomial true) round.val half ≠ transform 10 psi (poly source.product round.val half)

/-- The product image is not the input image times the public monomial powers. -/
def WrongMonomialProduct (psi : Goldilocks) (source : Tables) (ctx : Context Memory) : Prop :=
  ∃ (round : Fin 728) (half : Bool), poly (source.monomial true) round.val half ≠
    poly (source.monomial false) round.val half * powers 10 psi (publicRotation ctx round.val)

/-- A radix input source is not the duplicated half of the difference array. -/
def WrongDuplicate (source : Tables) : Prop :=
  ∃ (round : Fin 728) (half copy : Bool), poly (source.radix half) round.val copy ≠ poly source.difference round.val half

/-- A coefficient digit source is not the canonical digit of its radix input source. -/
def WrongCoefficientDigits (source : Tables) : Prop :=
  ∃ (round : Fin 728) (half : Bool) (level : Fin 8) (copy : Bool),
    poly (source.digit half level) round.val copy ≠ digit 8 level (poly (source.radix half) round.val copy)

/-- An evaluation digit source is not the transform of its coefficient source. -/
def WrongDigitTransform (psi : Goldilocks) (source : Tables) : Prop :=
  ∃ (round : Fin 728) (half : Bool) (level : Fin 8) (copy : Bool),
    poly (source.digitImage half level) round.val copy ≠ transform 10 psi (poly (source.digit half level) round.val copy)

/-- A bootstrapping-key source is not the transform of the reference key row. -/
def WrongKeyRows (psi : Goldilocks) (source : Tables) (reference : Reference) : Prop :=
  ∃ (round : Fin 728) (half : Bool) (level : Fin 8) (target : Bool),
    poly (source.key half level) round.val target ≠ transform 10 psi (reference.key.blind round half level target)

/-- The result evaluation source is not the sum of the sixteen digit/key products. -/
def WrongProduct (source : Tables) : Prop :=
  ∃ (round : Fin 728) (target : Bool), poly source.result round.val target ≠
    ∑ half : Bool, ∑ level : Fin 8, poly (source.digitImage half level) round.val target * poly (source.key half level) round.val target

/-- The result evaluation source is not the transform of the external-product coefficient source. -/
def WrongResultTransform (psi : Goldilocks) (source : Tables) : Prop :=
  ∃ (round : Fin 728) (target : Bool),
    poly source.result round.val target ≠ transform 10 psi (poly source.external round.val target)

/-- One named sub-residual per committed link of the blind-rotation chain. -/
def Chain (psi : Goldilocks) (source : Tables) (ctx : Context Memory) (reference : Reference) : Prop :=
  WrongArithmetic source ∨ WrongLinkage source ctx ∨ WrongMonomialTransform psi source ∨
    WrongMonomialProduct psi source ctx ∨ WrongDuplicate source ∨ WrongCoefficientDigits source ∨
    WrongDigitTransform psi source ∨ WrongKeyRows psi source reference ∨ WrongProduct source ∨ WrongResultTransform psi source

/-- A wrong public frontend or a broken committed link. -/
def Links (psi : Goldilocks) (source : Tables) (ctx : Context Memory) (reference : Reference) : Prop :=
  WrongFrontend ctx reference ∨ Chain psi source ctx reference

/-- The reference accumulator is the blind rotation over the reference frontend. -/
theorem reference_accumulator (reference : Reference) :
    reference.accumulator = NativeBlindRotation.run 8
      (List.ofFn (fun round : Fin 728 => (reference.key.blind round,(front reference).rotations round)))
      (NativePBS.initial (front reference)) := rfl

/-- A wrong claimed final accumulator contradicts one link, for arbitrary source tables. -/
theorem links (psi : Goldilocks) (primitive : IsPrimitiveRoot psi (2^(10+1))) (source : Tables) (ctx : Context Memory)
    (reference : Reference) (blind : BlindResidual ctx reference) : Links psi source ctx reference := by
  by_cases frontend : WrongFrontend ctx reference
  · exact Or.inl frontend
  right
  unfold WrongFrontend at frontend
  push Not at frontend
  obtain ⟨initial,rotations⟩ := frontend
  have wrong : claimedAccumulator ctx ≠ NativeBlindRotation.run 8
      (List.ofFn (fun round : Fin shape.rounds => (reference.key.blind round,(front reference).rotations round)))
      (publicInitial ctx) := by
    rw [initial]
    exact blind
  rcases blind_cases psi primitive 8 shape (trace source) (publicInitial ctx) (claimedAccumulator ctx)
      (fun round : Fin shape.rounds => (reference.key.blind round,(front reference).rotations round))
      (fun round => poly (source.monomial false) round.val) (fun round => poly (source.monomial true) round.val)
      (fun round => poly source.result round.val) (fun round half => poly (source.radix half) round.val)
      (fun round half level => poly (source.digit half level) round.val)
      (fun round half level => poly (source.digitImage half level) round.val)
      (fun round half level => poly (source.key half level) round.val) wrong with
    arithmetic | linkage | first | last | monomial | duplicate | canonical | digits | keys | product | result
  · exact Or.inl arithmetic
  · exact Or.inr (Or.inl linkage)
  · exact Or.inr (Or.inr (Or.inl (Or.inl first)))
  · exact Or.inr (Or.inr (Or.inl (Or.inr last)))
  · obtain ⟨round,half,different⟩ := monomial
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨round,half,?_⟩)))
    rw [rotations round]
    exact different
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl duplicate))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl canonical)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl digits))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl keys)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl product))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr result))))))))

/-- `BlindResidual` implies a named sub-residual on the candidate tables of
the run's roots in any history. -/
theorem split (dummy : Digest) (world : World) (history : List Observation) (ctx : Context Memory) (reference : Reference)
    (primitive : IsPrimitiveRoot (ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables) (2^(10+1)))
    (blind : BlindResidual ctx reference) :
    Links (ConstructedGoldPbsIncrementSplit.nttRoot ctx.runtime.tables) (tables dummy world history ctx) ctx reference :=
  links _ primitive _ ctx reference blind

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindSplit
