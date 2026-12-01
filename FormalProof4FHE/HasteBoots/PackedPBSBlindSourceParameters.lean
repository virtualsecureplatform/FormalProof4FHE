module
public import FormalProof4FHE.HasteBoots.AmbientSourceGeometry
public import FormalProof4FHE.HasteBoots.TransportedOriginalNTTSource
public import FormalProof4FHE.HasteBoots.TransportedOriginalHadamardSource
public import FormalProof4FHE.HasteBoots.PackedPBSHonestControlKeys
public import FormalProof4FHE.HasteBoots.PackedPBSSecondReconstruction
public import FormalProof4FHE.HasteBoots.PackedPBSAccumulator
public import FormalProof4FHE.HasteBoots.PublicAccumulatorContext
public import FormalProof4FHE.HasteBoots.ExecutedAccumulatorInputs
public import FormalProof4FHE.HasteBoots.AmbientMonomialNTT
public import FormalProof4FHE.HasteBoots.MonomialPublicZeroCheck
public import FormalProof4FHE.HasteBoots.ExecutedTransportedRectangularRadix
public import FormalProof4FHE.HasteBoots.ExecutedAmbientRectangularRadix
@[expose] public section

/-! Original blind-rotation decoder metadata is installed from one retained
public source allocation. These identities hold for every private-memory
branch and every emission owner, including the actual runtime selections.
No decoded source-value equality or authentication receipt is a premise. -/
namespace FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters
noncomputable section

section Factories
variable {F Cfg Input Digest Response Memory CommitMemory Index Private Public Term FirstMessage Message : Type}
  [Field F] {H : Cfg → ℕ} {b c r k count n queries : ℕ}
  (p : RecordedPaddedSource.Parameters F Cfg H b)
  (enc : MerkleOracle.Encoding Input Digest (List F))

/-- Every child selects the original source allocation before seeing memory. -/
def nttBase (raw : Index → Memory → AuthenticatedNTT.Scheme F Input Digest Cfg Response Memory CommitMemory
    b c r k p.front p.suffix p.degree queries (H p.tag)) (index : Index) (memory : Memory) :=
  AmbientSourceGeometry.ntt p enc (raw index memory)

def linearBase (raw : Memory → AuthenticatedLinear.Scheme F Input Digest Cfg Response Memory CommitMemory
    count b p.front p.suffix p.degree queries (H p.tag)) (memory : Memory) :=
  AmbientSourceGeometry.linear p enc (raw memory)

def productBase (raw : Memory → AuthenticatedPublicZeroCheck.Scheme F Private Public Term FirstMessage Message
    Input Digest Cfg Response Memory CommitMemory b n p.front p.suffix p.degree queries (H p.tag)) (memory : Memory) :=
  AmbientSourceGeometry.publicZero p enc (raw memory)
end Factories

section PublicAccumulator
variable {q cells lanes rows queries : ℕ} [Fact q.Prime]
  {Cfg Input Digest Response Memory CommitMemory : Type} {H : Cfg → ℕ}
  (p : RecordedPaddedSource.Parameters (ZMod q) Cfg H (2^lanes))
  (enc : MerkleOracle.Encoding Input Digest (List (ZMod q)))

/-- Public endpoints and the retained source allocation are fixed together. -/
def accumulatorFactory (rounds : PackedAccumulatorTrace.Rounds rows)
    (initial claimed : NativeBlindRotation.Cipher q (2^(cells+lanes)))
    (raw : Memory → AmbientAccumulator.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
      (2^lanes) cells rows p.front p.suffix p.degree queries (H p.tag)) :=
  PublicAccumulatorContext.factory rounds initial claimed
    (fun memory => AmbientSourceGeometry.accumulator p enc (raw memory))

theorem public_accumulator_parameters (rounds : PackedAccumulatorTrace.Rounds rows)
    (initial claimed : NativeBlindRotation.Cipher q (2^(cells+lanes)))
    (raw : Memory → AmbientAccumulator.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
      (2^lanes) cells rows p.front p.suffix p.degree queries (H p.tag)) (memory : Memory) (factor : Fin 7) :
    AmbientSourceDescriptor.parameters (front := p.front) H
      ((accumulatorFactory p enc rounds initial claimed raw memory).tag factor) rfl
      (accumulatorFactory p enc rounds initial claimed raw memory).domain p.capacity p.radius = p :=
  AmbientSourceGeometry.parameters p
end PublicAccumulator

section OriginalStages
open NativeRootMessage (Digest)
variable {q b c r k d n queries : ℕ} [Fact q.Prime]
  {Cfg Input Response Memory CommitMemory FirstMessage Message : Type} {H : Cfg → ℕ}
  (p : RecordedPaddedSource.Parameters (ZMod q) Cfg H b)
  (enc : MerkleOracle.Encoding Input Digest (List (ZMod q)))
  (rawNTT : Fin (2*d+1) → Memory → AuthenticatedNTT.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    b c r k p.front p.suffix p.degree queries (H p.tag))
  (rawHadamard : AuthenticatedZeroCheck.Scheme (ZMod q) (PBSHadamard.Factor (2*d)) (PBSHadamard.Term (2*d))
    FirstMessage Message Input Digest Cfg Response Memory CommitMemory b n p.front p.suffix p.degree queries (H p.tag))
  (family : PackedPBSOriginalReferences.Family (2*d)) (inputs : PackedPBSDecompositionReferences.Inputs)
  (nodesEnough : 2*b ≤ q) (radix : ZMod q)
  (rawLinear : Memory → AuthenticatedLinear.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    (2*d+2) b p.front p.suffix p.degree queries (H p.tag))

/-- Original NTT decoder metadata is independent of its selected child memory. -/
theorem ntt_parameters
    (entry : Fin (2*d+1) × Memory × NTTSequence.Child (F := ZMod q) (Input := Input) (Digest := Digest)
      (Cfg := Cfg) (Response := Response) (Memory := Memory) (CommitMemory := CommitMemory)
      (b := b) (c := c) (r := r) (k := k) (front := p.front) (queries := queries) (height := H p.tag))
    (side : Bool) :
    TransportedOriginalNTTSource.parameters (nttBase p enc rawNTT) entry H p.capacity p.radius
      (fun _ => rfl) side = p := AmbientSourceGeometry.parameters p

theorem hadamard_parameters (factor : PBSHadamard.Factor (2*d)) :
    TransportedOriginalHadamardSource.parameters (AmbientSourceGeometry.zero p enc rawHadamard)
      H p.capacity p.radius (fun _ => rfl) factor = p := AmbientSourceGeometry.parameters p

/-- The original evaluation link follows from allocation routing, including
its final result slot. No equality of private decoded evaluations is assumed. -/
theorem evaluation_associated
    (entry : Fin (2*d+1) × Memory × NTTSequence.Child (F := ZMod q) (Input := Input) (Digest := Digest)
      (Cfg := Cfg) (Response := Response) (Memory := Memory) (CommitMemory := CommitMemory)
      (b := b) (c := c) (r := r) (k := k) (front := p.front) (queries := queries) (height := H p.tag)) :
    TransportedOriginalNTTSource.parameters (nttBase p enc rawNTT) entry H p.capacity p.radius
      (fun _ => rfl) true =
    TransportedOriginalHadamardSource.parameters (AmbientSourceGeometry.zero p enc rawHadamard)
      H p.capacity p.radius (fun _ => rfl) (PackedPBSOriginalReferences.evaluationFactor entry.1) := rfl

/-- Native relation/root construction retains the allocation's full decoder. -/
theorem reconstruction_parameters (half : Bool) (memory : Memory) (factor : Fin (2*d+2)) :
    let scheme := PackedPBSFirstReconstruction.reconstruction family inputs nodesEnough radix
      (linearBase p enc rawLinear) half memory
    AmbientSourceDescriptor.parameters (front := p.front) H (scheme.tag factor) rfl
      scheme.domain p.capacity p.radius = p := AmbientSourceGeometry.parameters p

theorem second_reconstruction_parameters (memory : Memory) (factor : Fin (2*d+2)) :
    let scheme := PackedPBSSecondReconstruction.reconstruction family inputs
      (AmbientSourceGeometry.zero p enc rawHadamard) nodesEnough radix (linearBase p enc rawLinear) memory
    AmbientSourceDescriptor.parameters (front := p.front) H (scheme.tag factor) rfl
      scheme.domain p.capacity p.radius = p := AmbientSourceGeometry.parameters p
end OriginalStages

section ExecutedFamilies
open NativeRootMessage (Digest)
open scoped BigOperators
variable {q e padding d queries : ℕ} [Fact q.Prime]
  {Cfg Input Response Memory CommitMemory RetainedMemory Result : Type} {repetitions : Fin d → ℕ}
  (comparison : PackedPBSComparisonStage.Scheme Cfg Input Memory
    ((Fin (∑ i, repetitions i) → Digest) × RetainedMemory) Result d)
  (p : RecordedPaddedSource.Parameters (ZMod q) Cfg comparison.heights (e+padding))
  (enc : MerkleOracle.Encoding Input Digest (List (ZMod q)))
  (family : PackedPBSOriginalReferences.Family (2*d)) (inputs : PackedPBSDecompositionReferences.Inputs)
  (nodesEnough : 2*(e+padding) ≤ q) (radix : ZMod q)
  (rawLinear : Memory → AuthenticatedLinear.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    (2*d+2) (e+padding) p.front p.suffix p.degree queries (comparison.heights p.tag))

/-- The first reconstruction's transported owner family has the same original
descriptor for every actual prefix owner and every private memory. -/
theorem transported_family_parameters (half : Bool) (memory : Memory)
    (emission : AuthenticatedLinear.Prefix (Cfg := Cfg) (height := comparison.heights p.tag)
      (Input := Input) (Digest := Digest) (CommitMemory := CommitMemory) (count := 2*d+2))
    (factor : Fin (2*d+2)) :
    (ExecutedTransportedRectangularRadix.family comparison
      (PackedPBSFirstReconstruction.reconstruction family inputs nodesEnough radix (linearBase p enc rawLinear) half memory)
      p.capacity p.radius (fun _ => rfl) emission).parameters factor = p := AmbientSourceGeometry.parameters p

/-- Ambient second-phase owners use that identical decoder record. -/
theorem ambient_family_parameters (half : Bool) (memory : Memory)
    (emission : AmbientLinear.Prefix comparison.heights (Input := Input) (Digest := Digest)
      (CommitMemory := CommitMemory) (count := 2*d+2)) (factor : Fin (2*d+2)) :
    (ExecutedAmbientRectangularRadix.family comparison
      (PackedPBSFirstReconstruction.reconstruction family inputs nodesEnough radix (linearBase p enc rawLinear) half memory)
      p.capacity p.radius (fun _ => rfl) emission).parameters factor = p := AmbientSourceGeometry.parameters p
end ExecutedFamilies

section NativeAccumulator
open NativeRootMessage (Digest)
variable {q cells lanes rows d n queries accQueries : ℕ} [Fact q.Prime]
  {Cfg Input Response AccResponse Memory CommitMemory FirstMessage Message : Type} {H : Cfg → ℕ}
  (p : RecordedPaddedSource.Parameters (ZMod q) Cfg H (2^lanes))
  (enc : MerkleOracle.Encoding Input Digest (List (ZMod q)))
  (family : PackedPBSOriginalReferences.Family (2*d)) (inputs : PackedPBSDecompositionReferences.Inputs)
  (rawHadamard : AuthenticatedZeroCheck.Scheme (ZMod q) (PBSHadamard.Factor (2*d)) (PBSHadamard.Term (2*d))
    FirstMessage Message Input Digest Cfg Response Memory CommitMemory (2^lanes) n p.front p.suffix p.degree queries (H p.tag))
  (accumulators : Fin 4 → NativeGoldParameterStore.Reference)
  (rounds : PackedAccumulatorTrace.Rounds rows)
  (initial claimed : NativeBlindRotation.Cipher q (2^(cells+lanes)))
  (raw : Memory → AmbientAccumulator.Scheme (ZMod q) Input Digest Cfg AccResponse Memory Memory
    (2^lanes) cells rows p.front p.suffix p.degree accQueries (H p.tag))

/-- Borrowing original caller roots and fixing public endpoints preserve the
same allocated descriptor at every actual accumulator source slot. -/
theorem accumulator_parameters (memory : Memory) (factor : Fin 7) :
    ExecutedAccumulatorInputs.parameters H
      (PackedPBSAccumulator.accumulator family inputs (AmbientSourceGeometry.zero p enc rawHadamard)
        accumulators (accumulatorFactory p enc rounds initial claimed raw) memory)
      p.capacity p.radius (fun _ => rfl) factor = p := AmbientSourceGeometry.parameters p
end NativeAccumulator

section NativeMonomial
open NativeRootMessage (Digest)
variable {q cells lanes rows rounds k queries zeroQueries : ℕ} [Fact q.Prime]
  {Cfg Input Response ZeroResponse Memory CommitMemory ZeroCommitMemory : Type} {H : Cfg → ℕ}
  (p : RecordedPaddedSource.Parameters (ZMod q) Cfg H (2^lanes))
  (enc : MerkleOracle.Encoding Input Digest (List (ZMod q)))
  (psi : ZMod q) (primitive : IsPrimitiveRoot psi (2^((cells+lanes)+1)))
  (coefficients evaluations : Bool → Digest)
  (raw : Bool → Memory → AuthenticatedNTT.Scheme (ZMod q) Input Digest Cfg Response Memory CommitMemory
    (2^lanes) cells (rows+1) k p.front p.suffix p.degree queries (H p.tag))
  (firstSmall : (2*(2^lanes)-1)*2+1 ≤ q) (roundSmall : (2*(2^lanes)-1)*3+1 ≤ q)
  (nodesEnough : 2*(2^lanes) ≤ (2*(2^lanes)-1)*2+1)
  (rotations : Fin rounds → Fin (2*(2^(cells+lanes))))
  (rawZero : Memory → AuthenticatedPublicZeroCheck.Scheme (ZMod q) Bool Unit Bool
    (Fin (2^lanes) → Fin ((2*(2^lanes)-1)*2+1) → ZMod q) (Fin ((2*(2^lanes)-1)*3+1) → ZMod q)
    Input Digest Cfg ZeroResponse Memory ZeroCommitMemory (2^lanes) (cells+rows)
    p.front p.suffix p.degree zeroQueries (H p.tag))

/-- Native butterflies and caller-bound roots preserve the retained monomial
decoder on both coefficient and evaluation sides. -/
theorem monomial_ntt_parameters (side : Bool) (memory : Memory) (source : Bool) :
    let scheme := AmbientMonomialNTT.factory enc (Nat.pow_add 2 cells lanes).symm psi primitive
      coefficients evaluations (nttBase p enc raw) side memory
    AmbientSourceDescriptor.parameters (front := p.front) H (scheme.tag source) rfl
      scheme.domain p.capacity p.radius = p := AmbientSourceGeometry.parameters p

/-- The actual public monomial-plan constructor keeps that same descriptor. -/
theorem monomial_product_parameters (memory : Memory) (source : Bool) :
    let scheme := MonomialPublicZeroCheck.stage firstSmall roundSmall nodesEnough enc psi rotations evaluations
      (productBase p enc rawZero memory)
    AmbientSourceDescriptor.parameters (front := p.front) H (scheme.tag source) rfl
      scheme.domain p.capacity p.radius = p := AmbientSourceGeometry.parameters p

/-- The native monomial evaluation/product association holds for every pair
of private memories, before selecting actual executed children. -/
theorem monomial_evaluations_associated (side : Bool) (nttMemory productMemory : Memory) :
    let ntt := AmbientMonomialNTT.factory enc (Nat.pow_add 2 cells lanes).symm psi primitive
      coefficients evaluations (nttBase p enc raw) side nttMemory
    let product := MonomialPublicZeroCheck.stage firstSmall roundSmall nodesEnough enc psi rotations evaluations
      (productBase p enc rawZero productMemory)
    AmbientSourceDescriptor.parameters (front := p.front) H (ntt.tag true) rfl
      ntt.domain p.capacity p.radius =
    AmbientSourceDescriptor.parameters (front := p.front) H (product.tag side) rfl
      product.domain p.capacity p.radius := rfl
end NativeMonomial

section HonestControls
open NativeRootMessage (Digest)
open scoped BigOperators
variable {q lanes d n queries : ℕ} [Fact q.Prime]
  {Cfg Input Response Memory CommitMemory FirstMessage Message RetainedMemory Selection Root Data : Type}
  {repetitions : Fin d → ℕ}
  (comparison : PackedPBSComparisonStage.Scheme Cfg Input Memory
    ((Fin (∑ i, repetitions i) → Digest) × RetainedMemory)
    (Selection × ShortCircuitSequence.Outcome Root Data Memory) d)
  (p : RecordedPaddedSource.Parameters (ZMod q) Cfg comparison.heights (2^lanes))
  (enc : MerkleOracle.Encoding Input Digest (List (ZMod q)))
  (rawHadamard : AuthenticatedZeroCheck.Scheme (ZMod q) (PBSHadamard.Factor (2*d)) (PBSHadamard.Term (2*d))
    FirstMessage Message Input Digest Cfg Response Memory CommitMemory (2^lanes) n
    p.front p.suffix p.degree queries (comparison.heights p.tag))

/-- Honest control setup borrows the same allocation's key-slot descriptor.
Its degree and decoding-radius admissions therefore use the native source code. -/
theorem control_parameters (slot : Fin (2*d)) :
    PackedPBSHonestControlKeys.parameters (AmbientSourceGeometry.zero p enc rawHadamard) comparison
      p.capacity p.radius (fun _ => rfl) slot = p := AmbientSourceGeometry.parameters p
end HonestControls

end
end FormalProof4FHE.HasteBoots.PackedPBSBlindSourceParameters
