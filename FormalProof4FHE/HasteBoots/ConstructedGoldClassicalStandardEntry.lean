module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalKeySwitchFrames
@[expose] public section

/-! Instantiate the original typed verifier with the standard trusted
1024/728/five-bit public switching-key input. The context digest and ordered
roots are runtime fields; this constructor neither authenticates them nor
models native key generation. It constructs the key once, before the PBS
entry, and passes that same object through all original continuations. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry
open NativeUsizeMessage (Usize)
open NativeRootMessage (Digest)
open NativePrefixCodec (Vector)
open NativeGoldPbsSetupWire (SwitchingKey BinaryKey Statement)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def switching (context : Digest) (roots : Vector Digest) (repetitions : Usize) : SwitchingKey :=
  ⟨⟨1024,728,5,repetitions⟩,context,roots⟩

structure Context (Memory : Type) where
  bundle : ClassicalGoldRoleBundle.Bundle
  id : Digest
  lutStep : Usize
  repetitions : Usize
  binary : BinaryKey
  switchingContext : Digest
  switchingRoots : Vector Digest
  switchingRepetitions : Usize
  statement : Statement
  proof : NativeGoldClassicalPbsEntry.Proof NativeGoldNttRelationWire.Proof NativeGoldRadixProgram.Proof
  runtime : NativeGoldClassicalPbsEntry.Runtime
  single : NativeGoldPcsProgram.Scheduler Memory
  batch : NativeGoldBatchPcsProgram.Scheduler Memory
  lookupFuel : ℕ
  equalityFuel : ℕ
  scalarFuel : ℕ
  accumulatorProof : NativeGoldAccumulatorWire.Proof
  monomialProof : NativeGoldMonomialWire.Proof
  keySwitchProof : NativeGoldKeySwitchWire.Proof

def original {Memory : Type} (ctx : Context Memory) : ConstructedGoldClassicalKeySwitchEntry.Context Memory :=
  let ntt : ConstructedGoldClassicalNttEntry.Context NativeGoldRadixProgram.Proof Memory :=
    ⟨ctx.bundle,ctx.id,ctx.lutStep,ctx.repetitions,ctx.binary,
      switching ctx.switchingContext ctx.switchingRoots ctx.switchingRepetitions,
      ctx.statement,ctx.proof,ctx.runtime,ctx.single,ctx.batch⟩
  ⟨⟨⟨⟨ntt,ctx.lookupFuel,ctx.equalityFuel,ctx.scalarFuel⟩,ctx.accumulatorProof⟩,ctx.monomialProof⟩,ctx.keySwitchProof⟩

def program {Memory : Type} (ctx : Context Memory) (memory : Memory) :=
  ConstructedGoldClassicalKeySwitchEntry.program (original ctx) memory

theorem retained {Memory : Type} (ctx : Context Memory) :
    (original ctx).monomial.accumulator.radix.ntt.switching =
      switching ctx.switchingContext ctx.switchingRoots ctx.switchingRepetitions ∧
    (original ctx).monomial.accumulator.radix.ntt.bundle = ctx.bundle ∧
    (original ctx).monomial.accumulator.radix.ntt.statement = ctx.statement ∧
    (original ctx).monomial.accumulator.radix.ntt.proof = ctx.proof ∧
    (original ctx).monomial.accumulator.proof = ctx.accumulatorProof ∧
    (original ctx).monomial.proof = ctx.monomialProof ∧
    (original ctx).proof = ctx.keySwitchProof := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem initialized_full {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress)))) :
    Framed progress.parent := by
  exact ConstructedGoldClassicalKeySwitchFrames.initialized_full (original ctx) memory world prior reached work progress computed
    (by change 5 ≤ 20; decide +kernel)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalStandardEntry
