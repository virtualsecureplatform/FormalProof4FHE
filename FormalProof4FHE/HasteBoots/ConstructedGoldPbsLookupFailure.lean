module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupCaller
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupRunFacts
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsRadixLookup
@[expose] public section

/-! The comparison-lookup event of the final key-switch radix stage is a
canonical nonmember job of a rebuilt constructed lookup caller.

Claimed (`rebuilt_nonmember`): for an accepted standard-entry run observed in
an ambient program, given the proof serialization domain of its final radix
lookup context, `ConstructedGoldPbsRadixSplit.WrongLookup` on the ambient
history yields registry roots, a `RebuiltCaller` of the final-coefficient
stage on the radix lookup context and an ordinal with
`CanonicalLookupMembership.Nonmember`. The remaining caller premises come from
`ConstructedGoldPbsLookupRunFacts`.

Not claimed: the proof serialization domain (a premise here); any probability bound. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupFailure
open ConstructedGoldPbsRadixSplit (WrongLookup)
open ConstructedGoldClassicalStandardEntry (original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix nativeContext)
open ConstructedGoldNativeLookupChallengeWork (RebuiltCaller)
open NativeGoldRadixProgram (lookupContext)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section

variable {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : NativeGoldKeySwitchProgram.Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))

include computed in
/-- A failed comparison lookup on the candidate tables of the ambient history
is a canonical nonmember job of a rebuilt caller of the final radix lookup. -/
theorem rebuilt_nonmember {A : Type} (ambient : Program A)
    (observed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2.Sublist (run ambient world).run.2)
    (proofDomain : SharedProofSerializationDomain.Domain (lookupContext reached.context reached.radix).proof)
    (dummy : Digest)
    (wrong : WrongLookup ctx.bundle dummy world (run ambient world).run.2
      (nativeContext (original ctx) prior).front.input.proof.coefficients.val
      (nativeContext (original ctx) prior).front.input.proof.decomposition.borrowRoots.val) :
    ∃ (roots : Vector Digest)
      (caller : RebuiltCaller Memory ctx.bundle .finalCoefficients roots (lookupContext reached.context reached.radix) ambient world)
      (index : Fin caller.toCaller.origin.ready.jobs.length),
      CanonicalLookupMembership.Nonmember (caller.toCaller.data index) dummy := by
  obtain ⟨roots,same⟩ := ConstructedGoldPbsLookupRunFacts.context_eq ctx memory world prior reached work progress computed
  obtain ⟨policy,requests,rebuilt⟩ := ConstructedGoldPbsLookupRunFacts.rebuilt ctx memory world prior reached work progress computed
  have executed := ConstructedGoldPbsLookupRunFacts.executed ctx memory world prior reached work progress computed
  have seen := (ConstructedGoldPbsLookupRunFacts.observed ctx memory world prior reached work progress computed).trans observed
  have framed := ConstructedGoldPbsLookupRunFacts.framed ctx memory world prior reached work progress computed
  have parentDomain := ConstructedGoldPbsLookupRunFacts.parentDomain ctx memory world prior reached work progress computed
  have registryFits := ConstructedGoldPbsLookupRunFacts.registryFits ctx memory world prior reached work progress computed
  obtain ⟨index,bad⟩ := ConstructedGoldPbsLookupCaller.nonmember ctx.bundle .finalCoefficients roots
    (lookupContext reached.context reached.radix) same ctx.single ctx.batch reached.radix.linear.memory world
    reached.completed.prepared reached.completed.sources reached.completed.batches executed (Or.inr rfl) ambient seen framed
    parentDomain registryFits proofDomain policy requests rebuilt (helperStage := .finalHelper) (Or.inr rfl) dummy
    (fun origin => by
      obtain ⟨roles,sameHelper,index,job,_,outside⟩ := ConstructedGoldPbsRadixLookup.nonmember ctx memory world prior reached work
        progress computed dummy (run ambient world).run.2 origin wrong
      exact ⟨roles,sameHelper,index,job,outside⟩)
  exact ⟨roots,_,index,bad⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupFailure
