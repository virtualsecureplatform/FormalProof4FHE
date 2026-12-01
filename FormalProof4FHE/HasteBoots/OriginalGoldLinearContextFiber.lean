module
public import FormalProof4FHE.HasteBoots.OriginalGoldLinearContextCuts
public import FormalProof4FHE.HasteBoots.ProgramFirstReadFiber
@[expose] public section

/-! Matched actual source keys at a common first-read fiber identify full
cached parameter objects, outside the existing whole-history hash event.
For the original allocated family, both actual full-history decoder tables
then equal the same prefix decoder. Matching native phases and source-slot
keys across adaptive executions remains an explicit separate obligation. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLinearContextFiber
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open NativeGoldLinearProgram (Context)
open NativeCanonicalLookupWire (Source)
open NativeRootMessage (Digest)
open NativeGoldBlockCode (Stored)
open NativeBrakedownContext (Parameters)
open InputIndexedOracle (Input World)
open OracleProgram (Program run runPrefix)
noncomputable section

theorem parameters_eq_or_bad {A : Type} {program : Program A} {world : World} {input : Input}
    (first : ProgramFirstStreamRead.First program world input) (other : World)
    (same : (runPrefix first.position program other).run = (runPrefix first.position program world).run)
    (key : Source) (original candidate : Parameters Stored)
    (left : NativeLookupCommonFirstCut.AtCut first key original)
    (right : NativeLookupCommonFirstCut.AtCut (ProgramFirstReadFiber.transport first other same) key candidate)
    (dummy : Digest) : original = candidate ∨ NativeRootFamilyLifetime.Bad dummy (run program world).run.2 := by
  have cached := right.2.2
  change (JointHashCache.project (runPrefix first.position program other).run.2).cache
    (GoldContextInput.bytes candidate) = some key.1 at cached
  rw [congrArg Prod.snd same] at cached
  exact NativeLookupCommonFirstCut.parameters_unique first key original candidate left cached dummy

theorem source {A : Type} (program : Program A) (bundle : Bundle) (stage : Stage)
    (leftContext rightContext : Context) (world other : World) {input : Input}
    (first : ProgramFirstStreamRead.First program world input)
    (same : (runPrefix first.position program other).run = (runPrefix first.position program world).run)
    (leftSlot : Fin leftContext.sources.val.length) (rightSlot : Fin rightContext.sources.val.length)
    (key : Source) (leftRoot : key.2 = (leftContext.sources.val.get leftSlot).root)
    (rightRoot : key.2 = (rightContext.sources.val.get rightSlot).root)
    (leftComputed : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (parameters bundle stage)) world).run.1 = some key.1)
    (rightComputed : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (parameters bundle stage)) other).run.1 = some key.1)
    (left : NativeLookupCommonFirstCut.AtCut first key (parameters bundle stage))
    (right : NativeLookupCommonFirstCut.AtCut (ProgramFirstReadFiber.transport first other same) key (parameters bundle stage))
    (dummy : Digest) :
    OriginalGoldLinearContextCuts.source bundle stage leftContext world dummy (run program world).run.2 leftSlot =
      OriginalGoldLinearContextCuts.source bundle stage rightContext other dummy (run program other).run.2 rightSlot := by
  have leftFixed := OriginalGoldLinearContextCuts.source_at_cut program bundle stage leftContext world first leftSlot key leftRoot leftComputed left dummy
  have rightFixed := OriginalGoldLinearContextCuts.source_at_cut program bundle stage rightContext other
    (ProgramFirstReadFiber.transport first other same) rightSlot key rightRoot rightComputed right dummy
  rw [GoldContextCollision.context_run] at leftComputed rightComputed
  have leftDigest : key.1 = InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage)) :=
    (Option.some.inj leftComputed).symm
  have rightDigest : key.1 = InputIndexedOracle.sha512 other (GoldContextInput.bytes (parameters bundle stage)) :=
    (Option.some.inj rightComputed).symm
  rw [leftFixed,rightFixed]
  unfold OriginalGoldLinearContextCuts.source
  rw [←leftDigest,←rightDigest,←leftRoot,←rightRoot,ProgramFirstReadFiber.position,congrArg Prod.snd same]

end
end FormalProof4FHE.HasteBoots.OriginalGoldLinearContextFiber
