module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveScalar
public import FormalProof4FHE.HasteBoots.WhirScalarRoots

@[expose] public section
/-! Recover the adaptive choice at the first exposure of a fresh scalar key.
The cache targets may depend on that choice as well as the transcript. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestScalarCut
open OracleProgram (Program)
open OracleProgramMachine (step)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path)
open WhirPreludeCases (tape)
open WhirRowSearch (streamKey)
open WhirSharedMachine (seen first first_observation)
open WhirMerkleCache (keys cut)
open WhirScalarRoots (Reads price)
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open NativeRootMessage (Digest)
open WhirMultiProof (Cache Safe targets extWord)
open WhirMerkleCache (cache)
open WhirProbeCache (Matches)
open WhirSharedMachine (history shared)
open WhirCacheAgreement (oldAt risk)
open WhirGamma (completed)
open scoped Classical
noncomputable section


variable {X Y A : Type} (p : Program X) (f : X → Program Y)

private theorem log_eq (j : ℕ) (u : World) :
    (history step j (OracleProgram.bind p f) u).2 =
      (path p u ++ path (f (answer p u)) u).take j := by
  have concat : path (OracleProgram.bind p f) u = path p u ++ path (f (answer p u)) u := by
    unfold path answer
    rw [OracleProgram.run_bind,ObservationReplay.run_bind]
  rw [← concat,history,OracleProgramMachine.take_run,
    (WhirPrefixCongruence.prefix_data _ _ _).1]
  rfl

theorem recovered (j : ℕ) (u : World) (key : Input)
    (fresh : key ∉ keys (path p u))
    (hit : first step (history step j (OracleProgram.bind p f) u) = some key) :
    answer p (tape (history step j (OracleProgram.bind p f) u).2) = answer p u := by
  let joint := OracleProgram.bind p f
  have le : (path p u).length ≤ j := by
    by_contra! lt
    have h := WhirLiftFreeze.observed step joint (path p u).length u ⟨j,lt⟩ key hit
    unfold joint seen at h
    rw [log_eq,List.take_left] at h
    exact fresh ((WhirMerkleCache.mem_keys _ _).mpr h)
  have sub : (path p u).Sublist (history step j joint u).2 := by
    unfold joint
    rw [log_eq]
    have h := List.take_sublist (path p u).length ((path p u ++ path (f (answer p u)) u).take j)
    rwa [List.take_take,min_eq_left le,List.take_left] at h
  have tr := WhirPreludeCases.truthful ((OracleProgram.run_replay
    (OracleMachine.take step j joint)).truthful (shared u))
  exact (congrArg Prod.fst ((OracleProgram.run_replay p).replay (shared u)
    (shared (tape (history step j joint u).2)) (fun _ h => tr _ (sub.subset h))))

variable (q : ℕ) (pr : Digest) (tag : Input)

theorem atCut (pre : Input) (u : World)
    (fresh : streamKey pr tag pre ∉ keys (path p u))
    (observed : seen step (streamKey pr tag pre) q (OracleProgram.bind p f) u = true) :
    let joint := OracleProgram.bind p f
    ∃ i : Fin q, WhirRowReplay.select pr tag step (history step i joint u) = pre ∧
      answer p (tape (history step i joint u).2) = answer p u ∧
      oldAt step joint q pr tag pre u = cache step joint i u := by
  intro joint
  let x := streamKey pr tag pre
  let stop := fun (_ : ℕ) h => first (@step Y) h = some x
  let i := cut step joint stop q u
  obtain ⟨j,hit⟩ := first_observation step _ q joint u observed
  obtain ⟨lt,found⟩ := WhirCacheAgreement.cut_hit step joint q stop u j hit
  change first step (history step i joint u) = some x at found
  refine ⟨⟨i,lt⟩,?_,recovered p f i u x fresh found,rfl⟩
  change WhirRowReplay.select pr tag step (history step i joint u) = pre
  rw [WhirRowReplay.select,found,Option.getD_some]
  exact Function.leftInverse_invFun (WhirRowSearch.injective pr tag) pre

end
end FormalProof4FHE.HasteBoots.WhirHonestScalarCut
