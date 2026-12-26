module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObservePaths

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveChain
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGroupSlots (Table)
open WhirBatchBridge (Data)
open WhirSharedPath (Instance initialState)
open WhirHonestSource (Rows)
open WhirHonestInitial (mixed)
open WhirHonestShift (claimed table)
open WhirHonestStage (Result generate)
open WhirOodBinding (Edge Auxiliary put)
open WhirProofLoop (Proof shift responseAt startResponse challenges)
open WhirContinuation (endInput)
open WhirJointQueries (Nonce)
open WhirMultiProof (ext)
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

open WhirHonestChain (Setup path1 path2 path3 state1 state2 state3 row1 row2 row3)
variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (c : Setup)
    (x : Result 2) (y z : Result 3)

open WhirNativeFractionObservePaths (body firstState secondState thirdState)
open WhirNativeFractionObserveStage (stage option execute)
open WhirHonestChain (first second third last root3 tree Nonces)
open WhirNativeFractionObserveTree (root)

theorem one (n : Nonce) : Stable (fun w => first aux w c n) :=
  stage aux.first _ _ _ _ _ (fun w => tree w c aux.second 1) n (fun _ => root _ _ _)

theorem two (n : Nonce) : Stable (fun w => second aux w c x n) :=
  (firstState aux c x).bind (g := fun s w =>
    WhirHonestStage.generate aux.second w 1 c.fuel s (row1 c x)
      x.out.reply.post (tree w c aux.third 2) n)
      (fun s => stage aux.second _ _ s _ _ (fun w => tree w c aux.third 2) n
        (fun _ => root _ _ _))

theorem three (n : Nonce) : Stable (fun w => third aux w c x y n) :=
  (secondState aux c x y).bind (g := fun s w =>
    WhirHonestStage.generate aux.third w 2 c.fuel s (row2 c x y)
      y.out.reply.post (root3 aux w c) n)
      (fun s => stage aux.third _ _ s _ _ (fun w => root3 aux w c) n
        (fun _ => root _ _ _))

theorem lastRound : Stable (fun w => last aux w c x y z) :=
  (thirdState aux c x y z).bind (g := fun s w => WhirHonestExecute.generate w
    aux.last.profile 3 c.fuel 1 (put s (row3 c x y z)) 0 z.out.reply.post)
      (fun _ => execute _ _ _ _ _ _ _)

theorem complete (ns : Nonces) : Stable (fun w => WhirHonestChain.build aux w c ns) := by
  unfold WhirHonestChain.build
  apply option (one aux c ns.one)
  intro a
  apply option (two aux c a ns.two)
  intro b
  apply option (three aux c a b ns.three)
  intro d
  apply option (lastRound aux c a b d)
  intro out w
  have valid : Stable (fun v => WhirHonestChain.Valid aux v c a b d out ns.final) :=
    WhirNativeFractionObserveBasePath.nonceValid _ _ _
  filter_upwards [body aux c a b d out ns.final w,valid w] with _ payload test
  simp only [payload,test]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveChain
