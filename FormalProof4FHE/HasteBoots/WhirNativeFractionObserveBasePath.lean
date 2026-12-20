module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveStage

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveBasePath
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

open NativeTranscript (Transcript)
open NativeRootMessage (Digest)
open WhirGroupSlots (Table Blocks grouped)
open WhirOpeningRows (Flat lanes)
open WhirMultiProof (plain Quartic)
open WhirHonestBase (opening)
open WhirHonestTree (proof)
open WhirProofRounds (Final commit)
open WhirJointQueries (Nonce seedPhase powInput)
open WhirHonestDraw (Valid)
open WhirMachinePrefixes (powPass)

theorem opened (ctx : Digest) (t : Table) (rows : Blocks) (mask : Flat) (js : List ℕ) :
    Stable (fun w => opening w ctx t rows mask js) := by
  have paths : Stable (fun w => fun j : Fin t.keys.length =>
      proof w (fun i => plain ctx i) (grouped t rows (t.keys.get j)) 15 js) :=
    vector fun _ => WhirNativeFractionObserveTree.proof _ _ _ _
  intro w
  filter_upwards [paths w,WhirNativeFractionObserveTree.proof (fun i => plain ctx i)
    (lanes mask) 15 js w] with v h hm
  unfold opening
  rw [h,hm]

theorem finalPath (tr : Transcript) (p : Final) (ctx : Digest)
    (data : ℕ → Fin (2^1) → Quartic) :
    Stable (fun w => WhirHonestFinal.generate w tr p ctx data) := by
  intro w
  have positions : Stable (fun v => WhirHonestFinal.indices v tr p) :=
    (WhirNativeFractionObserveDraw.draws (commit p tr) p.nonce 13 34).map (fun q => q.unique)
  filter_upwards [positions w,WhirNativeFractionObserveDraw.opened ctx 3 13 data
    (WhirHonestFinal.indices w tr p) w] with v eq path
  simp only [WhirHonestFinal.generate,eq,path]

theorem nonceValid (tr : Transcript) (n : Nonce) (g : ℕ) :
    Stable (fun w => Valid w tr n g) :=
  (WhirNativeFractionObserveDraw.queryValue tr (NativeTranscript.utf8 "WHIR PoW seed v1") 32).bind
    (g := fun s w => powPass (2^(24-g)) (block w (powInput s n) 0 64))
    (fun s => (stream (powInput s n) 0 64).map (powPass _))

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveBasePath
