module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveColumns

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveDraw
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

open NativeTranscript (Transcript challengeBytes query requestInput utf8)
open WhirJointQueries (Nonce seedPhase afterNonce)
open WhirMultiProof (Quartic ext)
open NativeRootMessage (Digest)
open WhirHonestQueries (opening)

theorem queryValue (tr : Transcript) (label : Input) (len : ℕ) :
    Stable (fun w => (challengeBytes w tr label len).run.1) := by
  intro w
  filter_upwards [octets (requestInput tr label len) 0 len w] with v eq
  have same : query v (requestInput tr label len) len =
      query w (requestInput tr label len) len := by
    unfold NativeTranscript.query
    rw [eq]
  unfold requestInput at same
  simp only [challengeBytes,same]

theorem draws (tr : Transcript) (nonce : Nonce) (bits m : ℕ) :
    Stable (fun w => WhirHonestDraw.queries w tr nonce bits m) := by
  intro w
  have seed := queryValue tr (utf8 "WHIR PoW seed v1") 32
  have sampled := queryValue (afterNonce (seedPhase tr w).run.1 nonce)
    (utf8 "WHIR coset queries v1") (m*8)
  filter_upwards [seed w,sampled w] with v h g
  unfold seedPhase at g
  simp only [WhirHonestDraw.queries,seedPhase,WhirJointQueries.positions,h,g]

theorem opened {k : ℕ} (ctx : Digest) (round depth : ℕ) (data : ℕ → Fin (2^k) → Quartic)
    (js : List ℕ) : Stable (fun w => opening w ctx round depth data js) := by
  intro w
  filter_upwards [WhirNativeFractionObserveTree.proof (fun i => ext ctx round i)
    data depth js w] with v eq
  simp only [opening,eq]

theorem last (tr : Transcript) (p : WhirMainOpenings.Final) (ctx : Digest)
    (data : ℕ → Fin (2^3) → Quartic) :
    Stable (fun w => WhirHonestCompleteLast.generate w tr p ctx data) := by
  intro w
  have positions : Stable (fun v => WhirHonestCompleteLast.indices v tr p) :=
    (draws (WhirMainOpenings.commit p tr) p.nonce 12 39).map (fun q => q.unique)
  filter_upwards [positions w,opened ctx 3 12 data
    (WhirHonestCompleteLast.indices w tr p) w] with v eq path
  simp only [WhirHonestCompleteLast.generate,eq,path]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveDraw
