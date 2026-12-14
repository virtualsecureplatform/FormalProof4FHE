module
public import FormalProof4FHE.HasteBoots.WhirSchedule

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNonceOffsets
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirForkExecution (Passed Check split returned sampled)
open WhirGateLoop (receipt)
open WhirGateWire (scalar_size)
open WhirJointQueries (Nonce afterNonce seedPhase)
open WhirSharedSumcheck (etaTag gammaTag State)
open WhirProofLoop (Stage Output roundProgram)
open WhirProofRounds (draw drawn Queries exchange afterPoint)
open WhirRowReplay (stride)
open WhirOodBinding (pointTag Edge)
open WhirSchedule (position)
open WhirShiftBytes (endEval)
open WhirGoldFour (K)
open WhirSharedMachine (history)
noncomputable section

def branch (n : Nonce) : Fin 4 :=
  if n.val < 251 then 0 else if n.val < 2^16 then 1 else if n.val < 2^32 then 2 else 3

def width (i : Fin 4) : ℕ := ![1,3,5,9] i

theorem encoded (n : Nonce) : (NativeUsizeMessage.encode n).length = width (branch n) := by
  unfold NativeUsizeMessage.encode branch
  split_ifs <;> rfl

def challengeSize (tag : Input) (n : ℕ) :=
  (17 + tag.length + 8) + (17 + tag.length + n)

theorem bytes (u : World) (tr : Transcript) (tag : Input) (n : ℕ) :
    (challengeBytes u tr tag n).run.1.2.input.length = tr.input.length + challengeSize tag n := by
  simp only [challengeBytes,ObservationReplay.run_bind,NativeTranscript.query,
    CanonicalTranscriptSampler.run_pure,WriterT.run_mk,absorb,List.length_append,
    TranscriptFrame.encode_length,TranscriptFrame.littleEndian_length,
    InputIndexedOracle.bytes,List.length_ofFn,challengeSize,Nat.add_assoc]

def queryEnd (l t : ℕ) (i : Fin 4) :=
  l + challengeSize (utf8 "WHIR PoW seed v1") 32 +
    (17 + (utf8 "WHIR PoW nonce v1").length + width i) +
    challengeSize (utf8 "WHIR coset queries v1") (t*8)

variable {w : World} {log : List Observation} {g b t : ℕ}

theorem query {tr : Transcript} {n : Nonce} {a : Queries}
    (ok : Passed w log (draw tr n g b t) a) :
    a.post.input.length = queryEnd tr.input.length t (branch n) := by
  obtain ⟨hs,_,_,_,hp⟩ := drawn ok
  rw [hp,bytes,afterNonce,hs,seedPhase,appendBytes,absorb]
  simp only [List.length_append,TranscriptFrame.encode_length,encoded,bytes,queryEnd]

variable (pr : Digest) (round : ℕ)
def next (k t l : ℕ) (i : Fin 4) :=
  queryEnd (endEval pr round (position pr round k l)) t i + stride pr gammaTag

variable {S R : Type} {q k d fuel : ℕ}

theorem advanced {edge : Edge S R q b k d t g}
    {s : State K} {pre : Input} {stage : Stage k} {out : Output k}
    {opening : List ℕ → Check Unit}
    (ok : Passed w log (roundProgram round fuel q edge s pre stage opening) out) :
    out.reply.post.length =
      next edge.profile round k t pre.length (branch stage.msg.nonce) := by
  obtain ⟨xs,hx,rest⟩ := split ok
  obtain ⟨rep,ex,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨z,hz,rest⟩ := split ex
  obtain ⟨a,ha,rest⟩ := split rest
  obtain ⟨gamma,hg,ret⟩ := split rest
  obtain rfl := returned ret
  have point := (receipt (sampled edge.profile fuel hz)).1
  have len := WhirSchedule.length edge.profile round hx
  change gamma.1.length = _
  rw [(receipt (sampled edge.profile fuel hg)).1,query ha]
  simp only [afterPoint,appendBytes,absorb,List.length_append,
    TranscriptFrame.encode_length,scalar_size,point,next,endEval,position,
    WhirProofRounds.key,len,List.length_ofFn]

variable {n m : ℕ} [NeZero k] (pub : WhirForkPath.Public n m k)

def initial :=
  WhirAuxWire.C pr (WhirForkPath.context pr pub WhirForkCache.fallback) +
    stride pr WhirAuxBatch.betaTag +
    ((17 + WhirInstanceFrame.label.length + 721) +
      (17 + WhirAuxMask.label.length + (64 + 33))) + stride pr etaTag

theorem start (step : S → OracleMachine.Command S R) (st : S)
    (q : ℕ) {a : WhirAuxFork.Parent} {p : WhirForkVerifier.Wire k} {o : WhirForkVerifier.Output k}
    (ok : Passed w (history step q st w).2 (WhirForkVerifier.verify pr pub a p fuel) o) :
    o.post.length = initial pr pub := by
  obtain ⟨h⟩ := WhirForkVerifier.replay pr pub a p step st q ok
  have valid := (WhirProofProgram.prepare_ok step st q w h.prepared).1
  have beta := (receipt h.path.third).1
  rw [WhirAuxWire.beta_length pr _ _ h.path] at beta
  rw [← h.post,(receipt h.path.fourth).1,List.length_append,beta,h.framed]
  simp only [WhirSharedPath.suffix,WhirSharedPath.bytes,WhirInstanceFrame.frame,WhirAuxMask.frame,
    WhirForkVerifier.inst,List.length_append,TranscriptFrame.encode_length,
    WhirInstanceFrame.payload_len valid,List.length_ofFn,scalar_size]
  rfl
end
end FormalProof4FHE.HasteBoots.WhirNonceOffsets
