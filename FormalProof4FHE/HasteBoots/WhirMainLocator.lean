module
public import FormalProof4FHE.HasteBoots.WhirMainTickets
public import FormalProof4FHE.HasteBoots.WhirMainChecks

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainLocator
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
open WhirOodBinding (pointTag)
open WhirSchedule (position)
open WhirShiftBytes (endEval)
open WhirGoldFour (K)
open WhirSharedMachine (history)
noncomputable section

open WhirNonceOffsets (branch challengeSize query)

open WhirMainFold (Edge)
open WhirMainSegment (program)
open WhirNonceLocator (Locator Correct grow header index marker constant)
open WhirVeilWire (Proof message count cap codec label)
open WhirVeilOffsets (width tailEnd suffix)
open WhirStageReader (Spec Message)
open WhirMultiProof (Quartic)
open WhirGamma (firstTag secondTag)
open WhirStageWire (size frame_length)

variable {N : ℕ} (z : Locator N)
    {S R : Type} {q k d fuel b t g : ℕ} {w : World} {log : List Observation}

theorem advance (round : ℕ) {edge : Edge S R q b k d t g}
    {s : State K} {pre : Input} {stage : Stage k} {out : Output k}
    (ok : Passed w log (program edge round fuel s pre stage) out)
    (h : Correct z pre) :
    Correct (grow z edge.profile round k t) out.reply.post ∧
    out.reply.queries.post.input <+: out.reply.post ∧
    out.reply.post.length = out.reply.queries.post.input.length + stride edge.profile gammaTag := by
  obtain ⟨i,len,select⟩ := h
  obtain ⟨xs,hx,rest⟩ := split ok
  obtain ⟨rep,ex,ret⟩ := split rest
  obtain rfl := returned ret
  have sub := (WhirAlphaPlan.reads edge.profile round fuel hx).1.trans
    ((List.prefix_append _ _).trans (WhirBlockAccess.point_prefix round fuel ex))
  obtain ⟨pt,hz,rest⟩ := split ex
  obtain ⟨a,ha,rest⟩ := split rest
  obtain ⟨gamma,hg,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨hs,_,_,_,hp⟩ := drawn ha
  have point := (receipt (sampled edge.profile fuel hz)).1
  have size := WhirSchedule.length edge.profile round hx
  have gt := receipt (sampled edge.profile fuel hg)
  refine ⟨⟨finProdFinEquiv (i,branch stage.msg.nonce),?_,?_⟩,gt.2,gt.1⟩
  · change _ = gamma.1.length
    rw [gt.1,query ha]
    simp only [grow,Equiv.symm_apply_apply,len,afterPoint,appendBytes,absorb,List.length_append,
      TranscriptFrame.encode_length,scalar_size,point,WhirNonceOffsets.next,endEval,position,
      WhirProofRounds.key,size,List.length_ofFn]
  have pos : index edge.profile round k pre.length = a.seed.2.input.length + header := by
    rw [hs,seedPhase,WhirNonceOffsets.bytes]
    simp only [afterPoint,appendBytes,absorb,List.length_append,
      TranscriptFrame.encode_length,scalar_size,point,index,endEval,position,
      WhirProofRounds.key,size,List.length_ofFn]
  intro key ext
  have qsub := (receipt (sampled edge.profile fuel hg)).2.trans ext
  have old := select key (sub.trans qsub)
  rw [hp] at qsub
  have mark := marker a.seed stage.msg.nonce key ((WhirBlockAccess.bytes _ _ _ _).trans qsub)
  simp only [grow,old,len,pos,mark]

variable (pr : Digest) {p r : ℕ} (spec : Spec p r)

def initial := constant (tailEnd pr spec + stride pr firstTag + stride pr secondTag)

theorem start (msg : Message spec)
    (run : WhirStageAudit.Draws pr fuel spec msg w log)
    {otp : Quartic} {tail : Fin 228 → Quartic} (bytes : msg.suffix = suffix otp tail) :
    Correct (initial pr spec) msg.out.second.1 := by
  have len := (WhirVeilOffsets.earlier pr spec msg run bytes).1
  obtain ⟨_,_,_,a,b⟩ := WhirStageExecution.receipts pr fuel _ _ _ _ _ run.1
  apply WhirNonceLocator.beginAt
  rw [(receipt b).1,(receipt a).1]
  rw [WhirVeilOffsets.past] at len
  rw [len]

def number (key : Input) : Fin 213 := ⟨count key,Nat.lt_succ_of_le (cap key)⟩

/-- The query suffix determines the number of distinct cells. The
location of the next round can be read before any of its challenges. -/
def afterBatch : Locator (N*213) where
  offset i := z.offset (finProdFinEquiv.symm i).1 + width (finProdFinEquiv.symm i).2 +
    stride pr WhirVeilBatch.tag
  locate xs :=
    let i := z.locate xs
    finProdFinEquiv (i,number (xs.take (z.offset i - stride pr gammaTag)))

theorem batch {key before after : Input} {y : Proof key} {quot : Fin 227 → Quartic} {x : K}
    (prior : Correct z before)
    (sub : key <+: before) (len : before.length = key.length + stride pr gammaTag)
    (done : WhirGamma.completed pr WhirVeilBatch.tag (before ++ message key y quot) after x
      (WhirSharedMachine.shared w) log) :
    Correct (afterBatch z pr) after := by
  obtain ⟨i,sz,select⟩ := prior
  obtain ⟨total,posted⟩ := receipt done
  refine ⟨finProdFinEquiv (i,number key),?_,?_⟩
  · rw [total,List.length_append,message,frame_length (codec key) label (y,quot)]
    simp only [afterBatch,Equiv.symm_apply_apply,sz]
    rfl
  intro xs ext
  have inside := (List.prefix_append before _).trans (posted.trans ext)
  have take := List.prefix_iff_eq_take.mp (sub.trans inside)
  simp only [afterBatch,select xs inside,sz,len,Nat.add_sub_cancel,← take]

end
end FormalProof4FHE.HasteBoots.WhirMainLocator
