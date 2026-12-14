module
public import FormalProof4FHE.HasteBoots.WhirNonceSchedule

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNonceLocator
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

open WhirNonceOffsets (branch challengeSize advanced)

def classify (x : Byte) : Fin 4 :=
  if x.val < 251 then 0 else if x.val = 251 then 1 else if x.val = 252 then 2 else 3

theorem tag (n : Nonce) (a z : Input) :
    classify (((a ++ NativeUsizeMessage.encode n) ++ z)[a.length]?.getD 0) = branch n := by
  rw [List.append_assoc,List.getElem?_append_right (le_refl _),Nat.sub_self]
  unfold NativeUsizeMessage.encode branch
  split_ifs with h
  · change classify ⟨n.val,_⟩ = 0
    exact ite_eq_left h
  all_goals rfl

def header := 17 + (utf8 "WHIR PoW nonce v1").length

theorem marker (s : WhirJointQueries.Seed) (n : Nonce) (key : Input)
    (h : (afterNonce s n).input <+: key) :
    classify (key[s.2.input.length + header]?.getD 0) = branch n := by
  obtain ⟨z,rfl⟩ := h
  let a : Input := s.2.input ++ (1 :: (TranscriptFrame.sized (utf8 "WHIR PoW nonce v1") ++
    TranscriptFrame.littleEndian 8 (NativeUsizeMessage.encode n).length))
  have eq : (afterNonce s n).input = a ++ NativeUsizeMessage.encode n := by
    simp only [afterNonce,appendBytes,absorb,TranscriptFrame.encode,TranscriptFrame.sized,
      a,List.append_assoc,List.cons_append]
    rfl
  have len : a.length = s.2.input.length + header := by
    simp only [a,List.length_append,List.length_cons,TranscriptFrame.sized,
      TranscriptFrame.littleEndian_length,header]
    omega
  rw [eq,← len,tag]

structure Locator (N : ℕ) where
  offset : Fin N → ℕ
  locate : Input → Fin N

variable {N : ℕ} (z : Locator N)

def Correct (pre : Input) :=
  ∃ i, z.offset i = pre.length ∧ ∀ key : Input, pre <+: key → z.locate key = i

def constant (l : ℕ) : Locator 1 := ⟨fun _ => l,fun _ => 0⟩

theorem beginAt {l : ℕ} {pre : Input} (h : pre.length = l) : Correct (constant l) pre :=
  ⟨0,h.symm,fun _ _ => rfl⟩

def index (pr : Digest) (round k l : ℕ) :=
  endEval pr round (position pr round k l) + challengeSize (utf8 "WHIR PoW seed v1") 32 + header

def grow (pr : Digest) (round k t : ℕ) : Locator (N*4) where
  offset i := WhirNonceOffsets.next pr round k t (z.offset (finProdFinEquiv.symm i).1)
    (finProdFinEquiv.symm i).2
  locate key := finProdFinEquiv (z.locate key,
    classify (key[index pr round k (z.offset (z.locate key))]?.getD 0))

variable {S R : Type} {q k d fuel b t g : ℕ} {w : World} {log : List Observation}

theorem advance (round : ℕ) {edge : Edge S R q b k d t g}
    {s : State K} {pre : Input} {stage : Stage k} {out : Output k}
    {opening : List ℕ → Check Unit}
    (ok : Passed w log (roundProgram round fuel q edge s pre stage opening) out)
    (h : Correct z pre) : Correct (grow z edge.profile round k t) out.reply.post := by
  obtain ⟨i,len,select⟩ := h
  refine ⟨finProdFinEquiv (i,branch stage.msg.nonce),?_,?_⟩
  · simp only [grow,Equiv.symm_apply_apply,len,advanced round ok]
  obtain ⟨xs,hx,rest⟩ := split ok
  obtain ⟨rep,ex,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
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

end
end FormalProof4FHE.HasteBoots.WhirNonceLocator
