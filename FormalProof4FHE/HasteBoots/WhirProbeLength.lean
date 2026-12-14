module
public import FormalProof4FHE.HasteBoots.WhirMainRaw

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirProbeLength
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirStageWire (concat size ext frame vec)
open WhirStageReader (Spec)
open WhirMainStages (tailCodec tailTag)
open WhirMainConfigured (loc0 loc1 loc2 loc3)
open WhirNonceLocator (Locator grow Correct)
open WhirJointQueries (Seed Nonce queryInput)
open WhirForkExecution (Passed split returned)
open WhirProofLoop (Stage Output)
open WhirSharedSumcheck (State)
open WhirGoldFour (K)
open WhirMainSegment (program)
noncomputable section

variable {p r N b k d t q g : ℕ} {S R : Type}
    (pr : Digest) (spec : Spec p r)

theorem scalarLength (n : ℕ) (xs : Fin n → WhirStageWire.ext.Val) :
    (concat (fun _ : Fin n => ext) xs).length = n * 33 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [concat,List.ofFn_succ,List.flatten_cons,List.length_append]
    change (WhirGateWire.scalar (xs 0)).length +
      (concat (fun _ : Fin n => ext) (Fin.tail xs)).length = _
    rw [WhirGateWire.scalar_size (xs 0),ih (Fin.tail xs),Nat.succ_mul,add_comm]

theorem tail : 728 < size tailCodec tailTag := by
  simp only [size,frame,TranscriptFrame.encode_length,tailCodec,vec,List.length_append,scalarLength]
  change 728 < 17 + _ + (_ + 228 * 33)
  omega

def Long (z : Locator N) := ∀ i, 728 < z.offset i

theorem finish (round k j l : ℕ) : l ≤ WhirSchedule.finish pr round k j l := by
  induction k generalizing j l with
  | zero => exact le_rfl
  | succ k ih =>
    rw [WhirSchedule.finish]
    exact le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) (ih _ _)

theorem extend {z : Locator N} (ok : Long z) (round k n : ℕ) :
    Long (grow z pr round k n) := by
  intro i
  let j := (finProdFinEquiv.symm i).1
  have lo := (ok j).trans_le (finish pr round k 0 (z.offset j))
  simp only [grow,WhirNonceOffsets.next,WhirNonceOffsets.queryEnd,WhirShiftBytes.endEval,
    WhirSchedule.position]
  unfold j at lo
  omega

theorem initial : Long (loc0 pr spec) := by
  intro i
  have h := tail
  simp only [loc0,WhirMainLocator.initial,WhirNonceLocator.constant,WhirVeilOffsets.tailEnd]
  omega

theorem second : Long (loc1 pr spec) := by
  intro i
  have h := extend pr (initial pr spec) 0 1 106 (finProdFinEquiv.symm i).1
  simp only [loc1,WhirMainLocator.afterBatch]
  omega

theorem third : Long (loc2 pr spec) := extend pr (second pr spec) 1 4 106
theorem last : Long (loc3 pr spec) := extend pr (third pr spec) 2 4 59

theorem query (s : Seed) (n : Nonce) (t : ℕ) (h : 728 < s.2.input.length) :
    728 < (queryInput s n t).length := by
  simp only [queryInput,requestInput,WhirJointQueries.afterNonce,appendBytes,absorb,List.length_append]
  omega

theorem round {z : Locator N} {u : World} {log : List Observation}
    {c : WhirMainFold.Edge S R q b k d t g} {round fuel : ℕ} {s : State K}
    {pre : Input} {st : Stage k} {out : Output k}
    (long : Long z) (loc : Correct z pre) (good : u ∉ WhirTotalView.bad)
    (run : Passed u log (program c round fuel s pre st) out) :
    728 < (queryInput out.reply.queries.seed st.msg.nonce t).length := by
  obtain ⟨i,len,_⟩ := loc
  obtain ⟨xs,hx,rest⟩ := split run
  obtain ⟨rep,ex,ret⟩ := split rest
  obtain rfl := returned ret
  have sub := (WhirAlphaPlan.reads c.profile round fuel hx).1.trans
    ((List.prefix_append _ _).trans (WhirTicketReplay.details c.profile round ex good).1)
  apply query
  exact (long i).trans_le (len.le.trans sub.length_le)

theorem final (u : World) (tr : Transcript) (f : WhirMainOpenings.Final) :
    728 < (queryInput (WhirJointQueries.seedPhase (WhirMainOpenings.commit f tr) u).run.1
      f.nonce 39).length := by
  apply query
  rw [WhirJointQueries.seedPhase,WhirNonceOffsets.bytes]
  simp only [WhirMainOpenings.commit,appendBytes,absorb,List.length_append,
    TranscriptFrame.encode_length,WhirMultiProof.array_len _ WhirGateWire.scalar_size]
  omega

end
end FormalProof4FHE.HasteBoots.WhirProbeLength
