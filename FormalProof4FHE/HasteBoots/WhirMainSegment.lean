module
public import FormalProof4FHE.HasteBoots.WhirMainReplay

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainSegment
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirMainFold (Edge)
open WhirProofLoop (execute advance challenges post Word Stage Output after)
open WhirPublicRounds (message)
open WhirGateLoop (receipt)
open WhirForkExecution (Passed Check next split returned sampled)
open WhirMainReplay (Layout states read prior)
open WhirSharedSumcheck (State alphaTag)
open WhirOodBinding (pointTag coverage)
open WhirSharedMachine (history)
open WhirMainExchange (ticket shifts)
open WhirProofRounds (key exchange)
open WhirTotalView (bad view)
open WhirVeilFirst (Trace)
open WhirAlphaPlan (width size reads)
open WhirRowReplay (stride)
open NativeRootMessage (Digest)
noncomputable section

def endAt (pr : Digest) (round : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, l => l
  | h+1, j, l => endAt pr round h (j+1) (l + width round j + stride pr alphaTag)

variable {S R : Type} {q b k d n g : ℕ} (step : S → OracleMachine.Command S R) (start : S)
    (c : Edge S R q b k d n g) (w : World) (round fuel : ℕ)

theorem length (pr : Digest) {log : List Observation} {j : ℕ}
    {checks : Fin k → WhirPublicRounds.Poly} {pre : Input} {sigma : K} {out : WhirProofLoop.Record k}
    (run : Passed w log (execute pr round fuel k checks j pre sigma) out) :
    (post k out pre).length = endAt pr round k j pre.length := by
  induction k generalizing pre j sigma with
  | zero => rfl
  | succ k ih =>
    rw [execute] at run
    obtain ⟨x,hx,rest⟩ := split (WhirProofProgram.ensured w run).2
    obtain ⟨xs,tail,ret⟩ := split rest
    obtain rfl := returned ret
    have len := (receipt (sampled _ _ hx)).1
    rw [List.length_append,size] at len
    simp only [post,Fin.cons_zero,Fin.tail_cons,endAt,ih tail,len]

def position (offset : ℕ) :=
  endAt c.profile round k 0 offset +
    (17 + (utf8 "WHIR round root v1").length + ((WhirGateWire.ordinal (round+1)).length + 64))

structure Wiring (pre : Input) (a : Layout c round) (slot : Fin c.r) : Prop where
  point : c.plan slot = ⟨pointTag,position c round a.offset⟩
  polys : c.msg = message
  readers : ∃ reader, c.states = WhirMainReplay.states c reader ∧
    c.read = (fun xs v => (reader xs v).pending) ∧
    ∀ xs : Input, pre <+: xs → reader xs = read c round a xs
  shift : ∀ xs : Input, pre <+: xs → ∀ i,
    c.shifts i xs = shifts c round slot (prior c round a) i xs

variable (s : State K) (pre : Input) (st : Stage k) (out : Output k) (word : Word b k)

def program : Check (Output k) :=
  next (execute c.profile round fuel k st.checks 0 pre s.sigma) fun recs =>
  next (exchange c.profile round fuel b n g st.msg (post k recs pre)) fun rep =>
    .pure (some ⟨recs,rep⟩)

def chosen := ticket c w round st.msg (after pre out) out.reply word (challenges out.trace)

structure Valid : Prop where
  passed : Passed w (history step q start w).2 (program c round fuel s pre st) out
  covered : coverage step start q c.dst c.pick n (chosen c w round pre st out word) w
  startAt : ∃ a slot, Wiring c round pre a slot ∧ a.offset = pre.length ∧
    a.init pre (view c.profile pre c.plan w) = (word,s)

theorem trace (good : w ∉ bad) (sz : s.size = 2^(d+k))
    (ok : Valid step start c w round fuel s pre st out word) :
    ∃ (tr : Transcript) (shift : Input), pre <+: tr.input ∧
      out.reply.post = out.reply.queries.post.input ++ shift ∧
      Trace step start c w (chosen c w round pre st out word) s (advance k st.checks out.trace s)
        out.reply.gamma tr out.reply.queries shift
          (view c.profile out.reply.queries.post.input c.plan w) := by
  obtain ⟨a,slot,wire,len,init⟩ := ok.startAt
  obtain ⟨recs,loop,rest⟩ := split ok.passed
  obtain ⟨rep,ex,ret⟩ := split rest
  obtain rfl := returned ret
  have lower := (reads c.profile round fuel loop).1
  have top : post k recs pre <+: key round st.msg (post k recs pre) := List.prefix_append _ _
  have pos : position c round a.offset = (key round st.msg (post k recs pre)).length := by
    simp only [key,List.length_append,TranscriptFrame.encode_length,List.length_ofFn,
      position,len,length w round fuel c.profile loop]
  have old := WhirMainReplay.earlier c round fuel a loop top good len init
  obtain ⟨reader,hs,hr,here⟩ := wire.readers
  obtain ⟨sums,draws⟩ := WhirMainReplay.block step start c round fuel reader a loop good len init sz
    hs wire.polys hr here
  have qs := lower.trans (top.trans (WhirBlockAccess.point_prefix round fuel ex))
  have req := wire.point
  rw [pos] at req
  obtain ⟨tr,shift,sub,postEq,run⟩ := WhirMainExchange.trace step start c w round fuel st.msg
    (post k recs pre) rep word (challenges recs) good
    ⟨ex,ok.covered,draws,sums,slot,prior c round a,req,wire.shift _ qs,old⟩
  exact ⟨tr,shift,lower.trans sub,postEq,run⟩

end
end FormalProof4FHE.HasteBoots.WhirMainSegment
