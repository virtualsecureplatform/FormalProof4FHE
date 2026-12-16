module
public import FormalProof4FHE.HasteBoots.WhirHonestScalarReplay
public import FormalProof4FHE.HasteBoots.WhirMainSegment

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestScalarSegment
open InputIndexedOracle NativeTranscript
open WhirGoldFour (K)
open WhirMainFold (Edge)
open WhirProofLoop (execute advance challenges post Word Stage Output Record Inputs)
open WhirPublicRounds (Poly Replay)
open WhirForkExecution (Passed split returned)
open WhirSharedSumcheck (State)
open WhirSharedMachine (history)
open WhirTotalView (bad)
open WhirOodBinding (Config Root)
open WhirPriorScalars (View)
open WhirAgreement (Cube)
open WhirHonestScalarLoop (Loop Block)
noncomputable section

variable {S R : Type} {q b k d n g : ℕ} (step : S → OracleMachine.Command S R) (start : S)
    (c : Edge S R q b k d n g) (w : World) (round fuel : ℕ)

theorem block (s : State K) (pre : Input) (st : Stage k) (out : Output k) (word : Word b k)
    (head : pre.head? = some 0) (good : w ∉ bad) (sz : s.size = 2^(d+k))
    (ok : WhirMainSegment.Valid step start c w round fuel s pre st out word) :
    Block c.profile (WhirProbeBack.reader q c).toReader w (history step q start w).2
      (c.src word) c.w word (challenges out.trace) s (advance k st.checks out.trace s) := by
  obtain ⟨a,slot,wire,len,init⟩ := ok.startAt
  obtain ⟨recs,loop,rest⟩ := split ok.passed
  obtain ⟨rep,ex,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨reader,hs,hr,here⟩ := wire.readers
  exact WhirHonestScalarReplay.block step start c round fuel reader a head loop good len init sz hs hr here

variable (cfg : Config b k d n g) (log : List Observation)

def terminalReader : WhirMainInner.Reader b :=
  ⟨cfg.r,cfg.plan,cfg.read,cfg.states,cfg.msg⟩

theorem convertLoop (reader : Input → View cfg.r → Replay b (d+k))
    (hs : cfg.states = WhirPublicRounds.states cfg reader)
    (hr : cfg.read = fun key v => (reader key v).pending)
    (src : Root (d+k)) (h : ℕ) (f : Cube h → Fin (2^b) → K) (α : Fin h → K)
    (past : List K) (pre : Input) (s : State K) (last : Input) (e : State K)
    (run : WhirPublicRounds.Loop cfg reader w log round src h f α past pre s last e) :
    Loop cfg.profile (terminalReader cfg) w log round src h f α past pre s last e := by
  induction h generalizing past pre s with
  | zero => exact run
  | succ h ih =>
    rw [WhirPublicRounds.Loop] at run
    obtain ⟨p,post,v,ready,read,check,got,tail⟩ := run
    rw [Loop]
    refine ⟨p,post,v,ready,?_,?_,check,got,ih _ _ _ _ _ tail⟩
    · simp only [terminalReader,hr,read]
    · intro i
      simp only [terminalReader,hs,WhirPublicRounds.states,read]

theorem terminal {word : Word b k} {msg : Fin k → Poly} {out : Record k}
    {pre : Input} {s : State K} (head : pre.head? = some 0) (size : s.size = 2^(d+k))
    (ok : Passed w log (execute cfg.profile round fuel k msg 0 pre s.sigma) out)
    (inputs : Inputs round cfg w word msg out pre s) :
    Block cfg.profile (terminalReader cfg) w log (cfg.src word) cfg.w word (challenges out)
      s (advance k msg out s) := by
  obtain ⟨reader,hs,_,hr,h⟩ := inputs
  exact ⟨round,pre,post k out pre,head,size,convertLoop w round cfg log reader hs hr _ _ _ _ _ _ _ _ _
    (WhirProofLoop.loop round fuel cfg reader w log (cfg.src word) msg out _ [] pre s ok h)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestScalarSegment
