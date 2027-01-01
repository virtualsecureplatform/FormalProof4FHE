module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceBalancedPair

@[expose] public section
/-! Extract feedback, visit receipts and affordability from the two port returns. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

namespace Caller
open HayateRustCalls (Value)
open HayateDesign (Setup)
open HayateLocations (Version)
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open Notice.Headers (Session)
open Wire (Bytes)
open HayatePayload (Stream)
open HayateRustTokens (Token)
open ByteOracle.Xof.Deferred.Packed
open ByteOracle.Xof.Deferred.Packed.Adaptive
open Submission (full full_limit)
open HayateCallList (effective)
open HayateFlow (Cursor)
open Range (current idBytes entry entire)
open HayateRustPairs (Safe)
open Accounting (spent)
open Caller.Messages (Recorded CapturedAt beginKey Buffer)

variable {α S : Type} {k : ℕ} {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k}
    {a : Setup} {w : World} {pk : HayateStatementWords.Key} {cfg : Suite l r}
    {ctx : Contexts} {claim : Circuit.Statement k} {obj : Setup → Bool → Value α}
    {view : S → Cursor} {u : S} {f g : Span α S} {rot : Opening l.r} {sw : Opening r.r}
    {ts us : List Token} {xs ys : List Bytes} {app : Bytes} {profile : Digest}
    {header : Session cfg.version k} {recpt : CallLog α} {page : Stream}
    {doc : l.P} {doc' : r.P}

/-- The two PCS responses and the ordinary steps that precede them.
The spans may be recovered directly from the replies on the instrumented run. -/
structure PortPair (cfg : Suite l r) (obj : Setup → Bool → Value α) (a : Setup)
    (w : World) (view : S → Cursor) (u : S) (f g : Span α S)
    (rot : Opening l.r) (sw : Opening r.r) (app : Bytes) (profile : Digest)
    (recpt : CallLog α) (ts : List Token) (xs : List Bytes)
    (us : List Token) (ys : List Bytes) : Prop where
  first : rot.Verified obj a w view true cfg.version k f
  second : sw.Verified obj a w view false cfg.version k g
  size : rot.Sized a w ∧ sw.Sized a w
  cursor : Began (view u) app profile
  receipt : recpt = CallLog.pair (argumentsAt f.pcs (view f.beforePCS))
    (argumentsAt g.pcs (view g.beforePCS)) xs ys
  main : Logged.Sent w (view u) ts (view f.beforePCS) xs
  key : Logged.Sent w (view f.stop) us (view g.beforePCS) ys

variable (ok : PortPair cfg obj a w view u f g rot sw app profile recpt ts xs us ys)

def PortPair.pair (header : Session cfg.version k) (doc : l.P) (doc' : r.P) : Pair cfg a w :=
  ⟨header,app,profile,ok.first.execution (b := true) (task := l) doc ts xs,
    ok.second.execution (b := false) (task := r) doc' us ys⟩

include ok

theorem PortPair.positions :
    ∃ log : HayateConsistency.Log Bytes, current idBytes log (view u) ∧
      current idBytes log (view f.stop) ∧ CircuitFlow.Logged idBytes log w xs ∧
      CircuitFlow.Logged idBytes log w ys := by
  let seed := (NativeBatch.Path.forkKey rot.request.stages rot.request.parent).input
  let done := ok.first.process.choose.finishKey rot.result.state
  let log := entire w (xs ++ seed :: done :: ys)
  have origin : current idBytes log (view u) := by
    rw [ok.cursor.start]
    exact ⟨rfl,[],CircuitFlow.Regular.start _ _ ok.cursor.fit ok.cursor.main⟩
  have seen : CircuitFlow.Logged idBytes log w xs :=
    fun _ mem _ => entry (List.mem_append_left _ mem)
  have later : CircuitFlow.Logged idBytes log w ys :=
    fun _ mem _ => entry (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)))
  exact ⟨log,origin,Messages.across ok.first ok.size.1 ok.main origin seen
    (entry (List.mem_append_right _ List.mem_cons_self))
    (entry (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))),seen,later⟩

theorem PortPair.affordable (clear : ¬Capped.early w recpt) :
    Capped.Known w 0 ts ∧ Capped.Known w (spent ts) us := by
  obtain ⟨_,origin,mid,seen,later⟩ := ok.positions
  unfold Capped.early at clear
  have safe := not_not.mp clear
  rw [ok.receipt,Capped.listed_pair] at safe
  exact Capped.known_pair ok.main ok.key origin mid seen later safe

theorem PortPair.safe (clear : Audit.Clear w recpt.checkedDraws) :
    ∀ n, Safe w n (effective xs ++ effective ys) := by
  obtain ⟨_,origin,mid,seen,later⟩ := ok.positions
  intro n
  apply clear.safe
  rw [ok.receipt,CallLog.pair_draws]
  intro x mem
  rcases List.mem_append.mp mem with front | back
  · obtain ⟨i,h,e⟩ := ok.main.covered origin seen x front
    exact ⟨i,List.mem_append_left _ h,e⟩
  obtain ⟨i,h,e⟩ := ok.key.covered mid later x back
  exact ⟨i,List.mem_append_right _ h,e⟩

theorem PortPair.recordings (clear : Audit.Clear w recpt.checkedDraws) :
    Recorded w ts (effective xs) ∧ Recorded w us (effective ys) := by
  obtain ⟨_,origin,mid,seen,later⟩ := ok.positions
  obtain ⟨left,right⟩ := (Feedback.secure (ok.safe clear)).split
  exact ⟨⟨ok.main.ordinary,_,_,Feedback.replay ok.main origin seen left⟩,
    ⟨ok.key.ordinary,_,_,Feedback.replay ok.key mid later right⟩⟩

theorem PortPair.captured (front : l.P) :
    CapturedAt w (view u) ts ((Buffer.top []).samples ts) ∧
    CapturedAt w (view f.stop) us ((beginKey rot ts).samples us) := by
  obtain ⟨_,origin,mid,seen,later⟩ := ok.positions
  obtain ⟨first,passed⟩ := Messages.collected ok.main origin seen (.start ok.cursor)
  have next := Messages.continued (b := true) (task := l) ok.first ok.size.1 front ok.main origin seen passed
  exact ⟨first,(Messages.collected ok.key mid later next).1⟩

end Caller
end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
