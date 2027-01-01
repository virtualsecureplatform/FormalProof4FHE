module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePortPair

@[expose] public section
/-! Combine checked visits and the recorded roots into a packed report. -/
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

variable (ok : PortPair cfg obj a w view u f g rot sw app profile recpt ts xs us ys)
    (root : header.x.1 = ctx.data a w pk)
    (repeated : header.y.1 = header.x.1.2.2)
    (order : Roster.order header true = List.ofFn rot.request.plan.layout.commit ∧
      Roster.order header false = List.ofFn sw.request.plan.layout.commit)
    (statement : header.represents pk claim) (bad : wrong claim)
    (bound : recpt.within) (clear : Audit.Clear w recpt.checkedDraws)
include ok root repeated order statement bad bound clear

/-- A pair of legs already tied to the two successful calls is enough to
build both readers and the packed certificate. -/
theorem PortPair.reviewed
    (one : CallLog.Leg obj a w cfg.small cfg.left header pk doc page (view u)
      (argumentsAt f.pcs (view f.beforePCS)) ts xs rot)
    (two : CallLog.Leg obj a w cfg.small cfg.right header pk doc' page (view f.stop)
      (argumentsAt g.pcs (view g.beforePCS)) us ys sw) :
    recpt.Reviewed cfg obj ctx a pk w := by
  obtain ⟨front,main⟩ := CallLog.addresses_of_trace
    (args := argumentsAt f.pcs (view f.beforePCS))
    ok.main.trace (fun _ mem => (ok.main.sized _ mem).fits)
  obtain ⟨back,key⟩ := CallLog.addresses_of_trace
    (args := argumentsAt g.pcs (view g.beforePCS))
    ok.key.trace (fun _ mem => (ok.key.sized _ mem).fits)
  let p : Game.ReaderPair α := ⟨ctx,fun _ => front,fun _ _ => back⟩
  let call := ok.pair header doc doc'
  have left : Side.Bounds call.left full := ok.size.1.bounds (b := true) (task := l) ok.first
  have right : Side.Bounds call.right full := ok.size.2.bounds (b := false) (task := r) ok.second
  have ran : (p.submit cfg obj a).Ran call rot.bytes sw.bytes := by
    refine ⟨?_,?_,main.returned ok.first,key.returned ok.second,left,right⟩
    · change ctx.rotation = header.x.1.2.1
      rw [root]
      rfl
    change ctx.switching = header.x.1.2.2.1
    rw [root]
    rfl
  have checked : call.Checked pk (shown full call []) claim page rot.bytes sw.bytes := by
    obtain ⟨_,origin,mid,seen,later⟩ := ok.positions
    have rotOk := ok.first.checked_with_roster main ok.main.segment origin seen
      (one.reading ok.first statement) order.1 full_limit left
    have swOk := ok.second.checked_with_roster key ok.key.segment mid later
      (two.reading ok.second statement) order.2 full_limit right
    refine ⟨ok.cursor.fit,ok.cursor.main,statement,repeated,?_,?_,?_⟩
    · change PublicRows.honest _ _ _ header.x
      rw [PublicRows.honest,root]
      exact ⟨rfl,rfl⟩
    · rw [ok.cursor.start] at rotOk
      exact rotOk
    have returned : call.left.finish = view f.stop := ok.first.closed (b := true) (task := l)
    rw [←returned] at swOk
    exact swOk
  have idx : recpt.Indexed obj call rot.bytes sw.bytes :=
    ⟨argumentsAt f.pcs (view f.beforePCS),argumentsAt g.pcs (view g.beforePCS),
      ok.receipt,ok.first.decoded,ok.second.decoded⟩
  exact idx.reviewed (p := p) (claim := claim) (stream := page) checked ran bad bound clear

end Caller
end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
