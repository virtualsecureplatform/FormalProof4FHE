module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePortLegs

@[expose] public section
/-! Review the actual challenge visits after resolving address conflicts. -/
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

open Documents

variable (ok : PortPair cfg obj a w view u f g rot sw app profile recpt ts xs us ys)
    (root : header.x.1 = ctx.data a w pk)
    (repeated : header.y.1 = header.x.1.2.2)
    (order : Roster.order header true = List.ofFn rot.request.plan.layout.commit ∧
      Roster.order header false = List.ofFn sw.request.plan.layout.commit)
    (statement : header.represents pk claim) (bad : wrong claim)
    (bound : recpt.within) (clear : Audit.Clear w recpt.checkedDraws)
include ok root repeated order statement bad bound clear

/-- Resolve repeated addresses first. In the ordinary case only the actual
challenge visits and the circuit computations remain to be checked. -/
theorem PortPair.on_visits
    {p : Documents.Pair cfg (HayatePublicClaim.recorded pk header.x)}
    (checks : Delivered obj true header a w rot (view u)
        (argumentsAt f.pcs (view f.beforePCS)) xs →
      Delivered obj false header a w sw (view f.stop)
        (argumentsAt g.pcs (view g.beforePCS)) ys →
      (∀ n, Safe w n (effective xs ++ effective ys)) →
      (Computed true l a w rot xs p.front ∧ Computed false r a w sw ys p.back) ∧
      Draws.posts cfg.small cfg.left header a w (view u) ts xs p.front p.page ∧
      Draws.posts cfg.small cfg.right header a w (view f.stop) us ys p.back p.page) :
    recpt.Reviewed cfg obj ctx a pk w := by
  let call := ok.pair header p.front p.back
  obtain ⟨_,origin,mid,seen,later⟩ := ok.positions
  have idx : recpt.Indexed obj call rot.bytes sw.bytes :=
    ⟨argumentsAt f.pcs (view f.beforePCS),
      argumentsAt g.pcs (view g.beforePCS),ok.receipt,ok.first.decoded,ok.second.decoded⟩
  have one : Aliases.Bill true call.left rot.bytes :=
    Aliases.bill (b := true) (task := l) (d := p.front) ok.first cfg.small ok.size.1 ok.main origin seen
  have two : Aliases.Bill false call.right sw.bytes :=
    Aliases.bill (b := false) (task := r) (d := p.back) ok.second cfg.small ok.size.2 ok.key mid later
  rcases Aliases.recover idx one two root bound clear with
    ⟨_,cov,cov',_,record,free⟩ | conflict
  · have safe := ok.safe clear
    obtain ⟨first,second⟩ := (Feedback.secure safe).split
    have left := Aliases.coherent (b := true) (task := l) (d := p.front) (ts := ts) (xs := xs)
      ok.first cov record free
    have right := Aliases.coherent (b := false) (task := r) (d := p.back) (ts := us) (xs := ys)
      ok.second cov' record free
    have main := delivered (b := true) (task := l) ok.first cfg.small ok.size.1
      ok.main origin seen order.1 first left
    have key := delivered (b := false) (task := r) ok.second cfg.small ok.size.2
      ok.key mid later order.2 second right
    obtain ⟨⟨front,back⟩,posted,posted'⟩ := checks main key safe
    exact ok.reviewed root repeated order statement bad bound clear
      (front.leg main ok.main posted p.rotation) (back.leg key ok.key posted' p.switching)
  exact conflict

end Caller
end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
