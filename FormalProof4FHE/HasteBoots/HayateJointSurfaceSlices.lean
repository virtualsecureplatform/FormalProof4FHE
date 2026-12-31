module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceUnique

@[expose] public section
/-! Specialize address bounds to successful Rust byte slices. One sized return of the foreign method suffices, since its registered inputs force the same complete opening. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls
open HayateRustRun (Run Effects)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface submitted)
open HayateRustRoles (singleGate keySlot mainSlot)
open HayateRustVerifiers (packet setup comparisons gates)
open HayateDesign (Setup)
open HayateLocations (Version)
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open Values (item elements)
open Notice.Headers (Session)
open HayateParentBytes (initialCount carryCount)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

variable {α S : Type} {v : Version} {k : ℕ} {i : Entry} {s : Surface} {b : Bool}
    {m : Model α} {fx : Effects α S} {c : Call α} {e : Trace α S} {u z : S}
    {h : Session v k} {a : Setup} {w : World} {pk : HayateStatementWords.Key}
open Wire (Bytes)
open HayatePayload (Stream)
open HayateRustTokens (Token)
open TranscriptFrame (lengthLimit)
open ByteOracle.Xof.Deferred.Packed (Suite Pair)
open ByteOracle.Xof.Deferred.Packed.Adaptive
variable {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k} {cfg : Suite l r}
    {L : ℕ} {D E : Type} {ctx : Contexts} {claim : Circuit.Statement k}
    {obj : Setup → Bool → Value α} {out : Emission α S} {view : S → HayateFlow.Cursor}
    {rot : Opening l.r} {sw : Opening r.r} {ts us : List Token} {xs ys : List Bytes}
    {header : Session cfg.version k} {doc : l.P} {doc' : r.P} {page : Stream}
variable {p : Drivers L α D E} {app : Bytes} {profile : Digest}
open HayateRustCausal (Language Causal)
open Observations (Action Answer Captured closing)
open HayateFlow (Cursor)
variable {q : Application α k} {vm : Machine α S} {y : Cursor} {log : Observations.Record α}
open Submission (full full_limit)
open Notice (RoleReader)
variable {n : ℕ} {f : Span α S} {o : Opening n}
    {goal : Circuit.Statement k → Prop} {task : Circuit.Replay.Spec (Vectors.index b) k goal}

def Slice (x : Bytes) := x.length < 2^64

theorem Slice.fits {x : Bytes} (ok : Slice x) :
    ByteOracle.Xof.Deferred.Packed.Adaptive.fits full x := by
  unfold ByteOracle.Xof.Deferred.Packed.Adaptive.fits full
  unfold Slice at ok
  omega

def Slices (m : Model α) (fx : Effects α S) (out : Emission α S) :=
  ∀ name c u z ts xs, name ≠ verifyProjected → m.primitive name c → fx.leaf name c u z →
    out name c u z ts xs → ∀ x ∈ xs, Slice x

theorem History.slices (log : History m fx out u z ts xs) (ok : Slices m fx out) :
    ∀ x ∈ xs, fits full x := by
  induction log with
  | nil => simp
  | cons other res call sent _ ih =>
    exact fun x mem => (List.mem_append.mp mem).elim
      (fun read => (ok _ _ _ _ _ _ other res call sent _ read).fits) (ih _)

namespace Opening

def Sized (o : Opening n) (a : Setup) (w : World) :=
  Slice (NativeBatch.Path.forkKey o.request.stages o.request.parent).input ∧
    ∃ p : (o.ctx a w).Process, Slice (p.finishKey o.result.state) ∧ ∀ q ∈ p.requests, Slice q.2

theorem Sized.bounds {op : Opening task.r} (small : op.Sized a w)
    (pass : op.Verified obj a w view b v k f) {d : task.P} :
    Side.Bounds (pass.execution d ts xs) full := by
  obtain ⟨fork,p,last,field⟩ := small
  cases NativeBatch.Engine.Context.unique pass.process.choose p
  exact ⟨fork.fits,last.fits,fun q mem => (field q mem).fits⟩

end Opening

def SizedPort (obj : Setup → Bool → Value α) (a : Setup) (w : World)
    (view : S → Cursor) (m : Model α) (fx : Effects α S) :=
  ∀ c u z, m.primitive verifyProjected c → fx.leaf verifyProjected c u z →
    ∃ n, ∃ o : Opening n, o.Returned obj a w view c u z ∧ o.Sized a w

theorem SizedPort.port (h : SizedPort obj a w view m fx) : Port obj a w view m fx := by
  intro c u z success ret
  obtain ⟨n,o,ok,_⟩ := h c u z success ret
  exact ⟨n,o,ok⟩

theorem SizedPort.sized (port : SizedPort obj a w view m fx) (ok : f.Valid m fx b i)
    (methods : Settings m) (pub : Columns.Public b (setup b f.call))
    (select : Profiled i v k) (small : k ≤ 1024) (num : gates b i f.call = k)
    (ps : Parameters b (f.pcs.arg 0)) (reader : RoleReader v b task)
    (statement : Circuit.Statement k) {op : Opening task.r}
    (pass : op.Verified obj a w view b v k f) :
    op.Sized a w := by
  obtain ⟨n,t,ret,size⟩ := port _ _ _ ok.verify.returns.primitive_call (leaf ok.verify)
  have verifies := ok.verified methods pub select small num ps ret
  cases verifies.size reader statement
  rwa [pass.same verifies]

theorem Both.sized (ok : Both cfg obj a w view m fx s c u z e rot sw)
    (init : Initial cfg pk ctx a w m s c) (settings : Settings m) (inputs : Adaptation m)
    (port : SizedPort obj a w view m fx) (claim : Circuit.Statement k) :
    rot.Sized a w ∧ sw.Sized a w := by
  obtain ⟨lp,rp⟩ := ok.run.parameters init.publicData
  obtain ⟨lk,rk⟩ := ok.run.keys init.publicData
  obtain ⟨lc,rc⟩ := ok.run.counts init.publicData inputs init.registered
  exact ⟨port.sized ok.run.rotation settings lk init.registered.profile cfg.small lc lp
    cfg.left claim ok.first,port.sized ok.run.switching settings rk init.registered.profile
    cfg.small rc rp cfg.right claim ok.second⟩

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
