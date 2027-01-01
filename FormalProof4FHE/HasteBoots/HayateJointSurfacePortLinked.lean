module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePortSelection

@[expose] public section
/-! Recover opening admission from the recorded public boundary in both directions. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

namespace Caller
open HayateRustCalls (Call Value)
open HayateLocations (Version)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateFlow (Cursor)
open ByteOracle.Xof.Deferred (Request)
open HayateGeometryLayout renaming native → rowLayout
variable {α S T : Type} {b b' : Bool} {v v' : Version} {k k' n n' : ℕ}
    {obj : Setup → Bool → Value α} {a : Setup} {w : World} {c : Call α} {cur : Cursor}
    {q : Request n} {q' : Request n'} {pf pf' : Vectors.Proof}
    {op : Opening n} {op' : Opening n'} {reg : ArgumentsAt α}
open MachineCode.Erasure (State Base Book Note project after decorate instrument)
open HayateRustTokens (Token)
open Wire (Bytes)
open Logged (Sent Router)
variable {origin mid dest : Cursor} {start stop : State α T} {target : Base T}
    {ts us : List Token} {xs ys : List Bytes} {tag : Note α} {method : Logged.Method α T}
    {ans : HayateRustUllbcCall.Reply} {router : Router α T} {lib : MachineCode.Imports (Base T)}
    {i j : Nat} {mem : HayateRustUllbcHeap.Heap} {req : HayateRustUllbcCall.Request}
open MachineCode.Erasure (watch written)
open Logged (firstTokens secondTokens)
variable {regs : List (ArgumentsAt α × List Bytes)} {tapes : List (List Token)}
    {left right : ArgumentsAt α}
open HayateStageView (raw)
open Notice.Headers (Session)
open ByteOracle.Xof.Deferred.Packed (Suite)
variable {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k} {cfg : Suite l r}
    {header : Session cfg.version k} {rot : Opening l.r} {sw : Opening r.r}
variable {h : Session v k} {f : Span α S} {view : S → Cursor}

theorem Registers.of_openings (positive : 1 ≤ k)
    (main : left.Opens obj a w true cfg.version k rot)
    (key : right.Opens obj a w false cfg.version k sw)
    (one : Admitted true cfg.version k a w rot.request rot.proof)
    (two : Admitted false cfg.version k a w sw.request sw.proof)
    (order : Roster.order header true = List.ofFn rot.request.plan.layout.commit ∧
      Roster.order header false = List.ofFn sw.request.plan.layout.commit) :
    Registers header left right :=
  ⟨main.roster.mpr order.1,key.roster.mpr order.2,main.height one positive,key.layout,
    fun gate => key.offset.trans (two.offset gate)⟩

/-- Register checks on a completed log recover the actual openings and
both admission certificates, including the delayed groups. -/
theorem Balanced.selected (path : Balanced obj a w origin stop)
    (receipt : watch stop = CallLog.pair left right xs ys)
    (link : Registers header left right) (positive : 1 ≤ k)
    (statement : Circuit.Statement k) :
    ∃ (rot : Opening l.r) (sw : Opening r.r),
      left.Opens obj a w true cfg.version k rot ∧ right.Opens obj a w false cfg.version k sw ∧
      Admitted true cfg.version k a w rot.request rot.proof ∧
      Admitted false cfg.version k a w sw.request sw.proof ∧
      Roster.order header true = List.ofFn rot.request.plan.layout.commit ∧
      Roster.order header false = List.ofFn sw.request.plan.layout.commit := by
  obtain ⟨_,_,_,main,_,key⟩ := path.pair receipt
  obtain ⟨rot,first,one⟩ := link.main_open (cfg := cfg) positive statement main
  obtain ⟨sw,second,two⟩ := link.key_open (cfg := cfg) statement key
  exact ⟨rot,sw,first,second,one,two,first.roster.mp link.main,second.roster.mp link.key⟩

end Caller
end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
