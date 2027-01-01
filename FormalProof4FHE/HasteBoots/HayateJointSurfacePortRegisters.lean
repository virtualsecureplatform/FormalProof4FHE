module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePortIndices

@[expose] public section
/-! Read the two commitment vectors and the layout discriminants at the recorded calls. -/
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

/-- The height at table 17 distinguishes the two positive rotation
layouts. A switching reply has no such layout and reads as zero. -/
def ArgumentsAt.height17 (reg : ArgumentsAt α) :=
  (((reg.layouts.get 0).get 17).get 0).num

def ArgumentsAt.keyTable (reg : ArgumentsAt α) :=
  ((Values.registry reg.stages)[2]?).bind fun stage => stage.tables.head?

structure Registers (h : Session v k) (left right : ArgumentsAt α) : Prop where
  main : left.roots = Values.roots (Roster.order h true)
  key : right.roots = Values.roots (Roster.order h false)
  layout : left.height17 = if v = .fused then 6 else 3
  plain : right.layouts.tag = 0
  offset : k = 1 → right.keyTable = some (if v = .fused then 14 else 26)

theorem height17_eq (v : Version) (k : ℕ) (positive : 1 ≤ k) :
    HayateGeometry.height v k 17 = if v = .fused then 6 else 3 := by
  cases v <;> simp [HayateGeometry.height,HayateGeometry.duplicated,HayateGeometry.stride]
  omega

theorem ArgumentsAt.Opens.roster (read : reg.Opens obj a w b v' k' op) :
    reg.roots = Values.roots (Roster.order h b) ↔
      Roster.order h b = List.ofFn op.request.plan.layout.commit := by
  obtain ⟨c,eq,operands⟩ := read.operands
  have roots : reg.roots = Values.points op.request.plan :=
    (congrArg ArgumentsAt.roots eq).symm.trans operands.args.roots
  rw [roots,Values.points,Values.roots_injective.eq_iff,eq_comm]

theorem ArgumentsAt.Opens.layout (read : reg.Opens obj a w b v k op) :
    reg.layouts.tag = b.toNat := by
  obtain ⟨c,eq,operands⟩ := read.operands
  have layouts : reg.layouts = Values.layouts op.request.stages :=
    (congrArg ArgumentsAt.layouts eq).symm.trans operands.args.layouts
  rw [layouts,Values.layouts,operands.explicit]
  cases b <;> rfl

theorem ArgumentsAt.Opens.offset (read : reg.Opens obj a w false v k op) :
    reg.keyTable = ((raw (op.request.stages.source op.proof))[2]?).bind
      (fun arg => arg.tables.head?) := by
  obtain ⟨c,eq,operands⟩ := read.operands
  have stages : reg.stages = Values.stages (op.request.stages.source op.proof) :=
    (congrArg ArgumentsAt.stages eq).symm.trans operands.args.stages
  rw [ArgumentsAt.keyTable,stages,Values.registered]

theorem ArgumentsAt.Opens.no_height (read : reg.Opens obj a w false v k op) :
    reg.height17 = 0 := by
  obtain ⟨c,eq,operands⟩ := read.operands
  have layouts : reg.layouts = Values.layouts op.request.stages :=
    (congrArg ArgumentsAt.layouts eq).symm.trans operands.args.layouts
  rw [ArgumentsAt.height17,layouts,Values.layouts,operands.explicit]
  rfl

theorem ArgumentsAt.Opens.height (read : reg.Opens obj a w true v k op)
    (pass : Admitted true v k a w op.request op.proof) (positive : 1 ≤ k) :
    reg.height17 = if v = .fused then 6 else 3 := by
  obtain ⟨c,eq,operands⟩ := read.operands
  have shape : HayateGeometry.Rotation v k op.request.plan := pass.shape
  have bound : 17 < op.request.plan.count := by
    rw [shape.count]
    cases v <;> simp only [HayateGeometry.tables,HayateGeometry.stride] <;> omega
  have layout : reg.layouts = c.arg 4 := (congrArg ArgumentsAt.layouts eq).symm
  rw [ArgumentsAt.height17,layout,operands.layout_value ⟨17,bound⟩]
  exact (HayateGeometryLayout.valid v k 17).1.trans (height17_eq v k positive)

end Caller
end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
