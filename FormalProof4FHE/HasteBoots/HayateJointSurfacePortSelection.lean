module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePortRegisters

@[expose] public section
/-! Select both typed opening reports by inspecting only the recorded roots and discriminants. -/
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

theorem Registers.rotation (link : Registers h left right)
    (positive : 1 ≤ k)
    (read : left.Opens obj a w b v' k' op)
    (pass : Admitted b v' k' a w op.request op.proof) :
    b = true ∧ v' = v ∧ k' = k := by
  cases b
  · have tag := read.no_height.symm.trans link.layout
    split at tag <;> contradiction
  have order := (read.roster (h := h)).mp link.main
  have size : (Roster.order h true).length = HayateGeometry.tables v k :=
    HayateParentRoots.size _ _
  rw [order,List.length_ofFn] at size
  have shape : HayateGeometry.Rotation v' k' op.request.plan := pass.shape
  have num := shape.count.symm.trans size
  have above : 1 ≤ k' := by
    cases v <;> cases v' <;>
      simp only [HayateGeometry.tables,HayateGeometry.stride] at num <;> omega
  have marker := (read.height pass above).symm.trans link.layout
  have version : v' = v := by cases v' <;> cases v <;> simp at marker ⊢
  subst v'
  exact ⟨rfl,rfl,by cases v <;>
    simp only [HayateGeometry.tables,HayateGeometry.stride] at num <;> omega⟩

theorem Registers.switching (link : Registers h left right)
    (read : right.Opens obj a w b v' k' op)
    (pass : Admitted b v' k' a w op.request op.proof) :
    b = false ∧ k' = k ∧ Admitted false v k a w op.request op.proof := by
  cases b
  case true =>
    have tag := read.layout.symm.trans link.plain
    contradiction
  have order := (read.roster (h := h)).mp link.key
  have size : (Roster.order h false).length = HayateLocations.keyCount k :=
    HayateParentRoots.key_size _ _
  rw [order,List.length_ofFn] at size
  have shape : HayateGeometry.Switching k' op.request.plan := pass.shape
  have num := shape.count.symm.trans size
  have gates : k' = k := by unfold HayateLocations.keyCount at num; omega
  subst k'
  exact ⟨rfl,rfl,pass.relabel_key (fun h => read.offset.symm.trans (link.offset h))⟩

theorem Registers.main_open (link : Registers header left right)
    (positive : 1 ≤ k) (statement : Circuit.Statement k)
    (reply : PortReply T obj a w left mid) :
    ∃ op : Opening l.r, left.Opens obj a w true cfg.version k op ∧
      Admitted true cfg.version k a w op.request op.proof := by
  obtain ⟨n,b,v',k',f,op,rfl,_,pass,_⟩ := reply
  obtain ⟨rfl,rfl,rfl⟩ := link.rotation positive pass.opens pass.profile
  have width := pass.size (b := true) (task := l) cfg.left statement
  subst n
  exact ⟨op,pass.opens,pass.profile⟩

theorem Registers.key_open (link : Registers header left right)
    (statement : Circuit.Statement k) (reply : PortReply T obj a w right dest) :
    ∃ op : Opening r.r, right.Opens obj a w false cfg.version k op ∧
      Admitted false cfg.version k a w op.request op.proof := by
  obtain ⟨n,b,v',k',f,op,rfl,_,pass,_⟩ := reply
  obtain ⟨rfl,gates,profile⟩ := link.switching pass.opens pass.profile
  subst k'
  have retained : op.Verified obj a w Prod.fst false cfg.version k f :=
    ⟨pass.toReturned,profile,pass.roots,pass.registered⟩
  have width := retained.size (b := false) (task := r) cfg.right statement
  subst n
  exact ⟨op,retained.opens,profile⟩

end Caller
end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
