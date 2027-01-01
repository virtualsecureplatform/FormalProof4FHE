module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePortReview

@[expose] public section
/-! Recover the two profile indices from table and row counts. -/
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

/-- At one gate the two switching layouts put the first public-key table
at different offsets. The other gates share a layout. -/
def keyOffset (v : Version) (k : ℕ) (q : Request n) (pf : Vectors.Proof) :=
  k = 1 → ((raw (q.stages.source pf))[2]?).bind (fun arg => arg.tables.head?) =
    some (if v = .fused then 14 else 26)

theorem Admitted.offset (pass : Admitted false v k a w q pf) : keyOffset v k q pf := by
  intro single
  have scheduled := pass.schedule
  unfold Notice.RoleReader.scheduled at scheduled
  rw [scheduled]
  subst k
  cases v <;> rfl

theorem Admitted.relabel_key (pass : Admitted false v' k a w q pf)
    (offset : keyOffset v k q pf) : Admitted false v k a w q pf := by
  by_cases single : k = 1
  · have tag := Option.some.inj ((pass.offset single).symm.trans (offset single))
    have eq : v' = v := by cases v' <;> cases v <;> simp at tag ⊢
    exact eq ▸ pass
  refine ⟨pass.shape,pass.cap,pass.context,pass.explicit,fun h => by contradiction,
    fun h => (single h.2).elim,?_⟩
  have same : HayateStageOrder.direct v k = HayateStageOrder.direct v' k := by
    cases v <;> cases v' <;> simp [HayateStageOrder.direct,single]
  have scheduled := pass.schedule
  simp only [Notice.RoleReader.scheduled,Bool.false_eq_true,ite_false,
    HayateStageOrder.switching,HayateStageOrder.keyParts,same] at scheduled ⊢
  exact scheduled

/-- The number of tables and the number of physical rows jointly identify
the rotation version and gate count at every positive size. -/
theorem rotation_indices (positive : 1 ≤ k)
    (tables : HayateGeometry.tables v k = HayateGeometry.tables v' k')
    (rows : HayateLocations.count v k = HayateLocations.count v' k') :
    v = v' ∧ k = k' := by
  cases v <;> cases v' <;>
    simp only [HayateGeometry.tables,HayateGeometry.stride,HayateLocations.count,
      HayateLocations.perGate] at tables rows <;> first | exact ⟨rfl,by omega⟩ | omega

theorem Admitted.relabel_main (pass : Admitted true v' k' a w q pf)
    (positive : 1 ≤ k) (rows : n = HayateLocations.count v k)
    (tables : q.plan.count = HayateGeometry.tables v k) :
    Admitted true v k a w q pf := by
  have shape : HayateGeometry.Rotation v' k' q.plan := pass.shape
  obtain ⟨rfl,rfl⟩ := rotation_indices positive (tables.symm.trans shape.count)
    (rows.symm.trans shape.size)
  exact pass

end Caller
end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
