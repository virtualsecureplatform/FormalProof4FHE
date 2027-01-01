module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFrameChecks

@[expose] public section
/-! Compute all retained operand forms from earlier results and the parent call. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model Guard Expr)
open HayateRustMir (Method Tick Register SiteRef events Walk)
open HayateRustOperands (Journal Ready evaluate)
open HayateRustAvailable (Timely Timeline Available Needed)
open HayateRustDataFlow (Stable Mode)
open HayateRustSimulation (Permitted accepting)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n fuel depth : Nat} {a c : Call α} {m : Model α}
    {reg : Journal α} {ref : SiteRef} {r : Register} {code : Method}
    {ticks before rest more : StepsOf α S} {g : Guard} {mode : Mode}
    {span : HayateRustRun.Span α S} {es : List Expr}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {pre ps tail : List (Passage S)}
open HayateRustCalls (Value eval inputs)
open HayateRustOperands (fetch Preserved)
variable {env : Nat → Value α} {loose : Nat → Value α}
    {e : Expr} {idx : Nat} {out : Value α} {info : α}

/-- Retained operands are computed by the extracted expression.
The first oracle is a partial specification on its parameter field. -/
def materialize (m : Model α) (a : Call α) (env : Nat → Value α)
    (unknown : Value α) : Expr → Value α
  | .hole => unknown
  | .firstOracle par => .fields [.fields [eval m a env par]]
  | .generator p n =>
    let base := eval m a env p
    let width := HayateRustCalls.prefixSum (base.get 3) (eval m a env n).num
    .word ((base.get 6).num ^ (2^width))
  | e => eval m a env e

def returnsValue (m : Model α) (a : Call α) (env : Nat → Value α) : Expr → Prop
  | .result x => a.out = eval m a env x
  | .zeroResult x => a.arg 6 = .word 0 → a.out = eval m a env x
  | _ => True

def assembledArg (m : Model α) (a : Call α) (env loose : Nat → Value α)
    (es : List Expr) (idx : Nat) : Value α :=
  match es[idx]? with
  | some e => materialize m a env (loose idx) e
  | none => loose idx

def complete (env : Nat → Value α) : Journal α := fun i => some (env i)

theorem at_index (h : es[idx]? = some e) :
    assembledArg m a env loose es idx = materialize m a env (loose idx) e := by
  rw [assembledArg,h]

theorem as_total (env : Nat → Value α) : fetch (complete env) = env := rfl

theorem materialized (earlier : Preserved reg (complete env))
    (ready : Needed m a reg e) (ret : returnsValue m a env e)
    (copied : c.arg idx = materialize m a env (loose idx) e) :
    HayateRustOperands.Operand m a reg c idx e := by
  cases e <;> simp only [materialize] at copied <;>
    simp only [returnsValue] at ret <;> simp only [Needed] at ready <;>
    simp only [HayateRustOperands.Operand]
  case zeroResult =>
    intro zero
    exact ⟨ready zero,(ret zero).trans ((ready zero).stable earlier).symm⟩
  case result => exact ⟨ready,ret.trans (ready.stable earlier).symm⟩
  case firstOracle =>
    rw [Ready] at ready
    exact ⟨ready,by rw [copied,ready.stable earlier];rfl⟩
  case generator =>
    refine ⟨ready.1,ready.2,?_⟩
    rw [copied,ready.1.stable earlier,ready.2.stable earlier]
    rfl
  all_goals exact ⟨ready,copied.trans (ready.stable earlier).symm⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
