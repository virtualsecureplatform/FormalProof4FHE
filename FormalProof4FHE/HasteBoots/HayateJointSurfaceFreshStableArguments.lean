module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshOrderedForm

@[expose] public section
/-! A primitive only reads strictly earlier returns. Its erased fields are handled separately. -/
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
variable {q : Projection α S} {letter : Nat} {name : String} {h : Handler S}
    {cleanup : HayateRustUllbcExit.Dispose}

variable {env' : Nat → Value α}

theorem earlier_eval (ok : fromEarlier i letter e = true)
    (same : ∀ j, prior i j < prior i letter → env j = env' j) :
    eval m a env e = eval m a env' e := by
  induction e <;> simp only [fromEarlier,Bool.and_eq_true] at ok <;> try contradiction
  case ret n => exact same n (of_decide_eq_true ok)
  all_goals try rfl
  all_goals
    first
    | rename_i x y ih jh; rw [eval,eval,ih ok.1,jh ok.2]
    | rename_i v ih; rw [eval,eval,ih ok]

theorem earlier_value (ok : fromEarlier i letter e = true) :
    returnsValue m a env e := by
  cases e <;> trivial

theorem earlier_operand (ok : fromEarlier i letter e = true) (kept : e ≠ .hole) :
    materialize m a env out e = eval m a env e := by
  cases e <;> first | rfl | contradiction

def arguments (m : Model α) (a : Call α) (env : Nat → Value α) (gap : Value α)
    (es : List Expr) : List (Value α) :=
  es.map fun x => if let .hole := x then gap else eval m a env x

theorem arguments_stable (ok : es.all (fromEarlier i letter) = true)
    (same : ∀ j, prior i j < prior i letter → env j = env' j) :
    arguments m a env out es = arguments m a env' out es := by
  apply List.map_congr_left
  intro x mem
  rw [earlier_eval (List.all_eq_true.mp ok x mem) same]

theorem arguments_kept {gap : Value α} (ok : es.all (fromEarlier i letter) = true)
    (read : es[idx]? = some e) (kept : e ≠ .hole) :
    (arguments m a env gap es)[idx]? = some (materialize m a env out e) := by
  rw [arguments,List.getElem?_map,read,Option.map_some,
    earlier_operand (List.all_eq_true.mp ok e (List.mem_of_getElem? read)) kept]
  cases e <;> first | rfl | contradiction

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
