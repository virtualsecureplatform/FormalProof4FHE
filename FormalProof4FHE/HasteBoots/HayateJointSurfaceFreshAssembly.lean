module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStableArguments

@[expose] public section
/-! Compute primitive calls by recursion on the verified source ranks. -/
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

/-- An interpreter supplies ordinary results and residual data. A
primitive has a single metadata value and possibly a layout operand
for a field omitted by the projection. Its output is computed. -/
structure Assembly (α S : Type) where
  result : Nat → Call α → Nat → Value α
  residual : Decode α S
  info : Nat → Call α → Nat → α
  gap : Nat → Call α → Nat → Value α
  run : Nat → String → α → List (Value α) → Option (Call α)

variable {u : Assembly α S}

def Assembly.invoke (u : Assembly α S) (m : Model α) (i : Nat) (a : Call α)
    (letter : Nat) (name : String) (env : Nat → Value α) :=
  u.run i name (u.info i a letter)
    (arguments m a env (u.gap i a letter) (formula i letter))

def Assembly.empty (u : Assembly α S) (i : Nat) (a : Call α) (letter : Nat) : Call α :=
  ⟨fun _ => .fields [],.fields [],u.info i a letter⟩

/-- The block ranks are a well-founded evaluation order. Lookups into
the current or a later rank are inaccessible to verified expressions. -/
def Assembly.make (u : Assembly α S) (m : Model α) (i : Nat) (a : Call α)
    (letter : Nat) (name : String) : Call α :=
  let earlier := fun j =>
    if _h : prior i j < prior i letter then
      match serviceName i j with
      | none => u.result i a j
      | some f => (u.make m i a j f).out
    else .fields []
  (u.invoke m i a letter name earlier).getD (u.empty i a letter)
termination_by prior i letter

def Assembly.projection (u : Assembly α S) (m : Model α) : Projection α S :=
  ⟨u.result,u.make m,u.residual⟩

def Assembly.atSite (u : Assembly α S) (m : Model α) (i : Nat) (a : Call α)
    (letter : Nat) (name : String) :=
  u.invoke m i a letter name ((u.projection m).results i a)

theorem Assembly.made (ok : (formula i letter).all (fromEarlier i letter) = true)
    (ret : u.atSite m i a letter name = some c) :
    (u.projection m).service i a letter name = c := by
  change u.make m i a letter name = c
  rw [Assembly.make]
  have same : ∀ j, prior i j < prior i letter →
      (if _ : prior i j < prior i letter then
        match serviceName i j with
        | none => u.result i a j
        | some f => (u.make m i a j f).out
      else .fields []) = (u.projection m).results i a j := by
    intro j lt
    rw [dite_eq_left lt]
    rfl
  simp only [Assembly.invoke,arguments_stable ok same]
  exact congrArg (Option.getD · (u.empty i a letter)) ret

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
