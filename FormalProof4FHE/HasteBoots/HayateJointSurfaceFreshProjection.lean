module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshMaterialize

@[expose] public section
/-! Generate the ordinary argument vector from the current source site. -/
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

/-- Select only those foreign calls whose return semantics are used
by the public model. Ordinary private invocations use their own form. -/
def serviceName (i letter : Nat) : Option String :=
  match ((methods i).sites letter).target with
  | .body _ => none
  | .foreign name => if name ∈ primitiveNames then some name else none

theorem serviceName.named {name : String}
    (dest : (site i ref).target = .foreign name) (hit : name ∈ primitiveNames) :
    serviceName i ref.letter = some name := by
  unfold site at dest
  rw [serviceName,dest]
  exact ite_eq_left hit

/-- A result table is indexed by the current method, its incoming
call and the source return slot. The residual record only supplies
erased arguments, metadata and outputs that are never stored. -/
structure Projection (α S : Type) where
  result : Nat → Call α → Nat → Value α
  service : Nat → Call α → Nat → String → Call α
  residual : Decode α S

variable {q : Projection α S} {letter : Nat} {name : String}

def Projection.results (q : Projection α S) (i : Nat) (a : Call α) (letter : Nat) : Value α :=
  match serviceName i letter with
  | none => q.result i a letter
  | some name => (q.service i a letter name).out

def Projection.build (q : Projection α S) (m : Model α) (i : Nat) (a : Call α)
    (p : Passage S) (ref : SiteRef) : Call α :=
  let base := q.residual i a p
  let form := (site i ref).operands[ref.form]?.getD []
  ⟨assembledArg m a (q.results i a) base.arg form,
   if (site i ref).once then q.results i a ref.letter else base.out,base.info⟩

def Projection.point (q : Projection α S) (m : Model α) : Decode α S := fun i a p =>
  match label i p.number with
  | none => q.residual i a p
  | some ref =>
    match serviceName i ref.letter with
    | none => q.build m i a p ref
    | some name => q.service i a ref.letter name

theorem Projection.saved (q : Projection α S)
    (tag : label i p.number = some ref) (store : (site i ref).once = true) :
    (q.point m i a p).out = q.results i a ref.letter := by
  rw [Projection.point,tag]
  cases s : serviceName i ref.letter with
  | none => simp only [Projection.build,store,ite_true,s]
  | some name => simp only [Projection.results,s]

theorem Projection.named (q : Projection α S)
    (tag : label i p.number = some ref)
    (dest : (site i ref).target = .foreign name) (relevant : name ∈ primitiveNames) :
    q.point m i a p = q.service i a ref.letter name := by
  simp only [Projection.point,tag,serviceName.named dest relevant]

theorem Projection.ordinary (q : Projection α S)
    (tag : label i p.number = some ref) (plain : serviceName i ref.letter = none) :
    q.point m i a p = q.build m i a p ref := by
  simp only [Projection.point,tag,plain]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
