module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshExecuted

@[expose] public section
/-! Recover the earlier frame conditions from local interpreter success. -/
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

variable {u : Assembly α S}

theorem serviceName.target (tag : serviceName i ref.letter = some name) :
    (site i ref).target = .foreign name ∧ name ∈ primitiveNames := by
  change (match (site i ref).target with
    | .body _ => none
    | .foreign key => if key ∈ primitiveNames then some key else none) = some name at tag
  split at tag
  · contradiction
  split at tag <;> try contradiction
  cases tag
  exact ⟨by assumption,by assumption⟩

/-- Conditions on a visited block. Primitive evaluation must return.
For ordinary frames only guard tests, equalities, returns and the
operands at the two port wrappers have additional checks. -/
structure LocalRun (u : Assembly α S) (m : Model α) (pick : Decode α S)
    (i : Nat) (a : Call α) (p : Passage S) : Prop where
  test : ∀ g, Tick.test g ∈ p.notes i (markAt pick i a p) →
    ∀ env, Allowed (u.projection m) i a env → g.admits (eval m a env g.expr).tag = true
  ordinary : ∀ ref, Tick.call ref true (markAt pick i a p) ∈ p.notes i (markAt pick i a p) →
    serviceName i ref.letter = none → ∀ env, Allowed (u.projection m) i a env →
      Fits (u.projection m) m i a p ref (pick i a p) env
  helper : ∀ ref, Tick.call ref true (markAt pick i a p) ∈ p.notes i (markAt pick i a p) →
    ∀ name, serviceName i ref.letter = some name →
      (u.atSite m i a ref.letter name).isSome = true

def Assembly.required (u : Assembly α S) (m : Model α) : Requirement α S :=
  fun i a _ l name => m.primitive name ((u.projection m).service i a l name)

theorem LocalRun.matches (data : LocalRun u m pick i a p)
    (sound : u.Sound m) (same : SameCalls (u.projection m) m pick)
    (top : i < count) (valid : p.Valid h cleanup i) :
    Matches (u.projection m) m pick (u.required m) i a p := by
  refine ⟨data.test,?_,?_⟩
  · intro ref hit
    cases key : serviceName i ref.letter with
    | none => exact data.ordinary ref hit key
    | some name =>
      have tag : label i p.number = some ref := marked valid top hit
      obtain ⟨dest,service⟩ := serviceName.target (ref := ref) key
      exact (Assembly.executed sound same tag dest service (ordered_block top valid tag key)
        (data.helper ref hit name key)).2
  intro ref hit name dest service
  have tag : label i p.number = some ref := marked valid top hit
  have key := serviceName.named dest service
  exact (Assembly.executed sound same tag dest service (ordered_block top valid tag key)
    (data.helper ref hit name key)).1

def Evaluated (u : Assembly α S) (lib : Imports S) (pick : Decode α S)
    (entry : Input α S) (m : Model α) :=
  ∀ fuel depth i x mem xs post ans y a ps,
    VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps →
      ∀ p ∈ ps, LocalRun u m pick i a p

theorem Evaluated.checks (data : Evaluated u lib pick entry m)
    (boundary : Cells.Boundary lib) (same : SameCalls (u.projection m) m pick)
    (sound : u.Sound m) : FrameChecks lib pick entry m := by
  have check : Reconstructed (u.projection m) lib pick entry m (u.required m) := by
    intro fuel depth i x mem xs post ans y a ps visit p hit
    obtain ⟨pre,tail,pos⟩ := List.mem_iff_append.mp hit
    exact (data _ _ _ _ _ _ _ _ _ _ _ visit p hit).matches sound same visit.2.1.top
      (Loop.at_tail visit.2.2.2 pos).1
  exact check.checks boundary same (fun _ _ _ _ _ _ ok => ok)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
