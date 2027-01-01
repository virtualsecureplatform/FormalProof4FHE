module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPositions

@[expose] public section
/-! Use a single environment for every test, return and operand. -/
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
open HayateRustCalls (Value eval)
open HayateRustMir (markers checks)
variable {q : Projection α S} {env env' : Nat → Value α} {e : Expr} {u : Assembly α S}

/-- A test inspects a single reconstructed environment. A successful
call checks the supplied PCS operands or runs the primitive interpreter. -/
def checkTick (u : Assembly α S) (m : Model α) (pick : Decode α S)
    (i : Nat) (a : Call α) (p : Passage S) : Tick (HayateRustRun.Span α S) → Prop
  | .test g => g.admits (eval m a ((u.projection m).results i a) g.expr).tag = true
  | .call ref true _ =>
    match serviceName i ref.letter with
    | none => positioned (u.projection m) m i a p ref (pick i a p) ((u.projection m).results i a)
    | some name => (u.atSite m i a ref.letter name).isSome = true
  | .call _ false _ => True

def checkedStep (u : Assembly α S) (m : Model α) (pick : Decode α S)
    (i : Nat) (a : Call α) (p : Passage S) :=
  ∀ t ∈ p.notes i (markAt pick i a p), checkTick u m pick i a p t

theorem checkedStep_iff :
    checkedStep u m pick i a p ↔ LocalRun u m pick i a p := by
  constructor
  · intro ok
    constructor
    · intro g seen env allowed
      rcases allowed with port | rfl
      · have hit := test_source seen
        rw [wrapper_unguarded port] at hit
        contradiction
      · exact ok _ seen
    · intro ref hit normal env allowed
      have step := ok _ hit
      rw [checkTick,normal] at step
      have fit := (positioned_iff normal).mp step
      rcases allowed with port | rfl
      · exact fit.extend port
      · exact fit
    · intro ref hit name selected
      have step := ok _ hit
      rw [checkTick,selected] at step
      exact step
  · intro ok t seen
    cases t with
    | test g => exact ok.test g seen _ (.inr rfl)
    | call ref yes data =>
      cases yes with
      | false => trivial
      | true =>
        have h := at_mark seen
        subst data
        rw [checkTick]
        split
        next plain => exact (positioned_iff plain).mpr (ok.ordinary _ seen plain _ (.inr rfl))
        next name selected => exact ok.helper _ seen name selected

def checkVisits (u : Assembly α S) (m : Model α) (pick : Decode α S)
    (items : List (Visit α S)) :=
  ∀ item ∈ items, ∀ p ∈ item.steps, checkedStep u m pick item.seed.index item.seed.call p

theorem checkVisits_iff {items : List (Visit α S)} :
    checkVisits u m pick items ↔ OnList u m pick items := by
  simp only [checkVisits,OnList,checkedStep_iff]

theorem check_iff {all : List (Passage S)}
    (root : Seed.Trace lib fuel depth (rootSeed entry) all) :
    checkVisits u m pick (visits lib pick fuel depth (rootSeed entry)) ↔
      Evaluated u lib pick entry m :=
  checkVisits_iff.trans (onList_iff root)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
