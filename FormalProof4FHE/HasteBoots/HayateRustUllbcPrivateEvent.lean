module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPrivateSites

@[expose] public section
/-!
# Tie every monitored internal call to the execution of its child
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPrivateEvent

open HayateRustSource (sourceBody count siteHooks releaseLayout)
open HayateRustUllbcHeap (Heap Datum Address)
open HayateRustUllbcCall (Request Service)
open HayateRustUllbc (BasicBlock Invocation End)
open HayateRustUllbcPhases (Phase Action invocation phases instructions ending localStep)
open HayateRustUllbcProjection (callee terminator statements regular Hook)
open HayateRustUllbcSchedule (schedule clear)
open HayateRustUllbcBlock (tick)
open HayateRustUllbcCallSites (primary)
open HayateRustWordFlow (calls)
open HayateRustMir (Callee Instruction Statement SiteRef Poll)
open HayateRustUllbcCallPosition (Head located)
open HayateRustUllbcDriver (Next Handler invoke block)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcCallPrefix (name)
open HayateRustUllbc (Value Place Step)
open HayateRustUllbcProjection (assignment lower)
open HayateRustReturnValues (target)
open HayateRustUllbcCallSites (body)
open HayateRustUllbcPrivateSites (real local_name terminal)
open HayateRustUllbcEvent (Event)
open HayateRustUllbcOperands (Operands atAction)
open HayateRustUllbcCall (prepare Reply)
open HayateRustUllbcStack (handler Imports)
open HayateRustUllbcStackReturn (Returned)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {p : Phase} {op : Instruction} {inv : Invocation} {f : Callee}
    {i d j k u : Nat} {bb : BasicBlock} {ds : List Nat} {ref : SiteRef}
    {lib : Service} {mem after : Heap} {how : Poll} {job : Option SiteRef}
variable {S : Type} {h : Handler S} {s : S} {dis : Dispose} {step : Next S}
    {init out : Heap} {label : Hook}
variable {imports : Imports S} {mid : Heap} {args : Operands} {fuel depth : Nat}
theorem head (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (ph : (phases i bb)[k]? = some p)
    (pos : (instructions i bb)[k]? = some op)
    (label : name op = some ref) (internal : target i ref = .body j) :
    ∃ inv, Head p op inv := by
  let gs := (schedule bb.body).groups.map localStep
  let sts := (statements releaseLayout (siteHooks i bb.number) bb.body).map Statement.interpret
  have eq : sts.length = gs.length := by
    have h := congrArg List.length
      (HayateRustUllbcOperations.slots releaseLayout (siteHooks i bb.number) bb.body)
    rw [List.length_map,List.length_map] at h
    simp only [sts,gs,List.length_map,HayateRustUllbcSchedule.length]
    exact h
  obtain ⟨notCmp,notRet,_⟩ := real top hit internal
  simp only [phases] at ph
  simp only [instructions] at pos
  rcases Nat.lt_or_ge k sts.length with lt | ge
  · rw [List.getElem?_append_left lt] at pos
    exact (notCmp (local_name _ (List.mem_of_getElem? pos) label)).elim
  rw [List.getElem?_append_right ge,eq] at pos
  rw [List.getElem?_append_right (show gs.length ≤ k by omega)] at ph
  unfold ending at ph
  dsimp only at ph
  cases e : bb.exit <;> rw [e] at ph pos <;> try contradiction
  case call => exact ⟨_,terminal ph pos label⟩
  case ret =>
    cases h : siteHooks i bb.number <;> rw [h] at pos <;> try contradiction
    generalize k - gs.length = l at pos
    cases l with
    | zero => cases pos; cases label; exact (notRet h).elim
    | succ => contradiction

theorem request (seen : Head p op inv) (ev : Event lib mem out p op args mid) :
    ∃ req, args = .call req ∧ prepare (clear mem p.dead) inv = some (req,mid) := by
  have h := ev.at_action
  cases seen <;> rename_i act <;> rw [act,atAction] at h
  all_goals
    obtain ⟨⟨rq,cur⟩,ran,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    exact ⟨rq,rfl,ran⟩

/-- A mediated internal call necessarily comes from a real stateful
    invocation, producing the very receipt and heap of this block. -/
theorem executed (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (ph : (phases i bb)[k]? = some p) (pos : (instructions i bb)[k]? = some op)
    (prior : ((phases i bb).take k).foldlM (tick lib) init = some mem)
    (done : block (handler imports dis fuel depth) dis i bb init s = some step)
    (label : name op = some ref) (internal : target i ref = .body j)
    (ev : Event lib mem out p op args mid) :
    ∃ req inv l u n final changed ans, args = .call req ∧ bb.exit = .call inv l u ∧
      step.pc = some l ∧ prepare (clear mem p.dead) inv = some (req,mid) ∧
      HayateRustUllbcTargets.implementation i bb.number req.func = some j ∧
      Returned imports dis fuel depth j s mid req inv step.heap step.state
        step.receipt n final changed ans := by
  obtain ⟨inv,seen⟩ := head top hit ph pos label internal
  obtain ⟨req,rfl,moved⟩ := request seen ev
  obtain ⟨l,u,term,called,nxt⟩ := HayateRustUllbcCallPrefix.executed ph pos seen prior done
  have site := HayateRustUllbcCallPrefix.site ph pos seen label
  have choice := (HayateRustUllbcCallees.selected top hit term moved).mpr ⟨ref,site,internal⟩
  obtain ⟨n,final,changed,ans,ret⟩ :=
    HayateRustUllbcStackReturn.performed top hit term moved choice called
  exact ⟨req,inv,l,u,n,final,changed,ans,rfl,term,nxt,moved,choice,ret⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPrivateEvent
