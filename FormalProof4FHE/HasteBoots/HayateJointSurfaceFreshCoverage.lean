module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTraversal

@[expose] public section
/-! Every reachable frame occurs in the traversal at one successful bound. -/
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
open HayateRustUllbc (End)
open HayateRustUllbcExit (Dispose)
variable {outer inner : Handler S} {cleanup : Dispose} {exit : End} {event : Option Receipt}
    {pc : Option Nat} {gas limit : Nat} {qs : List (Passage S)} {other : Heap} {z : S}
variable {k : Nat} {ev : Receipt}
variable {v u : Seed α S} {all : List (Passage S)}

/-- A single successful execution suffices to visit all frames. A proof
of reachability can use any successful bounds at each ancestor. -/
theorem covers (root : Seed.Trace lib fuel depth (rootSeed entry) all)
    (hit : Reach lib pick entry i x mem xs ans y a) :
    ∃ limit ps, Visit.mk limit ⟨i,x,mem,xs,ans,y,a⟩ ps ∈
      visits lib pick fuel depth (rootSeed entry) := by
  induction hit with
  | first => exact ⟨depth,all,root.head⟩
  | @child f d i k x y mem post xs ans a ps p ref ev parent frame passed path seen
        called link event ih =>
    obtain ⟨old,steps,mem₁⟩ := ih
    obtain ⟨_,ok,subset⟩ := visitors root (show Seed.Reached lib pick entry (rootSeed entry)
      from Reach.first) mem₁
    let here : Seed α S := ⟨i,x,mem,xs,ans,y,a⟩
    change Seed.Trace lib fuel old here steps at ok
    change visits lib pick fuel old here ⊆ _ at subset
    have known : Seed.Trace lib f d here ps := ⟨post,frame,passed,path⟩
    cases ok.unique known
    obtain ⟨before,after,pos⟩ := List.mem_iff_append.mp seen
    have child := descendant_eq frame.top (Loop.at_tail path pos).1
      called link event
    obtain ⟨next,qs,eq,run⟩ := ok.child seen child
    subst old
    exact ⟨next,qs,subset (ok.subtree seen child run.head)⟩

theorem cover_path (root : Seed.Trace lib fuel depth (rootSeed entry) all)
    (hit : VisitedFrame lib pick entry gas limit i x mem xs post ans y a ps) :
    ∃ d, Visit.mk d ⟨i,x,mem,xs,ans,y,a⟩ ps ∈ visits lib pick fuel depth (rootSeed entry) := by
  obtain ⟨d,qs,member⟩ := covers root hit.1
  have frame := (visitors root (show Seed.Reached lib pick entry (rootSeed entry)
    from Reach.first) member).2.1
  have known : Seed.Trace lib gas limit ⟨i,x,mem,xs,ans,y,a⟩ ps :=
    ⟨post,hit.2.1,hit.2.2⟩
  cases frame.unique known
  exact ⟨d,member⟩

variable {asm : Assembly α S}

def OnList (asm : Assembly α S) (m : Model α) (pick : Decode α S)
    (items : List (Visit α S)) :=
  ∀ item ∈ items, ∀ p ∈ item.steps, LocalRun asm m pick item.seed.index item.seed.call p

theorem onList_iff (root : Seed.Trace lib fuel depth (rootSeed entry) all) :
    OnList asm m pick (visits lib pick fuel depth (rootSeed entry)) ↔
      Evaluated asm lib pick entry m := by
  constructor
  · intro checked f d i x mem xs post ans y a ps hit p seen
    obtain ⟨n,member⟩ := cover_path root hit
    exact checked _ member p seen
  · intro checked item member p seen
    obtain ⟨reached,post,frame,passed,trace⟩ :=
      visitors root (show Seed.Reached lib pick entry (rootSeed entry) from Reach.first) member
        |>.imp_right And.left
    exact checked _ _ _ _ _ _ _ _ _ _ _ ⟨reached,frame,passed,trace⟩ p seen

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
