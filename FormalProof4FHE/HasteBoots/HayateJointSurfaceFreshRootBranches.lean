module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRootSites

@[expose] public section
/-! Recover the complete batch result path and the actual states along it. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n k l dst fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S} {s : Surface}
    {x y : S} {mem post first after : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {v : Entry}
open Parents (Before)
open Loop (Incoming uniqueFrom)
open Loop.Wiring.Prelude (Transition)
variable {back : Incoming}
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcExit (readBits)
open HayateRustUllbcHeap renaming Address → Addr
open Loop.Wiring.Prelude (Walk)
open Parents (batchPrior walk_kept Foreign)
open Loop.Wiring (Kept Outer)
variable {slot ty yes : Nat}
open Parents (Front atCell Seed)
open HayateRustUllbcRelocate (value push)
variable {packet ident : Datum} {idx : Nat}
open Loop.Wiring (Wired)
open HayateRustUllbcCall (Request)
variable {ptr : Addr} {req : Request}
open Cells (Services Choice)
open Erasure (State Base instrument)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open Loop.Wiring.Prelude (Radix Other)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {svc : Services α T}
    {radix : Radix} {other : Other} {start stop : State α T}
variable {note : Erasure.Annotation α T} {func : PureFn}
open HayateRustVerifiers (role)
open Loop (overwrite)
open Loop.Wiring.Prelude (observedSlot)
variable {b : Bool} {last mid : Heap}
variable {site : BatchSite} {refs : List Datum} {output err : Datum}

set_option maxHeartbeats 190000000 in
theorem batch_path (boundary : Cells.Boundary lib)
    (visit : VisitedFrame lib pick entry fuel depth site.path.method x mem xs post ans y a ps) :
    ∃ p, Occurs ps site.path.extract p := by
  have top := visit.2.1.top
  cases site
  · obtain ⟨_,later⟩ := required_visit (j := 396) (l := 15) boundary visit rfl (by decide +kernel)
    exact later.cross visit.2.2.2 (zone := BatchSite.fused.region) (by decide +kernel) top rfl rfl
  · obtain ⟨_,later⟩ := required_visit (j := 545) (l := 20) boundary visit rfl (by decide +kernel)
    exact later.cross visit.2.2.2 (zone := BatchSite.prefixed.region) (by decide +kernel) top rfl rfl
  · obtain ⟨_,later⟩ := required_visit (j := 385) (l := 15) boundary visit rfl (by decide +kernel)
    exact later.cross visit.2.2.2 (zone := BatchSite.switching.region) (by decide +kernel) top rfl rfl

structure BatchSite.Stages (site : BatchSite) (lib : Imports S)
    (base m₁ m₂ m₃ m₄ m₅ m₆ : Heap) : Prop where
  reached : Before lib site.path.method site.path.collect base m₁
  call : Transition lib site.path.method site.path.collect m₁ m₂
  adjust : Transition lib site.path.method site.path.adjust m₂ m₃
  branch : Transition lib site.path.method site.path.branch m₃ m₄
  inspect : Transition lib site.path.method site.path.inspect m₄ m₅
  extract : Transition lib site.path.method site.path.extract m₅ m₆

set_option maxHeartbeats 120000000 in
theorem batch_stages (boundary : Cells.Boundary lib)
    (visit : VisitedFrame lib pick entry fuel depth site.path.method x mem xs post ans y a ps) :
    ∃ p q, Occurs ps site.path.collect p ∧ Occurs ps site.path.extract q ∧
      ∃ w m, site.Stages lib (enter site.path.method mem xs) p.mem p.after w m q.mem q.after := by
  have top := visit.2.1.top
  have run := visit.2.2.2
  obtain ⟨q,endSeen⟩ := batch_path (site := site) boundary visit
  have cert : uniqueFrom site.path.method site.prior = true := by cases site <;> decide +kernel
  obtain ⟨m,p₄,hm,_⟩ := endSeen.previous (j := site.path.inspect) run cert top
    (by cases site <;> decide) (by cases site <;> rfl)
  obtain ⟨w,p₃,hw,_⟩ := p₄.previous (j := site.path.branch) run cert top
    (by cases site <;> decide) (by cases site <;> rfl)
  obtain ⟨v,p₂,hv,_⟩ := p₃.previous (j := site.path.adjust) run cert top
    (by cases site <;> decide) (by cases site <;> rfl)
  obtain ⟨p,p₁,hp,_⟩ := p₂.previous (j := site.path.collect) run cert top
    (by cases site <;> decide) (by cases site <;> rfl)
  refine ⟨p,q,p₁,endSeen,w.mem,m.mem,?_,p₁.move run,?_,?_,?_,endSeen.move run⟩
  · obtain ⟨pre,tail,eq⟩ := List.mem_iff_append.mp p₁.member
    exact ⟨_,_,_,_,_,_,_,run,pre,p,tail,eq,p₁.pc,rfl,rfl⟩
  · rw [hp,←hv]
    exact p₂.move run
  · rw [←hw]
    exact p₃.move run
  · rw [←hm]
    exact p₄.move run

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
