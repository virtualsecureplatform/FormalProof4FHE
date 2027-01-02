module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTraceDescent

@[expose] public section
/-! Recover both direct-mode product invocations from their role transcript fields. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustCalls (Call Value Target)
open HayateRustMir (events Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustFlow (Follows Event Plan Stage)
open HayateRustRun (Line Across Effects)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateRustTokens (Token)

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Erasure (Base State watch written)
open Logged (Router)
variable {α T : Type} {i j n k l fuel depth : Nat} {a c : Call α}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop mid : State α T}
    {target : Target} {name : String} {em : Emission α (Base T)}
    {ts es : List (Line α (State α T))} {q : Line α (State α T)}
    {machine : Imports (State α T)} {us vs : List Token}
variable {point : Decode α (State α T)} {input : Input α (State α T)}
    {path : List (Passage (State α T))} {p : Passage (State α T)} {ref : SiteRef}
    {mem post : Heap} {xs : List Datum} {ans : Reply} {ev : Receipt}
open HayateRustSeries (flatten)
variable {plan : HayateRustFlow.Plan} {g : Visitor}
    {total transcript : Nat} {tail : List Datum}
    {select : Nat → Bool}
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
variable {v : Entry} {b : Bool} {packet : Datum} {radix : Radix} {other : Other}
    {pin : Nat} {parts : RoleTokens} {sites : RoleSites}
variable {f : Focus} {sectionAt inner outer : Window}
def directParent (b : Bool) := if b then 8 else 9
def directAt (b : Bool) := if b then 145 else 153

set_option maxHeartbeats 24000000 in
theorem direct_product_site (b : Bool) :
    let i := role b .direct16
    let l := (roleSites b .direct16).product
    Located i l (directAt b) ∧ ((library i).sites l).target = .body (directParent b) ∧ l ≠ 0 := by
  cases b <;> exact ⟨by decide +kernel,rfl,by decide⟩

def RoleChild (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (b : Bool) (v : Entry) (lab pc i : Nat) (ops : List Token) :=
  ∃ fuel depth start mem xs post ans stop a path q p ev d m c ps,
    VisitedFrame machine point input fuel depth (role b v) start mem xs post ans stop a path ∧
    q ∈ frameEvents point (role b v) a path ∧ q.letter = lab ∧ q.data.start = p.start ∧
    Occurs path pc p ∧ p.event = some ev ∧
    VisitedFrame machine point input fuel d i p.start ev.taken ev.request.values m ev.answer p.stop c ps ∧
    ops = issued (sessionIndex b) p.start p.stop

theorem RoleChild.tape (child : RoleChild machine point input b v l j i us) :
    FrameTape machine point input i (sessionIndex b) us := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,visit,ops⟩ := child
  exact ⟨_,_,_,_,_,_,_,_,_,_,visit,ops⟩

theorem RecordedRole.shared_child (boundary : Cells.Boundary machine)
    (run : RecordedRole machine point input b parts) (one : input.api.kind = .direct16) :
    RoleChild machine point input b .direct16 (roleSites b .direct16).product (directAt b)
      (directParent b) parts.shared := by
  obtain ⟨_,_,_,_,_,_,_,_,a,path,visit,valid,rfl⟩ := run
  rw [one] at visit valid ⊢
  let es := frameEvents point (role b .direct16) a path
  let cuts := sections (roleSites b .direct16) es
  obtain ⟨loc,link,nonzero⟩ := direct_product_site b
  have live := (section_members (roleSites b .direct16) es).2.2.2.1
  obtain ⟨q,seen,num,eq⟩ := valid.2.2.2.1.event live nonzero (sessionIndex b)
  have absent : cuts.weights.hit = none := by
    have h := valid.2.2.1
    rw [show (roleSites b .direct16).weights = 0 by cases b <;> rfl,Cut.Valid,
      ite_eq_left rfl] at h
    exact h.2
  have empty (n : Nat) : cuts.weights.tokens n = [] := by
    rw [Cut.tokens,absent]
    rfl
  change RoleChild _ _ _ _ _ _ _ _ (cuts.tokens (sessionIndex b) _).shared
  simp only [Sections.tokens,empty,absent,Option.isSome_none,Bool.false_eq_true,
    ite_false,List.nil_append]
  rw [eq]
  rw [←num] at loc link
  obtain ⟨_,_,_,_,_,hit,event,_,data,child⟩ := child_at_event boundary visit seen loc link
  exact ⟨_,_,_,_,_,_,_,_,_,_,q,_,_,_,_,_,_,visit,seen,num,by rw [data]; rfl,
    hit,event,child,by rw [data]; rfl⟩

theorem RecordedRole.shared_direct (boundary : Cells.Boundary machine)
    (run : RecordedRole machine point input b parts) (one : input.api.kind = .direct16) :
    FrameTape machine point input (directParent b) (sessionIndex b) parts.shared :=
  (run.shared_child boundary one).tape

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
