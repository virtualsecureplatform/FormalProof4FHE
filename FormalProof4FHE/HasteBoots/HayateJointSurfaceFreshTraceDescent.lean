module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTraceRead

@[expose] public section
/-! Compose reached call windows along a typed chain of private Rust calls. -/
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
inductive Descent : Nat → Nat → Type
  | self (i : Nat) : Descent i i
  | next (f : Focus) {last : Nat} (tail : Descent f.child last) : Descent f.parent last

def Descent.Reached (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (n : Nat) :
    {i j : Nat} → Descent i j → Window → Prop
  | _,_,.self i,z => z.before = [] ∧ z.after = [] ∧ FrameTape machine point input i n z.body
  | _,_,.next f rest,z =>
    ∃ first following, f.Read machine point input n first ∧
      Reached machine point input n rest following ∧
      first.body = following.all ∧ z = first.inside following

theorem Descent.Reached.body {track : Descent i j}
    (seen : Reached machine point input n track sectionAt) :
    FrameTape machine point input j n sectionAt.body := by
  induction track generalizing sectionAt with
  | self => exact seen.2.2
  | next _ _ ih =>
    obtain ⟨_,z,_,rest,_,rfl⟩ := seen
    exact ih (sectionAt := z) rest

theorem Descent.read (track : Descent i j)
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (haveFrame : FrameTape (monitored table obj setup w device) (decode table point)
      input i n us) :
    ∃ z, us = z.all ∧ Reached (monitored table obj setup w device) (decode table point)
      input n track z := by
  induction track generalizing us with
  | self =>
    exact ⟨⟨[],us,[]⟩,by simp [Window.all],rfl,rfl,haveFrame⟩
  | next f rest ih =>
    obtain ⟨outer,eq,first⟩ := f.read boundary ok routing haveFrame
    obtain ⟨inner,join,later⟩ := ih first.childFrame
    exact ⟨outer.inside inner,eq.trans (Window.join join).symm,_,_,first,later,join,rfl⟩

def Descent.startsHere : {i j : Nat} → Descent i j → Prop
  | _,_,.self _ => True
  | _,_,.next f rest =>
    (∃ more, f.orderPlan = ⟨[],[f.letter]⟩ :: more) ∧ startsHere rest

theorem Descent.Reached.first {track : Descent i j}
    (boundary : Cells.Boundary machine) (seen : Reached machine point input n track sectionAt)
    (front : track.startsHere) : sectionAt.before = [] := by
  induction track generalizing sectionAt with
  | self => exact seen.1
  | next _ _ ih =>
    obtain ⟨_,_,early,later,_,rfl⟩ := seen
    simp only [Window.inside,early.initial boundary front.1,ih later front.2,List.nil_append]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
