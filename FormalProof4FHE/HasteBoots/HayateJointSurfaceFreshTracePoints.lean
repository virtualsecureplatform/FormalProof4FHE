module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTraceCyclic

@[expose] public section
/-! Recover the actual challenge call inside each direct or batched accumulator and input transcript. -/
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
open Caller.Messages (turnList)
variable {frames : Fin total → Window} {raw : RoleTokens}
    {span : HayateRustRun.Span α (State α T)}
structure PointRead (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (n : Nat) (us : List Token) (z : Window) : Prop where
  all : us = z.all
  pointFrame : FrameTape machine point input 51 n z.body

theorem point_inside (track : Descent i 51)
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (body : FrameTape (monitored table obj setup w device) (decode table point)
      input i n us) (pre post : List Token) :
    ∃ z, PointRead (monitored table obj setup w device) (decode table point)
      input n (pre ++ (us ++ post)) z := by
  obtain ⟨z,eq,read⟩ := track.read boundary ok routing body
  exact ⟨(⟨pre,us,post⟩ : Window).inside z,(Window.join (outer := ⟨pre,us,post⟩) eq).symm,read.body⟩

theorem Visitor.Sequence.accumulator
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (seq : Sequence (monitored table obj setup w device) (decode table point)
      input .rotation 0 total us frames) (i : Fin total) :
    ∃ z, PointRead (monitored table obj setup w device) (decode table point)
      input 0 (frames i).before z := by
  have seen := seq.read i
  change Descent.Reached _ _ _ 0 (.next .rotation monoTrack) _ at seen
  obtain ⟨x,y,first,_,_,eq⟩ := seen
  obtain ⟨pre,body,early,reached⟩ := first.cyclic_before boundary
  rw [eq,Window.inside,early,List.append_assoc]
  exact point_inside cyclicTrack boundary ok routing reached pre y.before

theorem Visitor.Sequence.input_point
    (seq : Sequence machine point input .known 1 total us frames) (i : Fin total) :
    PointRead machine point input 1 (frames i).all (frames i) :=
  ⟨rfl,seq.reader_frame i⟩

theorem ReaderRole.cyclic_point
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (run : ReaderRole (monitored table obj setup w device) (decode table point)
      input true parts) (one : input.api.kind = .direct16) :
    ∃ z, PointRead (monitored table obj setup w device) (decode table point)
      input 0 parts.lead z := by
  cases run with
  | @singleRotation p x y _ raw _ _ =>
    obtain ⟨body,post,eq,frame⟩ := raw.cyclic boundary one
    change ∃ z, PointRead _ _ _ 0 (p.lead ++ y.before) z
    rw [eq,List.append_assoc]
    exact point_inside cyclicTrack boundary ok routing frame [] (post ++ y.before)
  | fused eq => rw [one] at eq; contradiction
  | prefixed eq => rw [one] at eq; contradiction

theorem ReaderRole.known_point
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (run : ReaderRole (monitored table obj setup w device) (decode table point)
      input false parts) (one : input.api.kind = .direct16) :
    ∃ z, PointRead (monitored table obj setup w device) (decode table point)
      input 1 parts.digits z := by
  cases run with
  | @singleKey p _ _ raw _ _ =>
    obtain ⟨pre,body,eq,frame⟩ := raw.known_direct boundary one
    change ∃ z, PointRead _ _ _ 1 p.digits z
    rw [eq]
    simpa only [List.append_nil] using point_inside inputTrack boundary ok routing frame pre []
  | batchKey => contradiction

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
