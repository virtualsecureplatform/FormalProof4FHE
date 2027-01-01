module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTraceReaderFields

@[expose] public section
/-! Select a reached point or zero reader inside every indexed callback. -/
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
def Visitor.reader : Visitor → Nat
  | .known => 51
  | _ => 25

def Visitor.track : (g : Visitor) → Descent g.callback g.reader
  | .rotation => .next .rotation monoTrack
  | .extract => .next .extract (.self 25)
  | .known => .next .known inputTrack

theorem Visitor.Callback.tape
    (call : Callback machine point input g k transcript tail span) (n : Nat) :
    FrameTape machine point input g.callback n (issued n span.start span.stop) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,visit,_⟩ := call
  exact ⟨_,_,_,_,_,_,_,_,_,_,visit,rfl⟩

structure Visitor.Sequence (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (g : Visitor) (n total : Nat) (us : List Token)
    (frames : Fin total → Window) : Prop where
  indexed : ∃ pin, ∀ i, ∃ span,
    Callback machine point input g i.val (atTranscript pin g) g.extra span ∧
    HasReader machine point input n g.track (issued n span.start span.stop) (frames i)
  all : us = flatten (fun i => (frames i).all)

theorem Visitor.Traversal.sequence
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (seen : Traversal (monitored table obj setup w device) (decode table point)
      input g n total us) :
    ∃ frames, Sequence (monitored table obj setup w device) (decode table point)
      input g n total us frames := by
  obtain ⟨pin,spans,calls,eq⟩ := seen
  choose frames split reached using fun i => g.track.read boundary ok routing ((calls i).tape n)
  refine ⟨frames,⟨pin,fun i => ⟨spans i,calls i,split i,reached i⟩⟩,?_⟩
  rw [eq]
  exact congrArg flatten (funext split)

theorem Visitor.Sequence.read (run : Sequence machine point input g n total us frames)
    (i : Fin total) : Descent.Reached machine point input n g.track (frames i) := by
  obtain ⟨_,query⟩ := run.indexed
  obtain ⟨_,_,_,path⟩ := query i
  exact path

theorem Visitor.Sequence.reader_frame (run : Sequence machine point input g n total us frames)
    (i : Fin total) : FrameTape machine point input g.reader n (frames i).body :=
  (run.read i).body

def Window.stream (z : Window) := z.body ++ z.after

theorem Visitor.Sequence.ordered (run : Sequence machine point input g n total us frames) :
    us = turnList (fun i => (frames i).before) (fun i => (frames i).stream) := run.all

theorem Visitor.Sequence.no_pad
    (boundary : Cells.Boundary machine)
    (run : Sequence machine point input .extract n total us frames)
    (i : Fin total) : (frames i).before = [] :=
  (run.read i).first boundary ⟨⟨_,rfl⟩,trivial⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
