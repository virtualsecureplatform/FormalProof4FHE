module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowReach

@[expose] public section
/-! The exact multiplicity bytes in each opening come from that role of the submitted proof. -/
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
open HayateRustCalls (Site Expr)
open HayateLocations (Version)
open NativeTranscript (utf8)
open Wire (Bytes)
open HayateRustGkr (multiplicities expanded childName childContext sourceName)
open WhirProofBytes (Index Vec)
open WhirMultiProof (Raw)
open HayateRustRun (Span)
open HayateRustUllbcCall (Request)
open HayateRustAccepted (Surface)
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
open Parents (Nested)
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open HayateRustUllbcRelocate (push value)
variable {radix : Radix} {other : Other} {b : Bool} {v : Entry}
    {api : Surface} {ys : List Datum} {packet : Datum} {matrix : Vec (Vec Index)}
    {data : Bool → Vec (Vec Index)} {origin middle taken : Heap}
    {r s d len : Nat} {words : LookupTape}
theorem mult_entry
    (visit : VisitedFrame machine point input fuel depth 67 start mem xs post ans stop a path)
    (pc : Occurs path 0 p) : enter 67 mem xs = p.mem ∧ start = p.start := by
  have run := visit.2.2.2
  obtain ⟨before,tail,eq⟩ := List.mem_iff_append.mp pc.member
  cases before using List.reverseRecOn with
  | nil =>
    rw [eq,List.nil_append] at run
    exact (Loop.begins run).2
  | append_singleton pre q =>
    rw [List.append_assoc] at eq
    obtain ⟨valid,moreSteps⟩ := Loop.at_tail (pre := pre) run eq
    have next := (Loop.begins moreSteps).1
    have move := Loop.outgoing_step valid visit.2.1.top (by rw [next];simp)
    rw [next,pc.pc] at move
    have check := List.all_eq_true.mp
      (List.all_eq_true.mp (show rowRegion 67 0 = true from by decide +kernel)
        q.code (List.mem_of_find?_eq_some valid.project)) _ move
    contradiction

theorem ReadMatrix.submitted (source : ActionSource table obj setup w device)
    (init : Started input)
    (info : RowInputs (monitored table obj setup w device) input packet data k radix other)
    (read : ReadMatrix (monitored table obj setup w device) (decode table point) input
      (sessionIndex b) matrix) : matrix = data b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,_,visit,pc,event,_,now,seen⟩ := read
  obtain ⟨before,clock⟩ := mult_entry visit pc
  obtain ⟨which,atIndex,slot⟩ := (source.row_flow init info visit.1).child rfl
  rw [before] at slot
  rw [clock,now] at atIndex
  have same : b = which := by cases b <;> cases which <;> first | rfl | contradiction
  subst which
  obtain ⟨_,args⟩ := prepared_at (pc.valid visit.2.2.2) pc.pc event
  exact slot.unique (info.values b) args seen

theorem CurrentLookup.submitted (source : ActionSource table obj setup w device)
    (init : Started input)
    (info : RowInputs (monitored table obj setup w device) input packet data k radix other)
    (services : LinkMethods (monitored table obj setup w device))
    (run : CurrentLookup (monitored table obj setup w device) (decode table point)
      input (sessionIndex b) words) (quiet : words.Adjacent) :
    words.Linked (countEncoding (data b)) := by
  obtain ⟨m,read,linked⟩ := run.linked source services quiet
  rw [←read.submitted source init info]
  exact linked

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
