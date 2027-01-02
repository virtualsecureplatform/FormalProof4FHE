module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrInnerReturn

@[expose] public section
/-! Pop an algebra reply through its real caller and identify the value stored on return. -/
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
variable {make : JobBuilder} {js : JobSite}

open HayateRustUllbcRelocate (pop map_eq)
open Loop.Wiring.Prelude (okValue)
variable {inner : Heap} {claims : Datum} {trials pt : List Datum}
variable {indices qs targets : List Datum}
theorem frame_popped {S : Type} {lib : Imports S} {x y : S}
    (frame : Frame lib fuel depth i x mem xs post ans y) :
    ans.value = value pop (post (.localSlot 0)) := by
  have present := HayateRustUllbcBranchReads.present (reply_iff.mp frame.returned).1
  rw [present,HayateRustUllbcRelocate.back]

def innerResult (v : Entry) (pt : List Datum) (claims : Datum) :=
  match v with
  | .direct16 => okValue 317 claims
  | _ => okValue 367 (.vector pt)

theorem inner_frame
    (visit : VisitedFrame machine point input fuel depth (innerVerifier v) start mem xs
      post ans stop a path)
    (hit : Occurs path (rowEnd (innerVerifier v)) p)
    (receipt : p.event = some ev)
    (res : ev.answer.value = value pop (algebraResult trials pt (pickedClaims indices qs targets)))
    (clean : machine.cleanup = Parents.discard) :
    ans.value = value pop (value pop (innerResult v pt (pickedClaims indices qs targets))) := by
  obtain ⟨_,frame,pass,run⟩ := visit
  rw [frame_popped frame]
  have moved : ev.answer.value = algebraResult (trials.map (value pop)) (pt.map (value pop))
      (pickedClaims (indices.map (value pop)) (qs.map (value pop)) (targets.map (value pop))) := by
    simp only [res,algebraResult,pickedClaims,okValue,value,map_eq,List.map_cons,List.map_nil]
  cases v
  · have next := hit.resume_at (k := 2) run pass (by decide) (by decide +kernel)
    obtain ⟨_,call⟩ := receipt_inner (k := 23) (d := 12) (hit.valid run) hit.pc receipt
      (by decide +kernel)
    rw [direct_lookup_return clean next (call.stored.trans moved)]
    simp only [innerResult,pickedClaims,okValue,value,map_eq,List.map_cons,List.map_nil]
  all_goals
    have next := hit.resume_at (k := 36) run pass (by decide) (by decide +kernel)
    obtain ⟨_,call⟩ := receipt_inner (k := 24) (d := 56) (hit.valid run) hit.pc receipt
      (by decide +kernel)
    rw [stacked_lookup_return clean next (call.stored.trans moved)]
    simp only [innerResult,okValue,value,map_eq,List.map_cons,List.map_nil]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
