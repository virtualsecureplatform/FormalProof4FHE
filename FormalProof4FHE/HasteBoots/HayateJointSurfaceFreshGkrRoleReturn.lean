module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrPairCarry

@[expose] public section
/-! Recover the same role call, concrete wrapper and actual receipt for a deferred lookup. -/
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
def RoleReply {S : Type} (lib : Imports S) (decode₀ : Decode α S)
    (entry : Input α S) (b : Bool) (v : Entry) (result : Datum) :=
  let i := role b v
  ∃ fuel depth x m ys top reply y call ps p receipt,
    VisitedFrame lib decode₀ entry fuel depth i x m ys top reply y call ps ∧
    Occurs ps (lookupBlock b v) p ∧ p.event = some receipt ∧ receipt.answer.value = result

theorem ActionSource.role_reply (source : ActionSource table obj setup w device)
    (reach : Reach (monitored table obj setup w device) (decode table point)
      input (lookupWrapper b input.api.kind) start mem xs ans stop a)
    (eq : ans.value = claims) :
    RoleReply (monitored table obj setup w device) (decode table point)
      input b input.api.kind claims := by
  obtain ⟨i,j,_,_,_,_,_,_,_,_,_,_,_,parent,seen,⟨ev,read,ret,_⟩,allowed,_,_⟩ :=
    source.row_parent reach (by cases b <;> cases input.api <;> decide)
  obtain ⟨b',rfl,rfl,same⟩ := row_outer_arc (reached_variant parent.1) allowed
    (by cases b <;> cases input.api <;> decide)
  have which : b' = b := by
    revert same
    cases b' <;> cases b <;> cases input.api.kind <;> decide
  subst b'
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,ev,parent,seen,read,(congrArg Reply.value ret).trans eq⟩

theorem pair_frame
    (visit : VisitedFrame machine point input fuel depth (lookupWrapper b .direct16) start
      mem xs post ans stop a path)
    (seen : Occurs path (rowEnd (lookupWrapper b .direct16)) p)
    (receipt : p.event = some ev)
    (ret : ev.answer.value = okValue 317 (pickedClaims indices qs targets))
    (clean : machine.cleanup = Parents.discard) :
    ans.value = value pop (okValue 156 (pickedClaims indices qs targets)) := by
  have run := visit.2.2.2
  have out := child_receipt (seen.valid run) seen.pc receipt (k := 21) (d := directPlace b 3)
    (by cases b <;> decide +kernel)
  have next := seen.resume_at (k := directPC b 2) run visit.2.2.1
    (by cases b <;> decide) (by cases b <;> decide +kernel)
  rw [frame_popped visit.2.1,pair_lookup_return clean next (out.trans ret)]

theorem ActionSource.direct_lookup_reply (source : ActionSource table obj setup w device)
    (call : WrapperReturn (monitored table obj setup w device) (decode table point)
      input b origin (okValue 317 (pickedClaims indices qs targets)))
    (single : input.api.kind = .direct16)
    (clean : (monitored table obj setup w device).cleanup = Parents.discard) :
    RoleReply (monitored table obj setup w device) (decode table point)
      input b .direct16 (value pop (okValue 156 (pickedClaims indices qs targets))) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,visit,_,hit,event,ret,_⟩ := call
  rw [←single]
  apply source.role_reply visit.1
  rw [single] at visit hit
  exact pair_frame visit hit event ret clean

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
