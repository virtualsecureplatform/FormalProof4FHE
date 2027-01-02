module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrInnerFrame

@[expose] public section
/-! Recover the enclosing lookup wrapper, its incoming algebra path and the exact reply in the same session. -/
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
def WrapperReturn (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (b : Bool) (origin : Heap) (result : Datum) :=
  let i := lookupWrapper b input.api.kind
  let j := innerVerifier input.api.kind
  ∃ fuel depth x m ys top reply y call ps p receipt,
    VisitedFrame machine point input fuel depth i x m ys top reply y call ps ∧
    (written x).closed.length = sessionIndex b ∧
    Occurs ps (rowEnd i) p ∧ p.event = some receipt ∧ receipt.answer.value = result ∧
    Nested machine i (rowEnd i) j (enter i m ys) (enter j receipt.taken receipt.request.values) ∧
    Nested machine j (rowEnd j) (algebraFor input.api.kind)
      (enter j receipt.taken receipt.request.values) origin

theorem ActionSource.wrapper_return (source : ActionSource table obj setup w device)
    (init : Started input)
    (info : RowInputs (monitored table obj setup w device) input packet data k radix other)
    (reached : Reach (monitored table obj setup w device) (decode table point)
      input (algebraFor input.api.kind) start mem xs ans stop a)
    (now : (written start).closed.length = sessionIndex b)
    (res : ans.value = value pop (algebraResult trials pt (pickedClaims indices qs targets))) :
    WrapperReturn (monitored table obj setup w device) (decode table point) input b
      (enter (algebraFor input.api.kind) mem xs)
      (value pop (value pop (innerResult input.api.kind pt (pickedClaims indices qs targets)))) := by
  obtain ⟨i,j,_,_,_,_,_,_,_,_,_,_,_,inner,hit,⟨_,receipt,eq,_⟩,allowed,tick,second⟩ :=
    source.row_parent reached (by cases input.api <;> decide)
  obtain ⟨live,site⟩ := row_algebra_arc allowed (by cases input.api.kind <;> decide)
  obtain ⟨_,dest,_⟩ := (source.row_flow init info inner.1).inner live
  have middle := (tick (.inr (.inl live))).symm.trans now
  obtain ⟨rfl,_⟩ := site _ dest
  subst i
  have ret := inner_frame inner hit receipt ((congrArg Reply.value eq).trans res) info.storage.clean
  obtain ⟨i,j,_,_,_,_,_,_,_,_,_,_,_,parent,seen,⟨ev,read,ans,entry⟩,allowed,tick,first⟩ :=
    source.row_parent inner.1 (by cases input.api <;> decide)
  obtain ⟨live,site⟩ := row_inner_arc allowed live
  obtain ⟨role₀,dest,when₀,_⟩ := (source.row_flow init info parent.1).wrapper live
  obtain rfl := session_eq (when₀.symm.trans ((tick (.inl live)).symm.trans middle))
  obtain ⟨rfl,_⟩ := site _ _ dest
  subst i
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,ev,parent,when₀,seen,read,(congrArg Reply.value ans).trans ret,?_⟩
  rw [entry]
  exact ⟨first,second⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
