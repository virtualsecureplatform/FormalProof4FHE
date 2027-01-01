module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowDescent

@[expose] public section
/-! Track every reachable caller from the forwarded proof and its original session clock. -/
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
theorem ActionSource.row_flow (source : ActionSource table obj setup w device)
    (init : Started input)
    (info : RowInputs (monitored table obj setup w device) input packet data k radix other)
    (reached : Reach (monitored table obj setup w device) (decode table point)
      input i start mem xs ans stop a) :
    RowFlow input.api packet data i (written start).closed.length (enter i mem xs) := by
  induction reached with
  | first => exact RowFlow.initial
  | @child fuel depth i d x y mem post xs ans a ps p ref ev parent frame pass path member
      called link event ih =>
    have visit : VisitedFrame (monitored table obj setup w device) (decode table point)
        input fuel depth i x mem xs post ans y a ps := ⟨parent,frame,pass,path⟩
    have occurrence : Occurs ps p.number p := ⟨member,rfl⟩
    have valid := occurrence.valid path
    obtain ⟨ev',hit,recorded,_⟩ := valid.real frame.top link called
    cases Option.some.inj (hit.symm.trans event)
    have got := valid.called
    rw [hit] at got
    obtain ⟨⟨dest,unwind,term⟩,call⟩ := got.visible
    have coded := coherent frame.top valid.hit term
    obtain ⟨result,_,_,arity⟩ := private_call coded call.prepared (reports coded recorded) link
    have target := (resolved i p.number call.prepared).symm.trans result
    have seen : (⟨ref.letter,true,markAt (decode table point) i a p⟩ :
        Line α (State α T)) ∈ frameEvents (decode table point) i a ps :=
      List.mem_flatMap.mpr ⟨_,List.mem_flatMap.mpr ⟨_,member,called⟩,List.mem_cons_self⟩
    refine ih.descend info parent (row_allowed frame.top valid.hit term target)
      ⟨_,occurrence.prefix_run path,_,_,_,_,_,_,_,valid.hit,term,valid.localRun,
        call.prepared,arity,rfl⟩ ?_ ?_
    · intro b atRole block
      subst i
      have tag : label (role b input.api.kind) p.number = some ref :=
        marked valid frame.top called
      rw [block] at tag
      exact source.role_time init visit seen (row_label tag)
    intro active
    exact source.inner_time visit seen (row_quiet active) rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
