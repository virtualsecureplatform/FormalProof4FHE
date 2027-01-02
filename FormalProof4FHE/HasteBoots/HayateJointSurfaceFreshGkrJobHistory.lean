module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrJobChild

@[expose] public section
/-! Relate an actual inner call to its caller before the next lookup session can begin. -/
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

theorem ActionSource.row_parent (source : ActionSource table obj setup w device)
    (seen : Reach (monitored table obj setup w device) (decode table point)
      input d start mem xs ans stop a) (initial : input.api.id ≠ d) :
    ∃ i j m ys x₀ ans₀ y₀ a₀ fuel depth post ps p,
      VisitedFrame (monitored table obj setup w device) (decode table point)
        input fuel depth i x₀ m ys post ans₀ y₀ a₀ ps ∧
      Occurs ps j p ∧ (∃ e, p.event = some e ∧ e.answer = ans ∧
        enter d e.taken e.request.values = enter d mem xs) ∧
      rowAllowed i j d = true ∧
      (i ∈ rowOuter ∨ i ∈ rowInner ∨ i ∈ rowAlgebra →
        (written start).closed.length = (written x₀).closed.length) ∧
      Nested (monitored table obj setup w device) i j d (enter i m ys) (enter d mem xs) := by
  cases seen with
  | first => contradiction
  | @child fuel depth i k x y mem post xs ans a ps p ref ev parent frame pass path member
      called link event =>
    have seen : Occurs ps p.number p := ⟨member,rfl⟩
    have valid := seen.valid path
    obtain ⟨ev',hit,recorded,_⟩ := valid.real frame.top link called
    cases Option.some.inj (hit.symm.trans event)
    have got := valid.called
    rw [hit] at got
    obtain ⟨⟨dest,unwind,term⟩,call⟩ := got.visible
    have coded := coherent frame.top valid.hit term
    obtain ⟨result,_,_,arity⟩ := private_call coded call.prepared (reports coded recorded) link
    have target := (resolved i p.number call.prepared).symm.trans result
    have visit : VisitedFrame (monitored table obj setup w device) (decode table point)
        input fuel depth i x mem xs post ans y a ps := ⟨parent,frame,pass,path⟩
    have inFrame : (⟨ref.letter,true,markAt (decode table point) i a p⟩ :
        Line α (State α T)) ∈ frameEvents (decode table point) i a ps :=
      List.mem_flatMap.mpr ⟨_,List.mem_flatMap.mpr ⟨_,member,called⟩,List.mem_cons_self⟩
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,visit,seen,⟨_,hit,rfl,rfl⟩,
      row_allowed frame.top valid.hit term target,
      fun active => source.inner_time visit inFrame (row_quiet active) rfl,p.mem,seen.prefix_run path,
      _,_,_,_,_,_,_,valid.hit,term,valid.localRun,call.prepared,arity,rfl⟩

theorem ActionSource.row_link (source : ActionSource table obj setup w device)
    (seen : Reach (monitored table obj setup w device) (decode table point)
      input d start mem xs ans stop a) (initial : input.api.id ≠ d) :
    ∃ i j m ys x₀ ans₀ y₀ a₀,
      Reach (monitored table obj setup w device) (decode table point)
        input i x₀ m ys ans₀ y₀ a₀ ∧ rowAllowed i j d = true ∧
      (i ∈ rowOuter ∨ i ∈ rowInner ∨ i ∈ rowAlgebra →
        (written start).closed.length = (written x₀).closed.length) ∧
      Nested (monitored table obj setup w device) i j d (enter i m ys) (enter d mem xs) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,visit,_,_,link,tick,nested⟩ :=
    source.row_parent seen initial
  exact ⟨_,_,_,_,_,_,_,_,visit.1,link,tick,nested⟩

theorem session_eq {solo : Bool} (same : sessionIndex b = sessionIndex solo) : b = solo := by
  cases b <;> cases solo <;> first | rfl | contradiction

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
