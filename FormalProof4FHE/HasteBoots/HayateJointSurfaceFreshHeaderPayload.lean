module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderInstalled

@[expose] public section
/-! Recover the serialized bytes from the request and heap at the actual successful call. -/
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
open Caller.Accounting (spent spent_append)
open Caller.Messages (Gap HeaderBlock marks parentTokens marks_append parent_append)
variable {parts : RoleTokens} {ver : Version} {plan : HayateRustFlow.Plan} {label₀ : Bytes}
    {title : String} {tag : Erasure.Note α} {text₀ : Bytes}
    {e : Line α (State α T)} {f : Passage (State α T)} {z : Window}
open HayateRustFlow (Accepts)
variable {idx budget m : Nat} {level : Extent} {st : Erasure.Tape}
open Cells (Output Choice)
variable {ad : StatementAdapters} {r₀ : RosterMethods} {reader : PortReader α}
    {checker : PureFn} {svc : LinkServices α T} {x : Base T} {req : Request}
variable {ops : List Token} {test : List Token → Prop}
    {label₁ : Bytes} {payload : Option Bytes} {name₀ : String} {schedule : InitialSchedule}
variable {writer₀ : HeaderWriter} {site₀ : HeaderSite}

def HeaderArgs (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (i j n : Nat) (taken : Heap) (args : List Datum) :=
  ∃ fuel depth start mem xs post ans stop a path p ev,
    VisitedFrame machine point input fuel depth i start mem xs post ans stop a path ∧
    Occurs path j p ∧ p.event = some ev ∧
    machine.foreign i j p.start ev.taken ev.request = some (ev.answer,p.stop) ∧
    (written p.start).closed.length = n ∧ taken = ev.taken ∧ args = ev.request.values

def HeaderCells (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (b : Bool) (taken : Heap) (args : List Datum) :=
  let h := headerSite b input.api.kind
  HeaderArgs machine point input h.site.1 h.site.2 (sessionIndex b) taken args

theorem HeaderCall.decoded (call : HeaderCall machine point input b us)
    (methods₀ : HeaderMethods machine writer₀) :
    let h := headerSite b input.api.kind
    ∃ m args bs, HeaderCells machine point input b m args ∧
      writer₀ h m args = some bs ∧ us = [.append (utf8 h.heading) bs] := by
  have site₀ := header_site b input.api.kind
  generalize eq : headerSite b input.api.kind = h at site₀ ⊢
  unfold HeaderCall at call
  have first : h.site.1 = headerMethod b input.api.kind := congrArg Prod.fst site₀
  have second : h.site.2 = headerPC b input.api.kind := congrArg Prod.snd site₀
  rw [←first,←second] at call
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,ev,visit,here,event,sent,now,rfl⟩ := call
  have published := methods₀ h _ _ _ _ _ sent
  rw [now] at published
  obtain ⟨data,read,issued₀⟩ := published
  refine ⟨_,_,_,?_,read,issued₀⟩
  rw [HeaderCells,eq]
  exact ⟨_,_,_,_,_,_,_,_,_,_,p,ev,visit,here,event,sent,now,rfl,rfl⟩

def EncodedHeader (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (b : Bool) (writer₀ : HeaderWriter) (data : Bytes) :=
  ∀ m args bs, HeaderCells machine point input b m args →
    writer₀ (headerSite b input.api.kind) m args = some bs → bs = data

theorem EncodedHeader.published (encoded : EncodedHeader machine point input b writer₀ text₀)
    (methods₀ : HeaderMethods machine writer₀) :
    PublishedAt machine point input b (headerSite b input.api.kind).heading text₀ := by
  intro us hit
  obtain ⟨m,args,bs,cells,read,rfl⟩ := hit.decoded methods₀
  rw [encoded m args bs cells read]


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
