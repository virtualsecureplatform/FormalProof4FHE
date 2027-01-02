module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSlotExact

@[expose] public section
/-! Compute the exact stacked registry width from the basis used by the same source wrapper. -/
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

variable {tx ℓ : Nat} {g : AlgebraArgs} {rows : List Datum}

theorem ActionSource.stacked_registry (source : ActionSource table obj setup w device)
    (init : Started input)
    (info : RowInputs (monitored table obj setup w device) input packet data k radix other)
    (route : JobRoute (monitored table obj setup w device) (decode table point) input b post)
    (service : CountServices (monitored table obj setup w device) radix)
    (plan : BasisPlan radix other) (stacked : input.api.kind ≠ .direct16) :
    SliceSize 3 (basisSlots b) post := by
  obtain ⟨m,t,start,first,second⟩ := route
  obtain ⟨_,_,live,_,_⟩ := source.row_wrapper init info start
  have parent : lookupWrapper b input.api.kind = stackFrame b := by
    cases h : input.api.kind <;> cases b <;> first | rfl | contradiction
  have inner : innerVerifier input.api.kind = 22 := by
    cases h : input.api.kind <;> first | rfl | contradiction
  have final : algebraFor input.api.kind = 24 := by
    cases h : input.api.kind <;> first | rfl | contradiction
  rw [parent] at start live first
  rw [inner,show rowEnd (stackFrame b) = stackPC b 122 by cases b <;> rfl] at first
  rw [inner,final] at second
  have receiver := start.basis info.entry info.prelude plan service.basis
  have size := service.slots.submitted info.prelude plan info.storage service.virtual live receiver first
  exact service.vectors.exact_registry size second

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
