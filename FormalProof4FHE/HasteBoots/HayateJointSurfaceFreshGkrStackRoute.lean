module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackHandoff

@[expose] public section
/-! Take the helper to preflight on the same accepted route that supplied the job lists. -/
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
set_option maxHeartbeats 8600000
set_option maxRecDepth 86000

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

open NativeRootMessage (Digest)
variable {ids : Fin 4 → Digest}

open Parents (Before)
open HayateRustUllbcHeap renaming Address → Addr
theorem ActionSource.preflight_helper (source : ActionSource table obj setup w device)
    (init : Started input) (small : k ≤ 1024)
    (info : RowInputs (monitored table obj setup w device) input packet data k radix other)
    (stamps : StampOrigin (monitored table obj setup w device) input ids)
    (geom : ProfileWords input.heap (.root (.allocation 0)) (lookupWords b input.api.kind))
    (nums : RotationNumbers (monitored table obj setup w device) (decode table point) input k)
    (extra : SharedRows (monitored table obj setup w device))
    (jobs : JobMethods (monitored table obj setup w device) make (jobSite b input.api.kind))
    (calls : BatchDepth (monitored table obj setup w device) b)
    (service : StackLog (monitored table obj setup w device))
    (storage : JobStorage (monitored table obj setup w device))
    (path₀ : JobRoute (monitored table obj setup w device) (decode table point) input b origin)
    (entry : AlgebraEntry g ℓ tx origin)
    (prior : Before (monitored table obj setup w device) (algebraFor input.api.kind) 29 origin mem) :
    ∃ root ptr, tx ≠ root ∧
      HelperAt input.api.kind 2 (lookupLayers b k + 1) root ptr mem := by
  obtain ⟨m,t,start,first,second⟩ := path₀
  have params := source.wrapper_param info stamps geom start
  have outer := source.row_wrapper init info start
  obtain ⟨_,_,mid₀,_⟩ := RowArgument.comparisons info.storage info.entry.fixed outer first
  obtain ⟨_,_,live,_⟩ := outer
  have count (stack : input.api.kind ≠ .direct16) : m (.localSlot (digitReg b 5)) = .bits k := by
    have same : lookupWrapper b input.api.kind = stackFrame b := by
      cases v : input.api.kind <;> cases b <;> first | rfl | contradiction
    rw [same] at start
    exact start.stack_gates info.entry info.prelude info.digits nums
  obtain ⟨_,_,apart₀,view⟩ := params.handoff info.storage extra jobs calls service storage small
    info.single count live mid₀ first second entry.txRef
  exact entry.flight_helper info.storage extra view apart₀ prior

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
