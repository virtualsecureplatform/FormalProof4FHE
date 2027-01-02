module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSharedDistinct

@[expose] public section
/-! Recover the wrapper identity and the form allocation from the same reached lookup frame. -/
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

theorem ActionSource.row_wrapper (source : ActionSource table obj setup w device)
    (init : Started input)
    (info : RowInputs (monitored table obj setup w device) input packet data k radix other)
    (reached : AtEntry (monitored table obj setup w device) (decode table point)
      input (lookupWrapper b input.api.kind) origin) :
    RowArgument (lookupWrapper b input.api.kind) packet (decompositionAddr input.api b) origin := by
  obtain ⟨_,_,_,_,_,_,reach,rfl⟩ := reached
  obtain ⟨b',same,_,st⟩ := (source.row_flow init info reach).wrapper
    (by cases b <;> cases input.api <;> decide)
  have eq : b' = b := by
    revert same
    cases b' <;> cases b <;> cases input.api.kind <;> decide
  subst b'
  exact st

theorem ActionSource.shared_forms (source : ActionSource table obj setup w device)
    (init : Started input)
    (info : RowInputs (monitored table obj setup w device) input packet data k radix other)
    (route : JobRoute (monitored table obj setup w device) (decode table point) input b post)
    (methods : JobMethods (monitored table obj setup w device) make (jobSite b input.api.kind))
    (stable : StableJobs make) (cost : CostContract (monitored table obj setup w device) radix)
    (entry : AlgebraEntry g ℓ tx post)
    (forms : FullRequests 5 rows post) : SharedForms tx rows post := by
  obtain ⟨_,_,start,first,second⟩ := route
  exact transmitted_forms methods stable info.storage (cost.jobs info.storage.clean)
    info.entry.fixed (source.row_wrapper init info start) first second entry.txRef forms

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
