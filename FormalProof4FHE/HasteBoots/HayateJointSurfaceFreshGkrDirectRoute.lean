module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrDirectHandoff

@[expose] public section
/-! Select the direct proof row from the caller that led to the current algebra invocation. -/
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
variable {build₀ : RegistryBuilders}
def DirectRootCount (api : Surface) (packet : Datum) (b : Bool) :=
  api.kind = .direct16 → ∀ m : Heap, ∀ ℓ, m (.allocation ℓ) = packet →
    ∃ rows : List Datum, (borrowAddr api b ℓ).load m = some (.vector rows) ∧ rows.length = rootLength b

theorem ActionSource.direct_registry (source : ActionSource table obj setup w device)
    (init : Started input)
    (info : RowInputs (monitored table obj setup w device) input packet data k radix other)
    (stamps : StampOrigin (monitored table obj setup w device) input ids)
    (geom : ProfileWords input.heap (.root (.allocation 0)) (lookupWords b input.api.kind))
    (nums : RotationNumbers (monitored table obj setup w device) (decode table point) input k)
    (extra : SharedRows (monitored table obj setup w device))
    (jobs : JobMethods (monitored table obj setup w device) make (jobSite b input.api.kind))
    (calls : RegistryMethods (monitored table obj setup w device) build₀)
    (valid : build₀.Valid) (roots : DirectRootCount input.api packet b)
    (path₀ : JobRoute (monitored table obj setup w device) (decode table point) input b origin)
    (one : input.api.kind = .direct16) : SliceSize 3 (basisSlots b) origin := by
  obtain ⟨m,t,start,first,second⟩ := path₀
  have params := source.wrapper_param info stamps geom start
  obtain ⟨ℓ,tx,live,cell,ptr⟩ := source.row_wrapper init info start
  obtain ⟨rows,loaded,len⟩ := roots one m ℓ cell
  have tag : decompositionType input.api = 79 := by
    cases eq : input.api <;> rw [eq] at one <;> first | rfl | contradiction
  rw [borrowAddr,tag] at loaded
  rw [one] at start live ptr params first second jobs
  have views := start.direct_digits info.entry info.prelude info.digits (info.single one)
    nums calls valid
  have slot : rowSlot (lookupWrapper b .direct16) = 6 := by cases b <;> rfl
  rw [slot] at ptr
  exact calls.direct valid info.storage extra jobs params live views
    ⟨_,rows,ptr,loaded,len⟩ first second

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
