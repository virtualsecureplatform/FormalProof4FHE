module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrProjectionSize

@[expose] public section
/-! Recover gate arity from the entry arguments of the same accepted frame. -/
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
open Loop.Wiring.Prelude (okValue)
variable {pt triples : List Datum} {query : Datum} {gateRows sources : List Datum}
open HayateRustUllbcRelocate (pop)
variable {proj : ProjectionOps} {ops₀ : LeafOperations} {gateCols rawCols : List Datum}
theorem ActionSource.stack_row_count (source : ActionSource table obj setup w device)
    (init : Started input) (small : k ≤ 1024)
    (info : RowInputs (monitored table obj setup w device) input packet data k radix other)
    (stamps : StampOrigin (monitored table obj setup w device) input ids)
    (geom : ProfileWords input.heap (.root (.allocation 0)) (lookupWords b input.api.kind))
    (nums : RotationNumbers (monitored table obj setup w device) (decode table point) input k)
    (extra : SharedRows (monitored table obj setup w device))
    (read : ReadOnlyAt (monitored table obj setup w device) (stackFrame b) 9 vecLen)
    (stacked : input.api.kind ≠ .direct16)
    (call : StackParent (monitored table obj setup w device) (decode table point) input b k packet pt)
    (fields : ProjectedTables input.api b packet gateCols rawCols) : gateCols.length = k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,visit,_⟩ := call
  have entered : AtEntry (monitored table obj setup w device) (decode table point) input
      (stackFrame b) _ := ⟨_,_,_,_,_,_,visit.1,rfl⟩
  have counts := entered.stack_gates info.entry info.prelude info.digits nums
  have parent : lookupWrapper b input.api.kind = stackFrame b := by
    cases h : input.api.kind <;> cases b <;> first | rfl | contradiction
  rw [←parent] at entered
  have params := source.wrapper_param info stamps geom entered
  have row := source.row_wrapper init info entered
  rw [parent] at row params
  exact (params.batch_base stacked small counts).gate_size info.storage extra read fields row
    (Frame.accepted_start visit.2.1 visit.2.2.1)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
