module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrProjectionPassed

@[expose] public section
/-! Link the stacked comparison to the exact reply observed by the enclosing verifier. -/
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
def ProjectedTables (api : Surface) (b : Bool) (packet : Datum) (gateCols rawCols : List Datum) :=
  ∀ (ℓ : Nat) (m : Heap), m (.allocation ℓ) = packet →
    OuterRead (gateField (decompositionAddr api b ℓ)) (.vector gateCols) m ∧
    OuterRead (aggregateField (decompositionAddr api b ℓ)) (.vector rawCols) m

theorem ActionSource.stack_lookup_reply (source : ActionSource table obj setup w device)
    (stacked : input.api.kind ≠ .direct16)
    (call : StackParent (monitored table obj setup w device) (decode table point) input b k packet pt)
    (fields : ProjectedTables input.api b packet gateCols rawCols)
    (methods : ProjectionMethods (monitored table obj setup w device) b ops₀ proj)
    (cost : CostContract (monitored table obj setup w device) radix)
    (clean : (monitored table obj setup w device).cleanup = Parents.discard) :
    ∃ cut batch pulled, ProjectedAt b k ops₀ proj pt gateCols rawCols cut batch pulled ∧
      RoleReply (monitored table obj setup w device) (decode table point)
        input b input.api.kind (value pop (okValue 207 (.vector pulled.matrices))) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ℓ,tail,visit,init,ret,run⟩ := call
  obtain ⟨tables,columns⟩ := fields ℓ tail init.cell
  have ready : ProjectionInput b k (decompositionAddr input.api b ℓ) gateCols rawCols tail :=
    ⟨init.toSplitParams,init.proof,tables,columns⟩
  obtain ⟨cut,batch,pulled,test,ans₀⟩ := ready.returned methods cost clean run ret
  refine ⟨cut,batch,pulled,test,?_⟩
  have parent : lookupWrapper b input.api.kind = stackFrame b := by
    cases h : input.api.kind <;> cases b <;> first | rfl | contradiction
  have reach := visit.1
  rw [←parent] at reach
  apply source.role_reply reach
  rw [frame_popped visit.2.1,ans₀]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
