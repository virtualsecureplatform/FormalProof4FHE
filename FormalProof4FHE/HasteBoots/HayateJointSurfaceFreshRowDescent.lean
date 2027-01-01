module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowFlow

@[expose] public section
/-! Prove flow preservation for any of the verified private call edges. -/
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
theorem RowFlow.descend (info : RowInputs machine input packet data k radix other)
    (parent : Reach machine point input i start mem xs ans stop a)
    (current : RowFlow input.api packet data i n (enter i mem xs))
    (allowed : rowAllowed i j d = true)
    (call : Nested machine i j d (enter i mem xs) post)
    (outerTime : ∀ b, i = role b input.api.kind → j = lookupBlock b input.api.kind →
      r = sessionIndex b)
    (innerTime : i ∈ rowOuter ∨ i ∈ rowInner ∨ i ∈ rowAlgebra → r = n) :
    RowFlow input.api packet data d r post := by
  constructor
  · intro atWrapper
    obtain ⟨b,rfl,rfl,rfl⟩ := row_outer_arc (reached_variant parent) allowed atWrapper
    refine ⟨b,rfl,outerTime b rfl rfl,?_⟩
    cases b with
    | true => exact info.entry.rotation_rows parent call
    | false => exact info.entry.switch_rows info.prelude info.digits info.single parent call
  · intro atInner
    obtain ⟨active,edge⟩ := row_inner_arc allowed atInner
    obtain ⟨b,same,clock,arg⟩ := current.wrapper active
    obtain ⟨rfl,rfl⟩ := edge b input.api.kind same
    have time := innerTime (.inl active)
    subst i
    exact ⟨b,rfl,time.trans clock,arg.comparisons info.storage info.entry.fixed call⟩
  · intro atAlgebra
    obtain ⟨active,edge⟩ := row_algebra_arc allowed atAlgebra
    obtain ⟨b,same,clock,arg⟩ := current.inner active
    obtain ⟨rfl,rfl⟩ := edge input.api.kind same
    have time := innerTime (.inr (.inl active))
    subst i
    exact ⟨b,rfl,time.trans clock,arg.algebra info.storage info.entry.fixed
      (comparison_address input.api b) call⟩
  rintro rfl
  obtain ⟨active,rfl⟩ := row_child_arc allowed
  obtain ⟨b,same,clock,arg⟩ := current.algebra active
  have time := innerTime (.inr (.inr active))
  subst i
  exact ⟨b,time.trans clock,row_child info.storage info.entry.fixed (info.values b) arg call⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
