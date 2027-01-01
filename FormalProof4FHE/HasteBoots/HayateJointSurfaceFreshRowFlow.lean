module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowArcs

@[expose] public section
/-! Track the role, transcript index and actual submitted object at every lookup call. -/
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
structure RowInputs (lib : Imports (State α T)) (input : Input α (State α T))
    (packet : Datum) (data : Bool → Vec (Vec Index)) (k : Nat)
    (radix : Radix) (other : Other) : Prop where
  entry : KeyOrigin lib input packet k
  prelude : PreludeMethods lib radix other
  digits : ReadOnlyAt lib 19 38 (keyRadix radix)
  single : input.api.kind = .direct16 → k = 1
  storage : RowStorage lib
  values : ∀ b, RowsInPacket input.api b packet (data b)

structure RowFlow (api : Surface) (packet : Datum) (data : Bool → Vec (Vec Index))
    (i n : Nat) (mem : Heap) : Prop where
  wrapper : i ∈ rowOuter → ∃ b, i = lookupWrapper b api.kind ∧ n = sessionIndex b ∧
    RowArgument i packet (decompositionAddr api b) mem
  inner : i ∈ rowInner → ∃ b, i = innerVerifier api.kind ∧ n = sessionIndex b ∧
    RowArgument i packet (comparisonAddr api b) mem
  algebra : i ∈ rowAlgebra → ∃ b, i = algebraFor api.kind ∧ n = sessionIndex b ∧
    RowArgument i packet (comparisonAddr api b) mem
  child : i = 67 → ∃ b, n = sessionIndex b ∧ RowSliceAt api b packet (data b) 2 mem

theorem RowFlow.initial :
    RowFlow api packet data api.id n mem := by
  cases api <;> constructor <;> intro bad <;>
    exact False.elim ((by decide : ¬ _) bad)

theorem row_label (tag : label (role b v) (lookupBlock b v) = some ref) :
    ref.letter ∈ (roleSites b v).labels := by
  cases b <;> cases v <;> cases tag <;> decide

theorem row_quiet (member : i ∈ rowOuter ∨ i ∈ rowInner ∨ i ∈ rowAlgebra) :
    (traffic (.body i)).ports = 0 := by
  simp only [rowOuter,rowInner,rowAlgebra,List.mem_cons,List.not_mem_nil,or_false,
    or_assoc] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
