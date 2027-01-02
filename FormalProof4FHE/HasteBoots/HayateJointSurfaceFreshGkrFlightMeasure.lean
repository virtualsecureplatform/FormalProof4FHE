module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrFlightResult

@[expose] public section
/-! Carry checked dimensions, requests and source references into the transcript calls -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustAccepted (Surface)
open HayateRustRoles (singleGate)
open HayateRustCalls (Call)
open HayateRustSource (count)
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 62000
namespace MachineCode.Blocks.Fresh
open Parents (Before)
open Loop (overwrite producer signal unequal same_value)
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterRef
open Loop.Wiring (Wired taken keyState keyFixed keyBody)
open Loop.Wiring.Prelude (Transition Walk Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Scratch (Hop Protected safeAt plainStep)
variable {α S : Type} {i j k l d n t u fn slot src dst : Nat}
    {lib : Imports S} {mem origin after m₀ m₁ m₂ m₃ : Heap}
    {xs rows digits : List Datum} {ptr : Addr} {api : Surface} {packet : Datum}
    {radix : Radix} {other : Other} {keep pcs : List Nat}
    {pick : Decode α S} {entry : Input α S} {solo : Bool}
open Erasure (State written)
open HayateRustUllbcStore (replace)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcHashState (encode)
open HayateRustTokens (Token)
open Wire (Bytes)
open Loop.Wiring.Prelude (okValue)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {test : Heap → Prop} {compute : PairMethod} {label : Bytes}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
open Loop.Wiring.Prelude (ReadOnly)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
variable {pp : Addr} {q : Datum}
open Loop (Incoming uniqueFrom)
variable {ps : List (Passage S)} {p p' e : Passage S} {back : Incoming} {ev : Receipt}
    {a : Call α} {id tag : Nat}
open NativeRootMessage (Digest)
open Parents (Locals readPart ambient)

open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcHashState (message)
open HayateRustUllbcRelocate (map_eq)
open NativeTranscript (utf8)
variable {pp₀ : Addr} {c₀ arg : Datum} {bytes : Bytes} {top : List Datum}
open Parents (localPointer)
variable {tr₀ : Addr} {pts cur : List Datum}
variable {tree : TreeOperations}
open HayateLeaves (Sextic)
open Loop.Wiring (front)
variable {layer₀ : Nat} {polys rhos : List Datum} {claim update : Sextic} {poly : Datum}
    {addr₀ : Addr} {flag : Bool} {r₀ : List Datum}
variable {alg : CubicOperations}
open HayateRustUllbcEffects (base)
open HayateRustUllbcEval (tagOrBits)
variable {proof : Addr} {pairs weights : List Datum} {p₀ v₀ : Addr}
    {weight expected result₀ : Sextic} {qs : List Datum} {sum₀ : Sextic} {ns₀ : List Nat}
variable {cub : CubicOperations} {layer : LayerOperations}
variable {la : LayerArgs}
variable {read₀ : CubicRead}
variable {apply₀ : List Datum → List Datum → Option Sextic} {out eq₀ prod : Sextic}
variable {layers seen pts' cur' : List Datum}
variable {pw : List Datum} {ns' : List Nat}
open Erasure (Base instrument)
variable {draw : DrawOperations}
variable {rep : RepeatOperations} {ra : RepeatArgs} {u₀ lhs rhs : Sextic} {mults : List Datum}
variable {ta : TopArgs} {logical reps : Nat} {slots : List Datum}
open Loop.Wiring.Scratch (splitSteps locals_kept)
open HayateRustEntry (Entry)
variable {ver : Entry} {path : List (Passage (State α T))}
    {hit hit' : Passage (State α T)} {words : LookupTape}
variable {g : AlgebraArgs}
open HayateRustRun (Line)
variable {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {line : Line α S} {path₀ : List (Passage (State α T))}
    {seedHit topHit layerHit : Passage (State α T)} {ev₁ ev₂ ev₃ : Receipt}
variable {baseHit : Passage (State α T)}
open Parents (Nested Sends)
variable {ℓ tx : Nat} {b : Bool}
variable {inside : Heap}
variable {total : List Datum → List Datum → Nat → Option Bool}


structure AlgebraChecked (g : AlgebraArgs) (n j d : Nat)
    (total : List Datum → List Datum → Nat → Option Bool) (origin mem : Heap) : Prop where
  ready : AlgebraReady g mem
  checks : CheckedSize g n j d total
  dimension : mem (.localSlot 74) = .bits n
  lanes : mem (.localSlot 75) = .bits 8
  transcript : mem (.localSlot 1) = origin (.localSlot 1)
  pool : mem (.localSlot 3) = origin (.localSlot 3)
  forms : mem (.localSlot 5) = origin (.localSlot 5)

theorem AlgebraChecked.kept
    (st : AlgebraChecked g n j d total origin mem)
    (save : SavedSlots algebraKeep mem after) : AlgebraChecked g n j d total origin after :=
  ⟨st.ready.kept save,st.checks,(save.slot_eq (by decide)).trans st.dimension,
    (save.slot_eq (by decide)).trans st.lanes,(save.slot_eq (by decide)).trans st.transcript,
    (save.slot_eq (by decide)).trans st.pool,
    (save.slot_eq (by decide)).trans st.forms⟩

theorem AlgebraSetup.measured
    (prep : AlgebraSetup lib ver origin g n j d)
    (st : AlgebraEntry g ℓ tx origin) (safe : RowStorage lib)
    (calls : SizeChecks lib (algebraFor ver) total)
    (prior : Before lib (algebraFor ver) 90 origin mem) :
    AlgebraChecked g n j d total origin mem := by
  obtain ⟨m,early,path⟩ := prior.segment (pcs := [86,88]) (srcPC := 86)
    (algebra_edges ver).1 (algebra_bound ver) (by decide)
  have save := st.prefix safe early (.inr rfl)
  have live := st.held save (by decide)
  obtain ⟨input,checks⟩ := calls.succeeded safe.clean early
    (fun _ b49 => prep.sized st safe calls b49)
  have held := live.fork safe path
  exact ⟨(live.held held (by decide)).ready
    ((held.slot_eq (by decide)).trans input.ready.rows)
    ((held.slot_eq (by decide)).trans input.ready.requests),checks,
    (held.slot_eq (by decide)).trans input.dimension,(held.slot_eq (by decide)).trans input.lanes,
    (held.slot_eq (by decide)).trans (save.slot_eq (by decide)),
    (held.slot_eq (by decide)).trans (save.slot_eq (by decide)),
    (held.slot_eq (by decide)).trans (save.slot_eq (by decide))⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
