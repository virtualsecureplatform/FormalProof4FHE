module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAlgebraTop

@[expose] public section
/-! Track ticket, seed and proof through the unmasked branch, ending at verify_layers. -/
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
theorem AlgebraChild.layers_input
    (third : AlgebraChild machine path 114 70 n ops layerHit ev₃)
    (run : Execution (handler machine fuel depth) machine.cleanup (algebraFor ver)
      post stop (some 0) origin start path)
    (calls : AlgebraViews machine (algebraFor ver)) (second : Occurs path 104 seedHit)
    (ready : AlgebraReady g seedHit.after) (fixed : AlgebraFixed g)
    (ret : seedHit.after (.localSlot 148) = initialTree pts cur)
    (stable : value push (initialTree pts cur) = initialTree pts cur) :
    LayersInput 244 (algebraProofs g) g.layers (enter 70 ev₃.taken ev₃.request.values) ∧
    enter 70 ev₃.taken ev₃.request.values (.localSlot 3) = initialTree pts cur ∧
    SavedSlots (128::algebraKeep) seedHit.after layerHit.after ∧
    layerHit.after (.localSlot 155) = ev₃.answer.value := by
  have cert := algebra_edges ver
  have steps := third.hit.from_unique (pcs := [107,110]) (j := 107) second run
    cert.1 (algebra_bound ver) cert.2.2.1 (by decide) (by decide) rfl
  obtain ⟨_,guard₀,last⟩ := steps.uncons
  have k₁ := algebra_guard guard₀ ready.plain
  obtain ⟨k₂,tx,view⟩ := (ready.kept (k₁.thin (by decide))).layers_view calls last.single
  have past := k₁.trans k₂
  have wire := algebra_layers_wire ver tx view ((past.slot_eq (by decide)).trans ret)
  obtain ⟨_,inner⟩ := receipt_inner (k := 70) (d := 155) (third.hit.valid run)
    third.hit.pc third.event (by cases ver <;> rfl)
  obtain ⟨sent,taken₀⟩ := inner.wired wire
  have live := wire.saved
  rw [←taken₀] at live
  obtain ⟨_,_,_,frame,_⟩ := third.success
  have held := inner.local_writer (slot := 122) rfl (by rw [sent];rfl) live (by decide) (by decide)
  have keep₀ : SavedSlots (128::algebraKeep) seedHit.after layerHit.mem := past.thin (by decide)
  have input := (ready.kept ((keep₀.trans live).thin (by decide))).layers_entry
    fixed sent frame.size stable
  exact ⟨input.1,input.2,keep₀.trans held,inner.stored⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
