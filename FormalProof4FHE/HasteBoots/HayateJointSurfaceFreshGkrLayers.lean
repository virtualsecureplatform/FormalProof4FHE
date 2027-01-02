module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayerInstall

@[expose] public section
/-! State and recorded imports for iteration over the multiplication tree layers. -/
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
structure LayersMethods (machine : Imports (State α T)) : Prop where
  width : Records machine 70 0 (quietRead sliceSize)
  allocate : Records machine 70 2 (quietRead emptySources)
  size : Records machine 70 8 (quietRead sliceSize)
  points : Records machine 70 14 (quietRead derefVec)
  claims : Records machine 70 15 (quietRead derefVec)
  push : Records machine 70 28 (quietEdit pushSources)

def layersKeep := [1,2,4,5,6,7,10]

structure LayersInput (id : Nat) (ptr : Addr) (layers : List Datum) (m : Heap) : Prop where
  tx : m (.localSlot 1) = allocated id
  view : m (.localSlot 2) = endView ptr layers
  mask : m (.localSlot 4) = unmasked
  table : IsolatedRead id ptr (.vector layers) m

structure LayersState (id : Nat) (ptr : Addr) (layers : List Datum) (idx : Nat)
    (seen pts cur : List Datum) (m : Heap) : Prop extends LayersInput id ptr layers m where
  points : m (.localSlot 5) = .vector pts
  claims : m (.localSlot 6) = .vector cur
  prev : m (.localSlot 7) = .vector seen
  current : m (.localSlot 10) = .bits idx

theorem LayersInput.kept (args : LayersInput id ptr layers mem)
    (held : SavedSlots [1,2,4] mem after) :
    LayersInput id ptr layers after :=
  ⟨(held.slot_eq (by decide)).trans args.tx,(held.slot_eq (by decide)).trans args.view,
    (held.slot_eq (by decide)).trans args.mask,args.table.kept held⟩

theorem LayersState.across (st : LayersState id ptr layers idx seen pts cur mem)
    (held : Across id layersKeep mem after) :
    LayersState id ptr layers idx seen pts cur after :=
  ⟨⟨(held.slot_eq (by decide)).trans st.tx,(held.slot_eq (by decide)).trans st.view,
    (held.slot_eq (by decide)).trans st.mask,st.table.preserved held⟩,
    (held.slot_eq (by decide)).trans st.points,(held.slot_eq (by decide)).trans st.claims,
    (held.slot_eq (by decide)).trans st.prev,(held.slot_eq (by decide)).trans st.current⟩

theorem LayersState.kept (st : LayersState id ptr layers idx seen pts cur mem)
    (held : SavedSlots layersKeep mem after) :
    LayersState id ptr layers idx seen pts cur after := st.across (Across.of_saved held)

def layersCleanup := [24,27,31,35,39]

theorem layers_cleanup : cleanupCode 70 layersCleanup = true := by decide +kernel

theorem layer_success
    (clean : lib.cleanup = Parents.discard)
    (ran : Resumes lib 70 post y (some 17) mem x) (ok : passed 70 post) :
    tagOrBits (mem (.localSlot 20)) = some 0 := by
  exact ran.required (dst := 19) (branchPC₀ := 18) (badPC := 20) ok clean (by decide) rfl
    (by decide +kernel) (fun _ => rfl) (by decide +kernel)
    (fun _ _ _ _ _ _ => ⟨_,rfl⟩) layers_cleanup (by decide +kernel)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
