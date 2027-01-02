module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayer

@[expose] public section
/-! Keep the layer proof and the two borrowed vectors separate from the child transcript. -/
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
def layerData (polys pairs : List Datum) := Datum.data 443 none [.vector polys,.vector pairs]
def layerPolys (proof : Addr) := proof.field (.adt 443 none) 0
def layerPairs (proof : Addr) := proof.field (.adt 443 none) 1
def unmasked := Datum.data 771 (some 0) []

structure LayerArgs where
  id : Nat
  proof : Addr
  point : Addr
  values : Addr
  index : Nat
  polys : List Datum
  pairs : List Datum
  coords : List Datum
  claims : List Datum

variable {la : LayerArgs}

def layerKeep := [1,2,3,4,5,6,7]

structure LayerInput (la : LayerArgs) (m : Heap) : Prop where
  tx : m (.localSlot 1) = allocated la.id
  idx : m (.localSlot 2) = .bits la.index
  proof : m (.localSlot 3) = .pointer la.proof none
  pt : m (.localSlot 4) = endView la.point la.coords
  cur : m (.localSlot 5) = endView la.values la.claims
  mask : m (.localSlot 6) = unmasked
  data : IsolatedRead la.id la.proof (layerData la.polys la.pairs) m
  points : IsolatedRead la.id la.point (.vector la.coords) m
  claims : IsolatedRead la.id la.values (.vector la.claims) m

structure LayerState (la : LayerArgs) (m : Heap) : Prop extends LayerInput la m where
  next : m (.localSlot 7) = .bits (la.index+1)

theorem LayerInput.kept (args : LayerInput la mem) (held : SavedSlots [1,2,3,4,5,6] mem after) :
    LayerInput la after :=
  ⟨(held.slot_eq (by decide)).trans args.tx,(held.slot_eq (by decide)).trans args.idx,
    (held.slot_eq (by decide)).trans args.proof,(held.slot_eq (by decide)).trans args.pt,
    (held.slot_eq (by decide)).trans args.cur,(held.slot_eq (by decide)).trans args.mask,
    args.data.kept held,args.points.kept held,args.claims.kept held⟩

theorem LayerState.across (st : LayerState la mem) (held : Across la.id layerKeep mem after) :
    LayerState la after :=
  ⟨⟨(held.slot_eq (by decide)).trans st.tx,(held.slot_eq (by decide)).trans st.idx,
    (held.slot_eq (by decide)).trans st.proof,(held.slot_eq (by decide)).trans st.pt,
    (held.slot_eq (by decide)).trans st.cur,(held.slot_eq (by decide)).trans st.mask,
    st.data.preserved held,st.points.preserved held,st.claims.preserved held⟩,
    (held.slot_eq (by decide)).trans st.next⟩

theorem LayerState.kept (st : LayerState la mem) (held : SavedSlots layerKeep mem after) :
    LayerState la after := st.across (Across.of_saved held)

theorem LayerInput.polys_read (args : LayerInput la mem) :
    OuterRead (layerPolys la.proof) (.vector la.polys) mem := by
  refine ⟨args.data.outer,?_⟩
  rw [layerPolys,Addr.load,args.data.read]
  rfl

theorem LayerInput.pairs_read (args : LayerInput la mem) :
    OuterRead (layerPairs la.proof) (.vector la.pairs) mem := by
  refine ⟨args.data.outer,?_⟩
  rw [layerPairs,Addr.load,args.data.read]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
