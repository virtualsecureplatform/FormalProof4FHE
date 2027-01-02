module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayerEquality

@[expose] public section
/-! Recover the batch weights and child pair slices used in combine_products. -/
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
def layerEqKeep := 61::layerLate

theorem LayerState.weights_view
    (weights₀ : mem (.localSlot 28) = .vector weights)
    (calls : LayerMethods machine tree cub layer)
    (ran : Resumes machine 83 post stop (some 42) mem start) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots layerEqKeep mem m ∧
      m (.localSlot 69) = localView 28 weights ∧
      Resumes machine 83 post stop (some 44) m mid := by
  have wire : Wired 83 42 mem [localPointer 28] layerEqKeep :=
    ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  exact ran.local_view (fn := 509) calls.weights (by decide +kernel) (fun _ => rfl)
    wire (by decide) (by decide) weights₀

theorem LayerState.pair_view
    (st : LayerState la mem)
    (view : mem (.localSlot 69) = localView 28 weights)
    (calls : LayerMethods machine tree cub layer)
    (ran : Resumes machine 83 post stop (some 44) mem start) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots layerEqKeep mem m ∧
      m (.localSlot 68) = localView 28 weights ∧
      m (.localSlot 73) = endView (layerPairs la.proof) la.pairs ∧
      Resumes machine 83 post stop (some 46) m mid := by
  have first : front 83 44 mem = lastFront 83 44 0 mem := rfl
  have step₀ := front_step (i := 83) (j := 44) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 68) (a := 50958) (b := 22418) (c := 533) (e := 50957) view)
  have eq := first.trans step₀
  have sent : Wired 83 44 mem [.pointer (layerPairs la.proof) none] layerEqKeep ∧
      taken 83 44 mem (.localSlot 68) = localView 28 weights := by
    refine ⟨⟨?_,?_⟩,?_⟩ <;> rw [taken,eq,←overwrite st.proof]
    · rfl
    · exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
    rfl
  obtain ⟨call,kept⟩ := sent
  obtain ⟨_,clock,rest⟩ := ran.vector_slice (d := 73) (fn := 910) (pc := some 46)
    calls.pairs (by decide +kernel) (fun _ => rfl) call
    (st.toLayerInput.pairs_read.saved call.saved).read
  exact ⟨_,_,clock,call.saved.write (d := 73) (endView (layerPairs la.proof) la.pairs) (by decide),
    kept,root_eq ..,rest⟩

theorem LayerState.products
    (st : LayerState la mem)
    (weight₀ : mem (.localSlot 28) = .vector weights)
    (w : mem (.localSlot 68) = localView 28 weights)
    (view : mem (.localSlot 73) = endView (layerPairs la.proof) la.pairs)
    (calls : LayerMethods machine tree cub layer)
    (ran : Resumes machine 83 post stop (some 46) mem start) :
    ∃ mid m v, SameSession start mid [] ∧ SavedSlots layerEqKeep mem m ∧
      layer.products weights la.pairs = some v ∧ m (.localSlot 67) = sexticCell v ∧
      Resumes machine 83 post stop (some 47) m mid := by
  have first : front 83 46 mem = lastFront 83 46 0 mem := rfl
  have step₀ := front_step (i := 83) (j := 46) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 72) (a := 67015) (b := 31297) (c := 533) (e := 67014) view)
  have eq := first.trans step₀
  have wire : Wired 83 46 mem
      [localView 28 weights,endView (layerPairs la.proof) la.pairs] layerEqKeep := by
    constructor <;> rw [taken,eq,←overwrite w]
    · rfl
    exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  exact ran.layer_binary (fn := 2559) calls.products (by decide +kernel) (fun _ => rfl) wire
    (by decide) (local_vector_view ((wire.saved.slot_eq (by decide)).trans weight₀))
    (vector_view (st.toLayerInput.pairs_read.saved wire.saved).read)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
