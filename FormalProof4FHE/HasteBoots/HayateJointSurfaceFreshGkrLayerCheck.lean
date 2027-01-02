module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayerCompare

@[expose] public section
/-! Compose the read-only checks between cubic verification and the child message. -/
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
def FinalLayerCheck (cub : CubicOperations) (layer : LayerOperations)
    (point rhos weights pairs : List Datum) (out : Sextic) : Prop :=
  ∃ eq₀ prod expected, layer.equality point rhos = some eq₀ ∧
    layer.products weights pairs = some prod ∧
    layer.multiply (sexticCell eq₀) (sexticCell prod) = some expected ∧
    cub.different (sexticCell expected) (sexticCell out) = some false

theorem LayerState.check
    (st : LayerState la mem)
    (weight₀ : mem (.localSlot 28) = .vector weights)
    (draw : mem (.localSlot 44) = .vector rhos)
    (term : mem (.localSlot 45) = sexticCell out)
    (calls : LayerMethods machine tree cub layer) (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 83 post stop (some 35) mem start) (ok : passed 83 post) :
    ∃ mid m, SameSession start mid [] ∧ LayerState la m ∧ m (.localSlot 44) = .vector rhos ∧
      FinalLayerCheck cub layer la.coords rhos weights la.pairs out ∧
      Resumes machine 83 post stop (some 56) m mid := by
  obtain ⟨_,_,s₁,k₁,pt,v₁,t₁⟩ := st.draws draw calls ran
  obtain ⟨_,_,_,s₂,k₂,eq₀,e,t₂⟩ :=
    (st.kept (k₁.thin (by decide))).equality
      ((k₁.slot_eq (by decide)).trans draw) pt v₁ calls t₁
  have toEq := k₁.trans k₂
  have w := (toEq.slot_eq (by decide)).trans weight₀
  have next := st.kept (toEq.thin (by decide))
  obtain ⟨_,_,s₃,k₃,v₂,t₃⟩ := LayerState.weights_view w calls t₂
  obtain ⟨_,_,s₄,k₄,v₃,v₄,t₄⟩ :=
    (next.kept (k₃.thin (by decide))).pair_view v₂ calls t₃
  have views := k₃.trans k₄
  obtain ⟨_,_,_,s₅,k₅,prod,p,t₅⟩ :=
    (next.kept (views.thin (by decide))).products
      ((views.slot_eq (by decide)).trans w) v₃ v₄ calls t₄
  have both := views.trans k₅
  obtain ⟨_,_,_,s₆,k₆,mul,res,t₆⟩ :=
    (next.kept (both.thin (by decide))).multiply
      ((both.slot_eq (by decide)).trans e) p calls t₅
  have upto := (toEq.trans (both.thin (by simp [layerEqKeep]))).trans k₆
  obtain ⟨_,_,s₇,k₇,diff,tail⟩ := LayerState.compare res
    ((upto.slot_eq (by decide)).trans term) calls clean t₆ ok
  have kept := upto.trans k₇
  exact ⟨_,_,(((((s₁.silent s₂).silent s₃).silent s₄).silent s₅).silent s₆).silent s₇,
    st.kept (kept.thin (by decide)),(kept.slot_eq (by decide)).trans draw,
    ⟨_,_,_,eq₀,prod,mul,diff⟩,tail⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
