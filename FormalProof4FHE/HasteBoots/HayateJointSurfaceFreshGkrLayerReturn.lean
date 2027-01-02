module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayerPoint

@[expose] public section
/-! Recover all three returned vectors and the transcript suffix for a successful layer. -/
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
def layerResult (pts cur rhos : List Datum) :=
  okValue 965 (.tuple [.vector pts,.vector cur,.vector rhos])

theorem layer_return
    (ran : Resumes lib 83 post y (some 65) mem x)
    (clean : lib.cleanup = Parents.discard)
    (a : mem (.localSlot 108) = .vector pts)
    (b : mem (.localSlot 114) = .vector cur)
    (c : mem (.localSlot 44) = .vector rhos) :
    post (.localSlot 0) = layerResult pts cur rhos ∧ y = x := by
  obtain ⟨last,ops,rest⟩ :=
    ran.discard_slot (k := 66) (d := 28) (ty := 1472) (dropId := 1043) (unwind := 25) clean rfl
  obtain ⟨ret,rfl⟩ := rest.returns_value (v := last (.localSlot 0)) rfl rfl
  rw [ret]
  refine ⟨?_,rfl⟩
  have done : runLocals 83 65 mem = some last := by
    obtain ⟨_,hit,steps⟩ := ops
    rw [runLocals,hit,Option.bind_some]
    exact steps
  rw [←overwrite a,←overwrite b,←overwrite c] at done
  rw [←Option.some.inj done]
  rfl

theorem LayerState.finish
    (st : LayerState la mem) (draw : mem (.localSlot 44) = .vector rhos)
    (calls : LayerMethods machine tree cub layer) (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 83 post stop (some 56) mem start) :
    ∃ bytes ns pts cur, SameSession start stop (.append pairLabel bytes :: Feedback.coin muLabel ns) ∧
      layer.emit (castIndex (la.index+1)) la.pairs = some bytes ∧
      tree.coordinate (drawnCell ns) rhos = some pts ∧
      tree.interpolate la.pairs (drawnCell ns) = some cur ∧
      post (.localSlot 0) = layerResult pts cur rhos := by
  obtain ⟨_,_,_,s₁,k₁,emit,t₁⟩ := st.emit calls ran
  obtain ⟨_,_,_,s₂,k₂,sample,t₂⟩ := (st.kept (k₁.thin (by decide))).mu calls t₁
  have kept := k₁.trans k₂
  have prev := (kept.slot_eq (by decide)).trans draw
  have now := st.kept (kept.thin (by decide))
  obtain ⟨_,_,s₃,k₃,mu,view,t₃⟩ := layer_rhos prev sample calls t₂
  obtain ⟨_,_,_,s₄,k₄,point,y₀,t₄⟩ :=
    layer_coordinate ((k₃.slot_eq (by decide)).trans prev) mu view calls t₃
  have ready := k₃.trans k₄
  obtain ⟨_,_,s₅,k₅,w,t₅⟩ := (now.kept (ready.thin (by decide))).evals calls t₄
  have used := ready.trans (k₅.thin (by decide))
  obtain ⟨_,_,_,s₆,k₆,claims,z,t₆⟩ := (now.kept (used.thin (by decide))).interpolate
    ((used.slot_eq (by decide)).trans sample) w calls t₅
  obtain ⟨ret,rfl⟩ := layer_return t₆ clean (((k₅.trans k₆).slot_eq (by decide)).trans y₀) z
    ((k₆.slot_eq (by decide)).trans ((used.slot_eq (by decide)).trans prev))
  exact ⟨_,_,_,_,((((s₁.join s₂).silent s₃).silent s₄).silent s₅).silent s₆,emit,point,claims,ret⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
