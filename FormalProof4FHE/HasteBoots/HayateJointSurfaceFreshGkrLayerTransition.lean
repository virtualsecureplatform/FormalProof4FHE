module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayerReturn

@[expose] public section
/-! Recover a complete unmasked layer from a passed source frame. -/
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
def LayerLog (tree : TreeOperations) (cub : CubicOperations) (layer : LayerOperations)
    (read : CubicRead) (k : Nat) (polys pairs point claims : List Datum)
    (ops : List Token) (ret : Datum) : Prop :=
  polys.length = k ∧ point.length = k ∧ pairs.length = claims.length ∧
  ∃ ns weights total rounds rhos out bytes mu pts cur,
    layer.combine claims (drawnCell ns) = some (weights,total) ∧
    read total rounds rhos out ∧ FinalLayerCheck cub layer point rhos weights pairs out ∧
    layer.emit (castIndex k) pairs = some bytes ∧
    tree.coordinate (drawnCell mu) rhos = some pts ∧
    tree.interpolate pairs (drawnCell mu) = some cur ∧
    ops = Feedback.coin alphaLabel ns ++ rounds ++ (.append pairLabel bytes :: Feedback.coin muLabel mu) ∧
    ret = layerResult pts cur rhos

theorem LayerMethods.transition
    (calls : LayerMethods machine tree cub layer)
    (check : CheckedCubics machine (la.index+1) la.polys read₀)
    (clean : machine.cleanup = Parents.discard)
    (frame : Frame machine fuel depth 83 start mem xs post ans stop) (ok : passed 83 post)
    (args : LayerInput la (enter 83 mem xs)) (bound : la.index+1 < 2^64) :
    ∃ ops ret, SameSession start stop ops ∧ ans.value = value pop ret ∧
      LayerLog tree cub layer read₀ (la.index+1) la.polys la.pairs la.coords la.claims ops ret := by
  obtain ⟨_,_,s₁,a₁,len,width,t₁⟩ := args.dimensions bound calls (Frame.resumes frame) ok
  obtain ⟨_,_,s₂,a₂,count,t₂⟩ := a₁.values calls t₁ ok
  obtain ⟨_,_,_,s₃,a₃,sample,t₃⟩ := a₂.alpha calls t₂
  obtain ⟨_,_,_,_,s₄,a₄,mix,w,c,t₄⟩ := a₃.mix sample calls t₃
  obtain ⟨_,_,_,_,_,s₅,a₅,weights,draw,term,cubic,t₅⟩ :=
    a₄.cubics w c calls check clean t₄ ok
  obtain ⟨_,_,s₆,a₆,rhos,compared,t₆⟩ := a₅.check weights draw term calls clean t₅ ok
  obtain ⟨_,_,_,_,s₇,sent,pt,cur,ret⟩ := a₆.finish rhos calls clean t₆
  have stored := HayateRustUllbcBranchReads.present (reply_iff.mp frame.returned).1
  refine ⟨_,_,(((((s₁.silent s₂).join s₃).silent s₄).join s₅).silent s₆).join s₇,?_,
    len,width,count,_,_,_,_,_,_,_,_,_,_,mix,cubic,compared,sent,pt,cur,rfl,ret⟩
  rw [stored,HayateRustUllbcRelocate.back]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
