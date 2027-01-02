module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrCubicPush

@[expose] public section
/-! Induct over all cubic rounds and identify the successful Rust result. -/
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
def cubicResult (rhos : List Datum) (claim : Sextic) :=
  okValue 1119 (.tuple [.vector rhos,sexticCell claim])

inductive CubicLog (alg : CubicOperations) (layer₀ : Nat) (polys : List Datum) :
    Nat → List Datum → Sextic → List Token → Datum → Prop
  | done {idx : Nat} {rhos : List Datum} {claim : Sextic} (last : idx = polys.length) :
      CubicLog alg layer₀ polys idx rhos claim [] (cubicResult rhos claim)
  | step {idx : Nat} {rhos : List Datum} {claim total update : Sextic}
      {poly ret : Datum} {ns : List Nat} {bytes : Bytes} {ops : List Token}
      (row : polys[idx]? = some poly)
      (sum : alg.total poly = some total)
      (ok : alg.different (sexticCell total) (sexticCell claim) = some false)
      (wire : alg.encode (castIndex layer₀) (castIndex idx) poly = some bytes)
      (eval : alg.eval poly (drawnCell ns) = some update)
      (more : CubicLog alg layer₀ polys (idx+1) (rhos ++ [drawnCell ns]) update ops ret) :
      CubicLog alg layer₀ polys idx rhos claim
        (.append cubicLabel bytes :: (Feedback.coin rhoLabel ns ++ ops)) ret

theorem CubicState.loop {idx : Nat} {rhos : List Datum} {claim : Sextic} {mem : Heap}
    {start : State α T}
    (st : CubicState tr ptr layer₀ polys idx rhos claim mem)
    (rows : ∀ v ∈ polys, v.present = some v)
    (calls : CubicMethods machine alg) (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 89 post stop (some 3) mem start) (ok : passed 89 post)
    (le : idx ≤ polys.length) :
    ∃ ops, SameSession start stop ops ∧
      CubicLog alg layer₀ polys idx rhos claim ops (post (.localSlot 0)) := by
  obtain ⟨_,_,s₁,args,pos,size,fit,tail⟩ := st.size_read calls ran
  obtain ⟨_,state₀,more⟩ := args.guard pos size tail le fit
  by_cases lt : idx < polys.length
  · rw [ite_eq_left lt] at more
    have row := List.getElem?_eq_getElem lt
    have actual := rows _ (List.getElem_mem lt)
    obtain ⟨_,state₁,cur,r₀⟩ := state₀.position more
    obtain ⟨_,_,_,s₂,state₂,ptr₁,cell,sum,r₁⟩ := state₁.total cur row actual calls r₀
    obtain ⟨_,_,s₃,state₃,ptr₂,test,r₂⟩ := state₂.compare ptr₁ cell calls clean r₁ ok
    obtain ⟨_,_,_,s₄,state₄,ptr₃,send,r₃⟩ := state₃.emit ptr₂ row actual calls r₂
    obtain ⟨_,_,_,_,s₅,state₅,draw,update₀,eval,r₄⟩ := state₄.evaluate ptr₃ row actual calls r₃
    obtain ⟨_,_,s₆,next,r₅⟩ := state₅.push draw update₀ (by omega) calls r₄
    obtain ⟨_,s₇,rest⟩ := next.loop rows calls clean r₅ ok lt
    exact ⟨_,(((s₁.silent s₂).silent s₃).join s₄).join ((s₅.silent s₆).join s₇),
      .step row sum test send eval rest⟩
  rw [ite_eq_right lt] at more
  obtain ⟨ret,rfl⟩ := more.returns_value (v := cubicResult rhos claim) rfl (by
    rw [←overwrite state₀.value,←overwrite state₀.points]; rfl)
  rw [ret]
  exact ⟨_,s₁,.done (by omega)⟩
termination_by polys.length - idx
decreasing_by omega

theorem CubicMethods.rounds
    (calls : CubicMethods machine alg) (clean : machine.cleanup = Parents.discard)
    (frame : Frame machine fuel depth 89 start mem xs post ans stop) (ok : passed 89 post)
    (args : CubicInput tr ptr layer₀ polys (enter 89 mem xs))
    (begin₀ : enter 89 mem xs (.localSlot 4) = sexticCell claim)
    (rows : ∀ v ∈ polys, v.present = some v) :
    ∃ ops ret, SameSession start stop ops ∧ ans.value = value pop ret ∧
      CubicLog alg layer₀ polys 0 [] claim ops ret := by
  obtain ⟨_,_,same,st,tail⟩ := args.initialize begin₀ calls (Frame.resumes frame)
  obtain ⟨ops,clock,log⟩ := st.loop rows calls clean tail ok (Nat.zero_le _)
  have stored := HayateRustUllbcBranchReads.present (reply_iff.mp frame.returned).1
  refine ⟨ops,_,same.join clock,?_,log⟩
  rw [stored,HayateRustUllbcRelocate.back]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
