module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrDrawCheck

@[expose] public section
/-! Recover every rejected reciprocal and the final returned scalar from a completed source execution. -/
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
variable {pw table : List Datum} {ns' : List Nat}
open Erasure (Base instrument)
variable {draw : DrawOperations}
theorem DrawReady.loop {mem : Heap} {start : State α T} {ns : List Nat}
    (st : DrawReady tr pw table mem) (sample₀ : mem (.localSlot 18) = drawnCell ns)
    (calls : DrawMethods machine draw) (growth : SessionGrowth machine)
    (ran : Resumes machine 88 post stop (some 13) mem start) :
    ∃ ops fin, SameSession start stop ops ∧ post (.localSlot 0) = tupleResult pw table fin ∧
      ReciprocalLog draw table ns ops fin := by
  obtain ⟨_,_,bit,s₁,cur₀,sample₁,check,tail⟩ := st.check sample₀ calls ran
  cases bit with
  | false =>
    obtain ⟨ret,rfl⟩ := tail.returns_value (v := tupleResult pw table ns) rfl (by
      rw [←overwrite cur₀.weights,←overwrite cur₀.values,←overwrite sample₁];rfl)
    exact ⟨_,_,s₁,ret,.done check⟩
  | true =>
    obtain ⟨mid,_,fresh,s₂,next,replace₀,rest⟩ := cur₀.retry calls tail
    have sent : SameSession start mid (Feedback.coin reciprocal fresh) := s₁.join s₂
    have smaller := sent.retry rest growth
    obtain ⟨ops,fin,s₃,ret,log⟩ := next.loop replace₀ calls growth rest
    exact ⟨_,_,sent.join s₃,ret,.retry check log⟩
termination_by remainingTokens start stop
decreasing_by exact smaller

theorem DrawMethods.sampled
    (calls : DrawMethods machine draw) (growth : SessionGrowth machine)
    (frame : Frame machine fuel depth 88 start mem xs post ans stop)
    (args : DrawInput tr ptr n rows (enter 88 mem xs)) :
    ∃ ops ret, SameSession start stop ops ∧ ans.value = value pop ret ∧
      DrawLog draw n rows ops ret := by
  obtain ⟨_,_,_,_,s₁,st,hash,weights₀,t₁⟩ := args.hash calls (Frame.resumes frame)
  obtain ⟨_,_,s₂,k₂,src,view,t₂⟩ := st.views weights₀ calls t₁
  obtain ⟨_,_,_,s₃,ready,values,t₃⟩ := (st.kept (k₂.thin (by decide))).values
    ((k₂.slot_eq (by decide)).trans weights₀) src view calls t₂
  obtain ⟨_,_,_,s₄,init,sample₀,t₄⟩ := ready.sample calls t₃
  obtain ⟨_,_,s₅,ret,log⟩ := init.loop sample₀ calls growth t₄
  have stored := HayateRustUllbcBranchReads.present (reply_iff.mp frame.returned).1
  refine ⟨_,_,(((s₁.silent s₂).silent s₃).join s₄).join s₅,?_,_,_,_,_,_,_,hash,values,log,rfl,ret⟩
  rw [stored,HayateRustUllbcRelocate.back]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
