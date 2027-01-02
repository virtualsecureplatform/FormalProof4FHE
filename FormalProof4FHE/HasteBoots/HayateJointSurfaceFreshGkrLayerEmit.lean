module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayerCheck

@[expose] public section
/-! Recover the child evaluation frame and the following layer-fold challenge. -/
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
theorem LayerState.emit
    (st : LayerState la mem) (calls : LayerMethods machine tree cub layer)
    (ran : Resumes machine 83 post stop (some 56) mem start) :
    ∃ mid m bytes, SameSession start mid [.append pairLabel bytes] ∧
      SavedSlots layerLate mem m ∧ layer.emit (castIndex (la.index+1)) la.pairs = some bytes ∧
      Resumes machine 83 post stop (some 58) m mid := by
  have wire : Wired 83 56 mem [allocated la.id,labelArg 126 pairLabel,localPointer 98]
      layerLate := by
    rw [←overwrite st.tx,←overwrite st.next,←overwrite st.proof]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have name : (Addr.root (.localSlot 126)).load (taken 83 56 mem) =
      some (.array (encode pairLabel)) := by
    rw [←overwrite st.tx,←overwrite st.next,←overwrite st.proof]
    rfl
  have data : (Addr.root (.localSlot 98)).load (taken 83 56 mem) =
      some (.tuple [.bits (castIndex (la.index+1)),.pointer (layerPairs la.proof) none]) := by
    rw [←overwrite st.tx,←overwrite st.next,←overwrite st.proof]
    rfl
  obtain ⟨_,_,read,same,rest⟩ :=
    ran.append_read (d := 91) (fn := 2560) (pc := some 58) calls.child
      (by decide +kernel) (fun _ => rfl) wire
  have line := (st.toLayerInput.pairs_read.saved wire.saved).read
  rw [LayerOperations.send,labelArg,localPointer,borrowed_bytes name data] at read
  have held := wire.saved.write (d := 91) (.tuple []) (by decide)
  refine ⟨_,_,_,same,held,?_,rest⟩
  simpa only [borrowOne,line,Datum.present,Option.bind_eq_bind,Option.bind_some] using read

theorem LayerState.mu
    (st : LayerState la mem) (calls : LayerMethods machine tree cub layer)
    (ran : Resumes machine 83 post stop (some 58) mem start) :
    ∃ mid m ns, SameSession start mid (Feedback.coin muLabel ns) ∧ SavedSlots layerLate mem m ∧
      m (.localSlot 102) = drawnCell ns ∧ Resumes machine 83 post stop (some 59) m mid := by
  have wire : Wired 83 58 mem [allocated la.id,labelArg 128 muLabel] layerLate := by
    rw [←overwrite st.tx]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have name : (Addr.root (.localSlot 128)).load (taken 83 58 mem) =
      some (.array (encode muLabel)) := by rw [←overwrite st.tx]; rfl
  obtain ⟨_,ns,draw,tail⟩ := ran.coin (d := 102) (fn := 906) (pc := some 59)
    calls.mu (by decide +kernel) (fun _ => rfl) wire name
  exact ⟨_,_,_,draw,wire.saved.write (d := 102) (drawnCell ns) (by decide),
    root_eq ..,tail⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
