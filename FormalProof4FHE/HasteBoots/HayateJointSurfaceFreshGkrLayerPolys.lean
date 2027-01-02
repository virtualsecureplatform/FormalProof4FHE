module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayerMix

@[expose] public section
/-! Follow the unmasked branch into cubic_rounds and exclude its residual error. -/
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
def layerCleanup := [37,40,43,45,8,57]

theorem layer_cleanup : cleanupCode 83 layerCleanup = true := by decide +kernel

theorem cubic_success
    (clean : lib.cleanup = Parents.discard)
    (ran : Resumes lib 83 post y (some 30) mem x) (ok : passed 83 post) :
    tagOrBits (mem (.localSlot 48)) = some 0 := by
  exact ran.required (dst := 47) (branchPC₀ := 31) (badPC := 33) ok clean (by decide) rfl
    (by decide +kernel) (fun _ => rfl) (by decide +kernel)
    (fun _ _ _ _ _ _ => ⟨_,rfl⟩) layer_cleanup (by decide +kernel)

theorem LayerState.borrow_polys
    (st : LayerState la mem) (calls : LayerMethods machine tree cub layer)
    (ran : Resumes machine 83 post stop (some 24) mem start) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots (28::29::layerKeep) mem m ∧
      m (.localSlot 49) = allocated la.id ∧ m (.localSlot 50) = .bits (la.index+1) ∧
      m (.localSlot 52) = endView (layerPolys la.proof) la.polys ∧
      Resumes machine 83 post stop (some 28) m mid := by
  have sent : Wired 83 24 mem [.pointer (layerPolys la.proof) none] (28::29::layerKeep) ∧
      taken 83 24 mem (.localSlot 49) = allocated la.id ∧
      taken 83 24 mem (.localSlot 50) = .bits (la.index+1) := by
    rw [←overwrite st.tx,←overwrite st.next,←overwrite st.proof]
    exact ⟨⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩,rfl,rfl⟩
  obtain ⟨wire,tx,len⟩ := sent
  obtain ⟨_,clock,rest⟩ := ran.vector_slice (d := 52) (fn := 2554) (pc := some 28)
    calls.rows (by decide +kernel) (fun _ => rfl) wire
    (st.toLayerInput.polys_read.saved wire.saved).read
  exact ⟨_,_,clock,wire.saved.write (d := 52) (endView (layerPolys la.proof) la.polys) (by decide),tx,len,root_eq ..,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
