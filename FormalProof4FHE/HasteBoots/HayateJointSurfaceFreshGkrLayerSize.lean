module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayerState

@[expose] public section
/-! Read the first field length and verify the successor of the layer index. -/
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
theorem Resumes.vector_size
    (ran : Resumes machine i post stop (some j) mem start)
    (record : Records machine i j (quietRead vecLen))
    (sig : producer i j = some (d,fn)) (next : ∀ m, nextBlock machine i j m = some pc)
    (wire : Wired i j mem [.pointer ptr none] keep)
    (row : OuterRead ptr (.vector xs) mem) :
    ∃ mid, SameSession start mid [] ∧ xs.length < 2^64 ∧
      Resumes machine i post stop pc (replace (taken i j mem) (.localSlot d)
        (.bits xs.length)) mid := by
  obtain ⟨_,_,v,save,read,same,rfl,tail⟩ := ran.read record sig next wire
  simp only [vecLen,Loop.StdLib.length,HayateRustUllbcEval.vectorLen,Datum.target,
    (row.saved save).read,Option.bind_eq_bind,Option.bind_some] at read
  split at read <;> try contradiction
  cases read
  exact ⟨_,same,by assumption,tail⟩

theorem LayerInput.size
    (args : LayerInput la mem) (bound : la.index+1 < 2^64)
    (calls : LayerMethods machine tree cub layer)
    (ran : Resumes machine 83 post stop (some 0) mem start) :
    ∃ mid m, SameSession start mid [] ∧ LayerState la m ∧ la.polys.length < 2^64 ∧
      m (.localSlot 10) = .bits la.polys.length ∧ Resumes machine 83 post stop (some 2) m mid := by
  have wire : Wired 83 0 mem [.pointer (layerPolys la.proof) none] [1,2,3,4,5,6] := by
    rw [←overwrite args.idx,←overwrite args.proof]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have dim : taken 83 0 mem (.localSlot 7) = .bits (nextLane la.index) := by
    rw [←overwrite args.idx,←overwrite args.proof]; rfl
  rw [next_lane bound] at dim
  obtain ⟨_,same,fit,tail⟩ := ran.vector_size (d := 10) (fn := 2552) (pc := some 2)
    calls.polys (by decide +kernel) (fun _ => rfl) wire args.polys_read
  exact ⟨_,_,same,⟨args.kept (wire.saved.write (d := 10) (.bits la.polys.length) (by decide)),
    dim⟩,fit,root_eq ..,tail⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
