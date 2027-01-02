module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayersEntry

@[expose] public section
/-! Unpack the nested transition and move both replacements across the Rust drops. -/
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
theorem layer_branch
    (result : mem (.localSlot 20) = layerResult pts' cur' rhos)
    (ran : Resumes lib 70 post y (some 17) mem x) :
    ∃ m, SavedSlots layersKeep mem m ∧ m (.localSlot 15) = .vector pts' ∧
      m (.localSlot 16) = .vector cur' ∧ m (.localSlot 17) = .vector rhos ∧
      Resumes lib 70 post y (some 22) m x := by
  obtain ⟨m₁,⟨left,e⟩,tail⟩ := ran.local_step (pc := some 18)
    (test := fun m => SavedSlots layersKeep mem m ∧
      m (.localSlot 19) = okValue 963 (.tuple [.vector pts',.vector cur',.vector rhos])) (by
      intro _ _
      rw [←overwrite result]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  obtain ⟨m₂,⟨middle,f⟩,next⟩ := tail.local_step (pc := some 19)
    (test := fun m => SavedSlots layersKeep m₁ m ∧
      m (.localSlot 19) = okValue 963 (.tuple [.vector pts',.vector cur',.vector rhos])) (by
      intro _ _
      rw [←overwrite e]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  obtain ⟨_,⟨right,out,claim₀,rhos₀⟩,rest⟩ := next.local_step (pc := some 22)
    (test := fun m => SavedSlots layersKeep m₂ m ∧
      m (.localSlot 15) = .vector pts' ∧
      m (.localSlot 16) = .vector cur' ∧ m (.localSlot 17) = .vector rhos) (by
      intro _ _
      rw [←overwrite f]
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl,rfl,rfl⟩)
  exact ⟨_,(left.trans middle).trans right,out,claim₀,rhos₀,rest⟩

theorem layer_move
    (pt : mem (.localSlot 15) = .vector pts')
    (vals₀ : mem (.localSlot 16) = .vector cur')
    (draw : mem (.localSlot 17) = .vector rhos)
    (clean : lib.cleanup = Parents.discard)
    (ran : Resumes lib 70 post y (some 22) mem x) :
    ∃ m, SavedSlots [1,2,4,7,10] mem m ∧ m (.localSlot 5) = .vector pts' ∧
      m (.localSlot 42) = .vector cur' ∧ m (.localSlot 17) = .vector rhos ∧
      Resumes lib 70 post y (some 28) m x := by
  obtain ⟨m,ops,tail⟩ :=
    ran.discard_slot (d := 5) (k := 25) (ty := 1472) (dropId := 1043) (unwind := 26) clean rfl
  have a : m (.localSlot 41) = .vector pts' :=
    ops.extract (lo := 10) (len := 1) pt (by decide +kernel)
      (by intro _ h;rw [←overwrite h];rfl)
  have saved := (ops.kept (keep := [1,2,4,7,10,16,17]) (by decide +kernel)).write
    (d := 5) .vacant (by decide)
  obtain ⟨n,ops',rest⟩ :=
    tail.discard_slot (d := 6) (k := 28) (ty := 1472) (dropId := 1043) (unwind := 29) clean rfl
  have b : n (.localSlot 5) = .vector pts' :=
    ops'.extract (lo := 0) (len := 1) (src := 41) (show replace m (.localSlot 5) .vacant
      (.localSlot 41) = .vector pts' from a) (by decide +kernel)
      (by intro _ h;rw [←overwrite h];rfl)
  have c : n (.localSlot 42) = .vector cur' :=
    ops'.extract (lo := 4) (len := 1) ((saved.slot_eq (by decide)).trans vals₀) (by decide +kernel)
      (by intro _ h;rw [←overwrite h];rfl)
  have keep := (saved.thin (other := [1,2,4,7,10,17]) (by decide)).trans
    ((ops'.kept (by decide +kernel)).write (d := 6) .vacant (by decide))
  exact ⟨_,keep.thin (by decide),b,c,(keep.slot_eq (by decide)).trans draw,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
