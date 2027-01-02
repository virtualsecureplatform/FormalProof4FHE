module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayerSize

@[expose] public section
/-! A mismatch in any of the three layer dimensions reaches the shape error. -/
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
inductive LayerGuard : Nat → Nat → Nat → Nat → Prop
  | polys : LayerGuard 2 9 3 4
  | coords : LayerGuard 7 13 9 10
  | values : LayerGuard 14 17 15 16

theorem layer_shape_error (ran : Resumes lib 83 post y (some 5) mem x)
    (ok : passed 83 post) : False := by
  let error := Datum.data 965 (some 1) [.data 770 (some 0) []]
  obtain ⟨m,err,tail⟩ := ran.local_step (pc := some 8)
    (test := fun m => m (.localSlot 0) = error) (fun _ _ => ⟨_,rfl,rfl⟩)
  obtain ⟨ret,_⟩ := tail.returns_value (v := m (.localSlot 0)) rfl rfl
  have pass := ok rfl
  rw [ret,err] at pass
  cases pass

theorem LayerGuard.check
    (guard : LayerGuard j d k l)
    (ran : Resumes lib 83 post y (some j) mem x) (ok : passed 83 post)
    (bound : n < 2^64) (fit : t < 2^64)
    (compare : ∃ m, runLocals 83 j mem = some m ∧ SavedSlots layerKeep mem m ∧
      m (.localSlot d) = .bits (HayateRustWordEval.flag (widthCheck n t)).toNat) :
    n = t ∧ ∃ after, SavedSlots layerKeep mem after ∧ Resumes lib 83 post y (some l) after x := by
  have next : ∃ m, SavedSlots layerKeep mem m ∧ Resumes lib 83 post y
      (some (if widthCheck n t then k else l)) m x := by
    apply ran.local_exit (check := fun m => SavedSlots layerKeep mem m ∧
      m (.localSlot d) = .bits (HayateRustWordEval.flag (widthCheck n t)).toNat)
      (by cases guard <;> rfl) compare
    rintro m ⟨held,bit⟩
    rw [←overwrite bit]
    cases h : widthCheck n t <;> cases guard <;>
      exact ⟨_,rfl,held.trans ⟨fun _ => rfl,fun _ => rfl,rfl⟩⟩
  cases h : widthCheck n t with
  | false => rw [h] at next; exact ⟨width_eq bound fit h,next⟩
  | true =>
    rw [h] at next
    obtain ⟨_,_,bad⟩ := next
    obtain ⟨_,_,rest⟩ := bad.local_step (pc := some 5) (test := fun _ => True)
      (by intro _ _;cases guard <;> exact ⟨_,rfl,trivial⟩)
    exact (layer_shape_error rest ok).elim

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
