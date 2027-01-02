module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrCubic

@[expose] public section
/-! Initialize and preserve the cubic loop's index, claim and challenge vector. -/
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
def cubicKeep := [1,2,3,4,5,7]

structure CubicInput (tr ptr : Addr) (layer₀ : Nat) (polys : List Datum) (mem : Heap) : Prop where
  tx : mem (.localSlot 1) = .pointer tr none
  layer : mem (.localSlot 2) = .bits layer₀
  view : mem (.localSlot 3) = endView ptr polys
  table : OuterRead ptr (.vector polys) mem

structure CubicState (tr ptr : Addr) (layer₀ : Nat) (polys : List Datum)
    (idx : Nat) (rhos : List Datum) (claim : Sextic) (mem : Heap) : Prop
    extends CubicInput tr ptr layer₀ polys mem where
  value : mem (.localSlot 4) = sexticCell claim
  points : mem (.localSlot 5) = .vector rhos
  current : mem (.localSlot 7) = .bits idx

theorem CubicInput.saved
    (args : CubicInput tr ptr layer₀ polys mem) (held : SavedSlots [1,2,3] mem after) :
    CubicInput tr ptr layer₀ polys after :=
  ⟨(held.slot_eq (by decide)).trans args.tx,(held.slot_eq (by decide)).trans args.layer,
    (held.slot_eq (by decide)).trans args.view,args.table.saved held⟩

theorem CubicState.kept
    (st : CubicState tr ptr layer₀ polys idx rhos claim mem) (held : SavedSlots cubicKeep mem after) :
    CubicState tr ptr layer₀ polys idx rhos claim after :=
  ⟨st.toCubicInput.saved (held.thin (by simp [cubicKeep])),(held.slot_eq (by decide)).trans st.value,
    (held.slot_eq (by decide)).trans st.points,(held.slot_eq (by decide)).trans st.current⟩

theorem CubicInput.initialize
    (args : CubicInput tr ptr layer₀ polys mem)
    (begin₀ : mem (.localSlot 4) = sexticCell claim)
    (calls : CubicMethods machine alg)
    (ran : Resumes machine 89 post stop (some 0) mem start) :
    ∃ mid m, SameSession start mid [] ∧ CubicState tr ptr layer₀ polys 0 [] claim m ∧
      Resumes machine 89 post stop (some 3) m mid := by
  have wire : Wired 89 0 mem [.bits layer₀] [1,2,3,4] := by
    rw [←overwrite args.layer]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,m,v,held,read,same,_,rest⟩ :=
    ran.read (d := 5) (fn := 1045) (pc := some 2) calls.allocate (by decide +kernel)
      (fun _ => rfl) wire
  have eq : Datum.vector [] = v := Option.some.inj read
  subst v
  obtain ⟨_,⟨saved,pos⟩,out⟩ := rest.local_step (pc := some 3)
    (test := fun after => SavedSlots [1,2,3,4,5] (replace m (.localSlot 5) (.vector [])) after ∧
      after (.localSlot 7) = .bits 0) (by
      intro _ _
      exact ⟨_,rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩,rfl⟩)
  have keep := (held.write (d := 5) (.vector []) (by decide)).trans (saved.thin (by simp))
  exact ⟨_,_,same,⟨args.saved (keep.thin (by simp)),(keep.slot_eq (by decide)).trans begin₀,
    saved.slot_eq (by decide),pos⟩,out⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
