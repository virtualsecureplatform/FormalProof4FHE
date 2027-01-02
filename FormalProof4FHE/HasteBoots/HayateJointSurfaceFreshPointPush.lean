module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPointResult

@[expose] public section
/-! The successful branch pushes the constructed pair exactly once and preserves the loop arguments. -/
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
variable {z : Datum × Datum}

theorem PointMethods.push_pair (methods : PointMethods machine compute)
    (ran : Resumes machine 51 post stop (some 15) mem start)
    (args : PointLoop mem tr ptr label num width idx vals)
    (ref : mem (.localSlot 16) = Parents.localPointer 5)
    (value : mem (.localSlot 18) = pointControl (.ok z)) :
    ∃ mid m, SameSession start mid [] ∧ PointLoop m tr ptr label num width idx
      (vals ++ [matrixPair z]) ∧ m (.localSlot 11) = mem (.localSlot 11) ∧
      Resumes machine 51 post stop (some 21) m mid := by
  have wire : Wired 51 15 mem [Parents.localPointer 5,matrixPair z] (11 :: pointSlots) := by
    rw [←overwrite ref,←overwrite value]
    exact ⟨rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩⟩
  have moved : taken 51 15 mem (.localSlot 18) = evacuated 0 := by
    rw [←overwrite ref,←overwrite value]
    rfl
  obtain ⟨mid,m,q,r,_,out,saved,sent,⟨read,rfl⟩,changed,issued,closed,pos,tail⟩ :=
    ran.record (d := 15) (fn := 604) (pc := some 19) methods.append rfl (fun _ => rfl) wire
  have current := (saved.slot_eq (by decide)).trans args.accum
  rw [sent,Parents.localPointer,pushSources,Addr.load,current] at read
  have result : (⟨.tuple [],[.update (.arg 0) (.vector (vals ++ [matrixPair z]))]⟩ : Reply) =
      r := Option.some.inj read
  subst r
  have wrote : replace m (.localSlot 5) (.vector (vals ++ [matrixPair z])) = out :=
    Option.some.inj changed
  subst out
  let new := replace (replace m (.localSlot 5) (.vector (vals ++ [matrixPair z])))
    (.localSlot 15) (.tuple [])
  have flow : new (.localSlot 18) = evacuated 0 := by
    change m (.localSlot 18) = _
    rw [pos,moved]
  have kept : SavedSlots [1,2,3,4,7,11] mem new :=
    ((saved.thin (other := [1,2,3,4,7,11]) (by simp [pointSlots])).write _ (by decide)).write _
      (by decide)
  have loop₁ : PointLoop new tr ptr label num width idx (vals ++ [matrixPair z]) :=
    ⟨args.toPointArgs.kept (kept.thin (by simp)),rfl,(kept.slot_eq (by decide)).trans args.index⟩
  change Resumes machine 51 post stop (some 19) new mid at tail
  obtain ⟨_,saved',rest⟩ := tail.local_step (pc := some 21)
    (test := SavedSlots (11 :: pointSlots) new) (by
      intro _ _
      rw [←overwrite flow]
      exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩)
  exact ⟨_,_,⟨issued,closed⟩,loop₁.kept (saved'.thin (by simp)),
    (saved'.slot_eq List.mem_cons_self).trans (kept.slot_eq (by decide)),rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
