module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPointTest

@[expose] public section
/-! The typed challenge read in the point loop fills local 11 and leaves the point state intact. -/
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
theorem PointMethods.draw_words (methods : PointMethods machine compute)
    (ran : Resumes machine 51 post stop (some 4) mem start)
    (args : PointLoop mem tr ptr label num width idx vals) :
    ∃ mid m ns, SameSession start mid (Feedback.prime label width ns) ∧
      ns.length = width ∧ width ≤ 548 ∧ PointLoop m tr ptr label num width idx vals ∧
      m (.localSlot 11) = .vector (primeCells ns) ∧
      Resumes machine 51 post stop (some 7) m mid := by
  have wire : Wired 51 4 mem [.pointer tr none,.pointer ptr (some label.length),.bits width]
      pointSlots := by
    rw [←overwrite args.transcript,←overwrite args.name,←overwrite args.size]
    exact ⟨rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩⟩
  obtain ⟨mid,m,q,r,_,out,saved,sent,⟨lab,size,ns,read,rfl,rfl,len,bound⟩,
    changed,issued,closed,_,rest⟩ :=
    ran.record (d := 11) (fn := 486) (pc := some 7) methods.draw rfl (fun _ => rfl) wire
  rw [sent,prime_args ((saved.load args.external).trans args.bytes)] at read
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
  have eq : m = out := Option.some.inj changed
  subst out
  exact ⟨_,_,_,⟨issued,closed⟩,len,bound,args.kept (saved.write _ (by decide)),rfl,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
