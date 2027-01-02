module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPointBorrow

@[expose] public section
/-! Recover the constructor result computed on exactly the logged field vector. -/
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
open Parents (localPointer)

theorem PointMethods.paired_words (methods : PointMethods machine compute)
    (ran : Resumes machine 51 post stop (some 11) mem start)
    (words : mem (.localSlot 11) = .vector (primeCells ns))
    (arg : mem (.localSlot 21) = wordSlice ns) :
    ∃ mid m pair, compute (primeCells ns) = some pair ∧ SameSession start mid [] ∧
      SavedSlots (11 :: 16 :: pointSlots) mem m ∧ m (.localSlot 19) = pairResult pair ∧
      Resumes machine 51 post stop (some 13) m mid := by
  obtain ⟨mid,m,v,saved,read,same,_,tail⟩ :=
    ran.read (d := 19) (fn := 587) (pc := some 13) methods.pair rfl (fun _ => rfl) (words_wire arg)
  have live : (Addr.root (.localSlot 11)).load m = some (.vector (primeCells ns)) := by
    rw [Addr.load,(saved.slot_eq List.mem_cons_self).trans words]
    rfl
  rw [pairMethod,wordSlice,vector_view live,Option.bind_some] at read
  obtain ⟨pair,ok,rfl⟩ := Option.map_eq_some_iff.mp read
  exact ⟨_,_,_,ok,same,saved.write _ (by decide),rfl,tail⟩

theorem PointMethods.coordinate (methods : PointMethods machine compute)
    (ran : Resumes machine 51 post stop (some 4) mem start)
    (args : PointLoop mem tr ptr label num width idx vals) :
    ∃ mid m ns pair, SameSession start mid (Feedback.prime label width ns) ∧
      ns.length = width ∧ width ≤ 548 ∧ compute (primeCells ns) = some pair ∧
      PointLoop m tr ptr label num width idx vals ∧
      m (.localSlot 11) = .vector (primeCells ns) ∧ m (.localSlot 16) = localPointer 5 ∧
      m (.localSlot 19) = pairResult pair ∧ Resumes machine 51 post stop (some 13) m mid := by
  obtain ⟨_,_,_,draw,len,width₀,loop₁,words,tail₁⟩ := methods.draw_words ran args
  obtain ⟨_,_,idle,kept,ref,slice,tail₂⟩ := methods.borrow_words tail₁ words
  have live := (kept.slot_eq List.mem_cons_self).trans words
  obtain ⟨_,_,_,ok,same,stable,ans,tail₃⟩ := methods.paired_words tail₂ live slice
  have loop₂ := loop₁.kept (kept.thin (by simp))
  exact ⟨_,_,_,_,(draw.silent idle).silent same,len,width₀,ok,
    loop₂.kept (stable.thin (by simp)),(stable.slot_eq List.mem_cons_self).trans live,
    (stable.slot_eq (by decide)).trans ref,ans,tail₃⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
