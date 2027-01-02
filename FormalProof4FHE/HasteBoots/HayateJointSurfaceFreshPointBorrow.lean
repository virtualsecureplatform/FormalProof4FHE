module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPointDraw

@[expose] public section
/-! Check the vector dereference and shared slice passed to the matrix-pair constructor. -/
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

def wordSlice (ns : List Nat) := Datum.pointer (.root (.localSlot 11)) (some (primeCells ns).length)

theorem PointMethods.borrow_words (methods : PointMethods machine compute)
    (ran : Resumes machine 51 post stop (some 7) mem start)
    (words : mem (.localSlot 11) = .vector (primeCells ns)) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots (11 :: pointSlots) mem m ∧
      m (.localSlot 16) = localPointer 5 ∧ m (.localSlot 21) = wordSlice ns ∧
      Resumes machine 51 post stop (some 11) m mid := by
  have wire : Wired 51 7 mem [localPointer 11] (11 :: pointSlots) :=
    ⟨rfl,⟨fun _ => rfl,fun _ => rfl,rfl⟩⟩
  obtain ⟨mid,m,v,saved,read,same,pos,tail⟩ :=
    ran.read (d := 21) (fn := 73) (pc := some 11) methods.view rfl (fun _ => rfl) wire
  have current := (saved.slot_eq List.mem_cons_self).trans words
  rw [derefVec,localPointer,Loop.StdLib.sliceView,Addr.load,current] at read
  have out : wordSlice ns = v := Option.some.inj read
  subst v
  refine ⟨_,_,same,saved.write _ (by decide),?_,rfl,tail⟩
  rw [pos]
  rfl

open HayateRustUllbcRvalue (borrow)
open HayateRustUllbcHeap (address operand)
open HayateRustUllbcMove (take)
theorem borrow_run {a b c e : Nat}
    (h : mem (.localSlot src) = .pointer ptr (some n)) :
    step mem (Parents.reborrow src dst a b c e) =
      some (replace mem (.localSlot dst) (.pointer ptr (some n))) := by
    have got : borrow mem (.deref (.slot src a) b) (.copy (.metadata (.slot src a) c)) =
        some (.pointer ptr (some n),mem) := by
      simp only [borrow,address,Option.bind_eq_bind,Option.bind_some,Addr.load,h,
        Datum.present,Datum.target,take,operand,HayateRustUllbcHeap.read,pure,Datum.metadata,
        ite_eq_left (le_refl n)]
    simp only [Parents.reborrow,step,MachineCode.evaluate,got,Option.bind_eq_bind,Option.bind_some]
    rfl

def frontAfter (i j : Nat) (mem : Heap) : Option (List Datum × Heap) := do
  let b ← source i j
  let .call inv .. := b.exit | none
  let (req,out) ← HayateRustUllbcCall.prepare mem inv
  return (req.values,out)

theorem front_after (hit : runLocals i j mem = some after) :
    Loop.Wiring.front i j mem = frontAfter i j after := by
  cases b : source i j <;> simp only [runLocals,b,Option.bind_none,Option.bind_some] at hit
  · contradiction
  rename_i body
  simp only [Loop.Wiring.front,frontAfter,b,Option.bind_eq_bind,Option.bind_some,hit]
  cases body.exit <;> rfl

theorem words_wire (slice : mem (.localSlot 21) = wordSlice ns) :
    Wired 51 11 mem [wordSlice ns] (11 :: 16 :: pointSlots) := by
  have hit : runLocals 51 11 mem =
      some (replace (replace mem (.localSlot 20) (wordSlice ns)) (.localSlot 22) .vacant) := by
    change localSteps [Parents.reborrow 21 20 15522 1371 533 15521,.dead 22] mem = _
    rw [localSteps,borrow_run slice]
    rfl
  have eq := front_after hit
  constructor
  · rw [taken,eq]
    rfl
  rw [taken,eq]
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
