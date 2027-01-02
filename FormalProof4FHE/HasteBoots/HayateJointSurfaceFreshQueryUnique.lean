module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKnownDraw

@[expose] public section
/-! Identify a unique execution of a block whose successors cannot re-enter its prefix. -/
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
def onceAt (i j : Nat) (pcs : List Nat) :=
  !pcs.contains j && (methods i).blocks.all fun b =>
    (Loop.outgoing (methods i) b).all (intervalEdge pcs j b.number)

theorem once_predecessor (cert : onceAt i j pcs = true) (top : i < count)
    (valid : e.Valid (handler lib fuel depth) lib.cleanup i) (next : e.next = some d)
    (live : inInterval pcs j d = true) : e.number ∈ pcs := by
  have move := Loop.outgoing_step valid top (by rw [next]; simp)
  rw [next] at move
  have num := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  have step := List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert).2 e.code
    (List.mem_of_find?_eq_some valid.project)
  have ok := List.all_eq_true.mp step _ move
  simpa [←num,nextPC,intervalEdge,live] using ok

theorem once_prefix (cert : onceAt i j pcs = true) (top : i < count)
    (run : Execution (handler lib fuel depth) lib.cleanup i post y pc mem x ps)
    (seen : Occurs ps j p) : ∃ d, pc = some d ∧ inInterval pcs j d = true := by
  induction run with
  | done => cases seen.member
  | @cons e ps valid _ ih =>
    obtain ⟨hit,h⟩ := seen
    refine ⟨e.number,rfl,?_⟩
    rcases List.mem_cons.mp hit with rfl | rest
    · simp [inInterval,h]
    obtain ⟨_,next,live⟩ := ih ⟨rest,h⟩
    simp [inInterval,once_predecessor cert top valid next live]

theorem unique_occurrence (cert : onceAt i j pcs = true) (top : i < count)
    (run : Execution (handler lib fuel depth) lib.cleanup i post y pc mem x ps)
    (one : Occurs ps j p) (two : Occurs ps j p') : p = p' := by
  induction run with
  | done => cases one.member
  | @cons e ps valid rest ih =>
    have earlier : ∀ r, r ∈ ps → Passage.number r = j → e.number ≠ j := by
      intro r hit loc eq
      obtain ⟨_,next,live⟩ := once_prefix cert top rest (p := r) ⟨hit,loc⟩
      have mem := once_predecessor cert top valid next live
      have absent := (Bool.and_eq_true_iff.mp cert).1
      rw [eq] at mem
      simp [mem] at absent
    obtain ⟨a,u⟩ := one
    obtain ⟨b,v⟩ := two
    rcases List.mem_cons.mp a with rfl | hp
    · rcases List.mem_cons.mp b with rfl | hq
      · rfl
      exact (earlier _ hq v u).elim
    rcases List.mem_cons.mp b with rfl | hq
    · exact (earlier _ hp u v).elim
    exact ih ⟨hp,u⟩ ⟨hq,v⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
