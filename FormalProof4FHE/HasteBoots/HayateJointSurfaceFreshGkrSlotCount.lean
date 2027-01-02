module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSlotLoop

@[expose] public section
/-! The stacked slot builder returns exactly the requested number of vector elements. -/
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
set_option maxRecDepth 135000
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
open HayateRustUllbcEval (tagOrBits)
open HayateRustEntry (Entry)
open Parents (Nested Sends carries apart reborrow keeps)
open HayateRustUllbcEffects (base destination)
open HayateRustUllbcStore (away root_eq)
variable {ver : Entry} {b : Bool}
    {more dead cleanup marks₀ : List Nat} {inner m : Heap} {tx ℓ : Nat}

open Loop (Word)
variable {w h n₀ : Nat} {op : Nat → Datum} {r : Root}

variable {calls : BindGeometry lib ver}

open Parents (Locals readPart)
open Loop.Wiring (front)
open Loop.Wiring.Scratch (splitSteps)
variable {job : IssueArgs}

variable {g : AlgebraArgs} {root : Nat}

variable {make : JobBuilder} {js : JobSite} {middle : Heap}

open Loop.StdLib (range)
variable {count₀ : Nat}

def VectorSize (slot n : Nat) (m : Heap) :=
  ∃ rows, m (.localSlot slot) = .vector rows ∧ rows.length = n

def SliceSize (slot n : Nat) (m : Heap) :=
  ∃ p, m (.localSlot slot) = .pointer p (some n)

theorem VectorMethods.loop_size (service : VectorMethods lib)
    (st : SlotBuilder n j mem) (left : Nat) (total : j+left = n)
    (run : AcceptsFrom lib 62 post 7 mem) : VectorSize 0 n post := by
  have rej := no_rejections lib (i := 62) (by decide)
  induction left generalizing j mem with
  | zero =>
    have eq : j = n := by omega
    subst j
    obtain ⟨_,r,vec,_⟩ := st.branch service run
    rw [ite_eq_right (Nat.lt_irrefl _)] at r
    obtain ⟨rows,stored,len⟩ := st.wrote
    exact ⟨rows,vector_moved (r.terminal rej.top (by decide +kernel)) (vec.trans stored),len⟩
  | succ left ih =>
    have lt : j < n := by omega
    obtain ⟨_,r,vec,state₀⟩ := st.branch service run
    rw [ite_eq_left lt] at r
    obtain ⟨_,path,back⟩ := rej.walk (pcs := slotLoop) (dst := 7) r (by decide +kernel)
    obtain ⟨rows,stored,len⟩ := st.wrote
    obtain ⟨same,v,wrote⟩ := service.across path (vec.trans stored)
    exact ih ⟨same.trans (state₀ lt),_,wrote,by rw [List.length_append,List.length_singleton,len]⟩
      (by omega) back

theorem VectorMethods.exact_size (service : VectorMethods lib)
    (frame : Frame lib fuel depth 62 x mem xs post ans y)
    (size : enter 62 mem xs (.localSlot 2) = .bits n) :
    ∃ rows, ans.value = .vector rows ∧ rows.length = n := by
  have rej := no_rejections lib (i := 62) (by decide)
  have run := Frame.accepted_start frame (by intro h; contradiction)
  obtain ⟨_,init,tail⟩ := rej.walk (pcs := [0,2,4]) (dst := 7) run (by decide +kernel)
  obtain ⟨rows,read,eq⟩ := service.loop_size (service.started size init) n (by omega) tail
  have ret := (reply_iff.mp frame.returned).1
  rw [read] at ret
  cases result : ans.value <;> rw [result] at ret <;>
    simp only [Datum.present,value,Option.some.injEq,reduceCtorEq,Datum.vector.injEq,
      HayateRustUllbcRelocate.map_eq]
      at ret
  rename_i rs
  exact ⟨rs,rfl,by rw [ret,List.length_map] at eq;exact eq⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
