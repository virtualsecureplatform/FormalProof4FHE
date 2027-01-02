module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackFields

@[expose] public section
/-! Derive the rotation split from the polynomial size and the switching split from the helper geometry. -/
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

open NativeRootMessage (Digest)
open HayateRustVerifiers (role)
variable {ids : Fin 4 → Digest} {words : List ProfileWord} {cell : Nat}

variable {depth₀ gates : Nat}
open Parents (Existing)
variable {gates₀ : List Datum} {labels : List Nat} {cl : Datum}
variable {sourcePC destPC d₀ : Nat}
theorem StackInputs.rotation_log (init : StackInputs true k origin)
    (extra : SharedRows lib) (clean : lib.cleanup = Parents.discard)
    (calls : SplitCalls lib true) (seen : Before lib 14 56 origin mem) :
    mem (.localSlot 66) = .bits 10 := by
  obtain ⟨tx,root,ptr,start,free,view⟩ := init.helper
  obtain ⟨m,old,path⟩ := seen.segment (srcPC := 53) (pcs := [53])
    (back := fun j => if j = 56 then some 53 else none) (by decide +kernel) (by decide) rfl
  have kept := extra.wrapper (keep := [1,3,4]) clean view.root start free old
    (.inl (by decide)) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (split_intervals true).2.2.2.2
  have arg := (kept.slot_eq (d := 4) (by decide)).trans (init.ring rfl)
  have wire : Wired 14 53 m [.bits 1024] [] := by
    rw [←overwrite arg]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  exact ((calls.ring rfl).wired (d := 66) (fn := 501) (val := .bits 10)
    path.single rfl wire (by decide) (fun _ _ => rfl)).2

theorem StackInputs.switch_log (init : StackInputs false k origin)
    (extra : SharedRows lib) (clean : lib.cleanup = Parents.discard)
    (calls : SplitCalls lib false) (seen : Before lib 16 38 origin mem) :
    mem (.localSlot 40) = .bits 8 ∧ mem (.localSlot 42) = .bits 3 := by
  obtain ⟨tx,root,ptr,start,free,view⟩ := init.helper
  obtain ⟨m,old,path⟩ := seen.segment (srcPC := 36) (pcs := [36])
    (back := fun j => if j = 38 then some 36 else none) (by decide +kernel) (by decide) rfl
  have depth : m (.localSlot 35) = .bits 8 := by
    apply init.toStackBase.at_consumer extra clean (destPC := 36) old (pcs := [34])
      (sourcePC := 30) (by decide +kernel) rfl
    intro m t prior step
    have live := extra.batch clean view start free prior (by decide)
    exact (calls.depth.read_base step (view.held live (by simp))).2
  have width : m (.localSlot 37) = .bits 8 := by
    apply init.toStackBase.at_consumer extra clean (destPC := 36) old (pcs := [])
      (sourcePC := 34) (by decide +kernel) rfl
    intro m t prior step
    have live := extra.batch clean view start free prior (by decide)
    exact calls.lane step (view.held live (by simp))
  obtain ⟨u,ev,op⟩ := pure_step (d := 42) (fn := 501) path.single calls.power rfl
  have copy : u (.localSlot 40) = .bits 8 := by
    refine op.ops.extract (lo := 3) (len := 1) depth rfl ?_
    intro t h
    rw [←overwrite h]
    rfl
  have arg : u (.localSlot 43) = .bits 8 := by
    refine op.ops.extract (lo := 7) (len := 1) width rfl ?_
    intro t h
    rw [←overwrite h]
    rfl
  have eq := (op.moved 0 43 rfl).trans (congrArg some arg)
  refine ⟨((op.after_locals (keep := [40]) rfl (by decide)).slot_eq
    List.mem_cons_self).trans copy,op.stored.trans ?_⟩
  have result := op.answer
  generalize evs : ev.request.values = args at eq result
  cases args with
  | nil => contradiction
  | cons x xs =>
    have h : x = .bits 8 := Option.some.inj eq
    subst x
    cases xs with
    | nil => exact Option.some.inj (result.symm.trans (by rfl))
    | cons => contradiction

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
