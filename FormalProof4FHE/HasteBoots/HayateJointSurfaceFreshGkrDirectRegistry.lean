module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrDirectOrdered

@[expose] public section
/-! Recover exact registry lengths on the actual visits preceding virtual_requests. -/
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

variable {left₀ right₀ roots₀ : List Datum} {p₀ p₁ p₂ : Addr}
open Loop.Wiring.Scratch (locals_kept)
open Parents (localPointer)
variable {build : RegistryBuilders}
def directRegistryBack : Incoming
  | 44 => some 40
  | 47 => some 44
  | 49 => some 47
  | 51 => some 49
  | _ => none

theorem RegistryMethods.direct_lengths (methods : RegistryMethods lib build)
    (valid : build.Valid) (safe : RowStorage lib)
    (live : RowLive (lookupWrapper b .direct16) ℓ tx origin)
    (digits : DigitViews b origin) (roots : DirectRootView b origin)
    (prior : Before lib (lookupWrapper b .direct16) (jobSite b .direct16).build origin mem) :
    RegistrySize b mem := by
  cases b
  · obtain ⟨_,earlier,walk⟩ := prior.segment
      (back := fun j => if j = 35 then some 31 else if j = 38 then some 35 else none)
      (srcPC := 31) (pcs := [31,35]) (by decide +kernel) (by decide) (by decide)
    obtain ⟨_,step,tail⟩ := walk.uncons
    obtain ⟨views,borrow⟩ := safe.direct_inputs live digits roots (by decide) earlier
    have current := safe.prefix_live live (by decide) (by decide) earlier
    exact methods.collected (b := false) valid tail.single
      (methods.single_views step views borrow current)
  obtain ⟨_,last,walk⟩ := prior.segment
    (back := directRegistryBack) (srcPC := 47) (pcs := [47,49])
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨_,early,steps⟩ := last.segment
    (back := directRegistryBack) (srcPC := 40) (pcs := [40,44])
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨left,idx⟩ := pair_views steps (safe.direct_inputs live digits roots (by decide) early).1
  obtain ⟨_,step,tail⟩ := walk.uncons
  obtain ⟨views,borrow⟩ := safe.direct_inputs live digits roots (by decide) last
  have current := safe.prefix_live live (by decide) (by decide) last
  exact methods.collected (b := true) valid tail.single
    (methods.paired_views step views left idx borrow current)

theorem RegistrySize.jobs (data : RegistrySize b mem)
    (extra : SharedRows lib) (clean : lib.cleanup = Parents.discard)
    (view : atRow 4 root mem)
    (walk : Walk lib (lookupWrapper b .direct16) (jobSite b .direct16).initial mem after) :
    RegistrySize b after := by
  obtain ⟨rows,stored,len⟩ := data
  have subset : (jobSite b .direct16).initial.all
      (rowPrior (lookupWrapper b .direct16)).contains = true := by cases b <;> decide
  have held := row_walk (keep := [4,orderedListSlot b]) walk clean view List.mem_cons_self
    (fun _ h => extra.at_site (List.contains_iff_mem.mp (List.all_eq_true.mp subset _ h))
      (by cases b <;> decide) (by cases b <;> decide)) (by cases b <;> decide +kernel)
  exact ⟨rows,(held.slot_eq (by simp)).trans stored,len⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
