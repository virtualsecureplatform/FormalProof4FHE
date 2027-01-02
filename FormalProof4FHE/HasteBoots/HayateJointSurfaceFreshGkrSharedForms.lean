module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSharedPrefix

@[expose] public section
/-! Read the same virtual forms after the preflight borrow, transcript fork and layer checks. -/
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

structure SharedForms (tx : Nat) (forms : List Datum) (m : Heap) : Prop where
  read : FullRequests 5 forms m
  apart : ∃ root, tx ≠ root ∧ atRow 5 root m

theorem SharedForms.kept
    (input : SharedForms tx rows origin) (save : SavedSlots keep origin mem) (live : 5 ∈ keep) :
    SharedForms tx rows mem := by
  obtain ⟨root,free,base₀⟩ := input.apart
  have same : SavedSlots [5] origin mem := by
    refine save.thin ?_
    simp [live]
  exact ⟨input.read.kept same,root,free,(row_kept same).address List.mem_cons_self base₀⟩

theorem SharedForms.held (input : SharedForms tx rows origin)
    (base₀ : atRow 5 root origin) (free : tx ≠ root)
    (save : RowKept keep root origin mem) (live : 5 ∈ keep) : SharedForms tx rows mem := by
  obtain ⟨⟨p,view,stored⟩⟩ := input.read
  have loc : base p = some (.allocation root) := by
    rw [atRow,view] at base₀
    exact base₀
  exact ⟨⟨p,(save.slot_eq live).trans view,stored.outer,
    (same_root_read loc save.cell).trans stored.read⟩,root,free,save.address live base₀⟩

theorem SharedForms.through_lookup (input : SharedForms tx rows origin)
    (st : AlgebraEntry g ℓ tx origin) (safe : RowStorage lib) (extra : SharedRows lib)
    (prior : Before lib (algebraFor ver) 90 origin mem)
    (saved : SavedSlots algebraKeep mem after) : SharedForms tx rows after := by
  obtain ⟨root,free,base₀⟩ := input.apart
  obtain ⟨m,early,path⟩ := prior.segment (pcs := [86,88]) (srcPC := 86)
    (algebra_edges ver).1 (algebra_bound ver) (by decide)
  have begin₀ := st.shared safe extra (by cases ver <;> decide) (by decide) base₀ free early (.inr rfl)
  have held := input.held base₀ free begin₀ (by decide)
  have live := st.held (st.prefix safe early (.inr rfl)) (by decide)
  have crossed := live.fork_shared safe path free
  exact (held.held (begin₀.address (by decide) base₀) free crossed (by decide)).kept saved (by decide)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
