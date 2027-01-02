module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrDirectPair

@[expose] public section
/-! Preserve the proof and original digit slices through the two direct binding loops. -/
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
theorem RowStorage.extended (safe : RowStorage lib) (start : RowLive i ℓ tx origin)
    (active : i ∈ rowFrames) (pc : j ∈ rowPrior i)
    (prior : Before lib i j origin mem)
    (one : 1 ∈ keep) (proof : rowSlot i ∈ keep)
    (sub : keep.all (rowSlots i).contains = true)
    (fixed : (rowPrior i).all (guarded keep (rowMutable i) i) = true) :
    RowKept keep ℓ origin mem := by
  have checked := List.all_eq_true.mp row_regions i active
  simp only [rowValid,Bool.and_eq_true,decide_eq_true_eq] at checked
  have current (m : Heap) (held : RowKept keep ℓ origin m) : RowLive i ℓ tx m :=
    ⟨held.address proof start.proof,(held.slot_eq one).trans start.transcript,start.separate⟩
  refine row_last (lib := lib) (i := i) (j := j) (origin := origin)
    (F := RowKept keep ℓ origin) ?_
  apply row_history prior (by simp [inInterval,pc]) checked.1.2 checked.1.1.1 (RowKept.refl _ _ _)
  intro j before after zone history kept tr
  obtain ⟨code,loans⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp fixed _ zone)
  have held := current before kept
  refine kept.trans (row_transition tr proof held.proof (safe.protects zone sub) safe.clean ?_ code)
  rcases Bool.or_eq_true_iff.mp loans with loan | empty
  · exact held.borrowed safe history current active (List.contains_iff_mem.mp loan)
  exact no_row_loans empty

theorem RowStorage.direct_inputs (safe : RowStorage lib)
    (start : RowLive (lookupWrapper b .direct16) ℓ tx origin)
    (digits : DigitViews b origin) (roots : DirectRootView b origin)
    (pc : j ∈ rowPrior (lookupWrapper b .direct16))
    (prior : Before lib (lookupWrapper b .direct16) j origin mem) :
    DigitViews b mem ∧ DirectRootView b mem := by
  have held := safe.extended (keep := [1,5,6]) start (by cases b <;> decide) pc prior
    (by decide) (by cases b <;> decide) (by cases b <;> decide)
    (by cases b <;> decide +kernel)
  obtain ⟨p,q,both⟩ := digits
  obtain ⟨r,rows,ref,load,size⟩ := roots
  have loc : base (r.field (.adt 79 none) 0) = some (.allocation ℓ) := by
    have at₀ := start.proof
    have eq : rowSlot (lookupWrapper b .direct16) = 6 := by cases b <;> rfl
    rw [atRow,eq,ref] at at₀
    exact at₀
  exact ⟨⟨p,q,(held.slot_eq (by decide)).trans both⟩,r,rows,
    (held.slot_eq (by decide)).trans ref,(same_root_read loc held.cell).trans load,size⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
