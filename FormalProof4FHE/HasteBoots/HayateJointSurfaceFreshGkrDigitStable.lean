module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrDigitStorage

@[expose] public section
/-! Preserve the caller-owned digit arrays through the binding loops. -/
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

variable {coins trials pt cur scs : List Datum} {oracle₀ : PureFn}

open Parents (localPointer)
variable {data : Datum} {aux₀ : Nat}

variable {ops₀ : LeafOperations}
variable {pulled : LeafQuery}

variable {total : List Datum → List Datum → Nat → Option Bool} {matrix : List Datum}
    {reps : List Datum} {rep : Datum} {targets : List Datum}

variable {chooseClaims : SelectClaims}

open Loop.Wiring.Prelude (okValue)
variable {claims : Datum}
variable {cut batch gateCols rawCols : List Datum} {n₁ : Nat} {aggregate : Datum}
variable {proj : ProjectionOps}
open HayateRustUllbcHeap (Address)
variable {sources maskPtr cells : Addr} {roots : Nat → Digest} {grid : Nat → List Datum}
    {retained : List Nat} {key₀ : Digest}
variable {ops₁ : AliasOps} {early : Nat} {idx₀ : Option Nat} {before₀ : Heap}
open Loop.StdLib (iterator)
open HayateRustUllbcHeap (read address operand)
open HayateRustUllbcMove (take)
variable {watch : Heap → Option Root}

theorem digit_watch (active : watch ∈ digitWatches i)
    (slot₀ : after (.localSlot 5) = mem (.localSlot 5)) : watch after = watch mem := by
  unfold digitWatches at active
  split at active <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at active
  · rcases active with rfl | rfl <;> rw [pairWatch,pairWatch,slot₀]
  · subst watch
    rw [pointerWatch,pointerWatch,slot₀]

theorem DigitStorage.kept (store : DigitStorage lib)
    (live : watch ∈ digitWatches i) (clean : lib.cleanup = Parents.discard)
    (tracked : watch origin = some (.allocation root))
    (start : origin (.localSlot 1) = txCell tx) (free : tx ≠ root)
    (prior : Before lib i j origin mem)
    (reach : j ∈ rowPrior i)
    (outer : i ∈ rowOuter) (active : i ∈ rowFrames)
    (fixed : (rowPrior i).all (guarded [1,5] (rowMutable i) i) = true) :
    RowKept [1,5] root origin mem := by
  have checked := List.all_eq_true.mp row_regions _ active
  simp only [rowValid,Bool.and_eq_true,decide_eq_true_eq] at checked
  have stable : StableWatch [1,5] watch :=
    fun save => digit_watch live (save.slot_eq (by decide))
  refine row_last (F := RowKept [1,5] root origin)
    (row_history prior (by simp [inInterval,reach]) checked.1.2 checked.1.1.1
      (RowKept.refl _ _ _) ?_)
  intro j m t zone history kept trn
  obtain ⟨code,loans⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp fixed j zone)
  have ref := (digit_watch live (kept.slot_eq (by decide))).trans tracked
  refine kept.trans (cell_transition trn stable ref (store i j zone watch live) clean ?_ code)
  rcases Bool.or_eq_true_iff.mp loans with loan | empty
  · exact shared_wrapper_loan clean history start (by decide) free outer (List.contains_iff_mem.mp loan)
  exact no_row_loans empty

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
