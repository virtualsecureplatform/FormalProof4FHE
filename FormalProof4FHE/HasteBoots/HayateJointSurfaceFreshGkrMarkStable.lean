module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrMarked

@[expose] public section
/-! Follow the used-slot mask through dimension checks, fork, and GKR calls. -/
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

open HayateRustUllbcMirror (Mirror)
variable {flags : List Datum} {selector : PureFn}
    {mark : Nat → List Datum → List Datum → Option (List Datum)}
def markedChecks := [49,52,56,60,64,69,73,76,80,82,85]

set_option maxHeartbeats 26000000 in
theorem marked_checks :
    tracedInterval 23 45 86 markedChecks = true ∧
    markedChecks.all (fun j => (rowPrior 23).contains j && guarded [6,88] [] 23 j) = true := by
  decide +kernel

theorem AlgebraEntry.marked_until (st : AlgebraEntry g ℓ tx origin)
    (forms : SharedForms tx rows origin) (safe : RowStorage lib) (extra : SharedRows lib)
    (reader : ReadOnlyAt lib 23 22 derefVec) (marker : ReadOnlyAt lib 23 45 (markSources mark))
    (requests : ∀ m, Before lib 23 22 origin m → m (.localSlot 8) = .vector g.rows)
    (all : MarksAll mark n g.rows rows) (prior : Before lib 23 86 origin mem) :
    MarkedAt n mem := by
  refine frame_inside prior rfl marked_checks.1 (by decide) rfl
    (fun _ _ early step => st.marked_at forms safe extra reader marker requests all early step) ?_
  intro j m t here earlier step old
  have check := List.all_eq_true.mp marked_checks.2 j here
  simp only [guarded,List.contains_iff_mem,Bool.and_eq_true,Bool.or_eq_true,
    List.not_mem_nil,false_or] at check
  obtain ⟨zone,code,loans⟩ := check
  have active := (st.held (st.prefix (ver := .direct16) safe earlier (.inl zone)) (by decide)).live
    .direct16
  have kept := row_transition (slot := 6) step (by decide : 6 ∈ [6,88]) active.proof
    (safe.protects zone (by decide)) safe.clean (no_row_loans loans) code
  exact old.preserved (kept.slot_eq (by decide))

theorem AlgebraEntry.mask_preserved (st : AlgebraEntry g ℓ tx origin)
    (forms : SharedForms tx rows origin) (safe : RowStorage lib) (extra : SharedRows lib)
    (reader : ReadOnlyAt lib 23 22 derefVec) (marker : ReadOnlyAt lib 23 45 (markSources mark))
    (requests : ∀ m, Before lib 23 22 origin m → m (.localSlot 8) = .vector g.rows)
    (all : MarksAll mark n g.rows rows) (prior : Before lib 23 90 origin mem)
    (saved : SavedSlots algebraKeep mem after) : MarkedAt n after := by
  obtain ⟨_,early,path⟩ := prior.segment (pcs := [86,88]) (srcPC := 86)
    (algebra_edges .direct16).1 (algebra_bound .direct16) (by decide)
  have marked := st.marked_until forms safe extra reader marker requests all early
  have live := st.held (st.prefix (ver := .direct16) safe early (.inr rfl)) (by decide)
  have held := live.fork (ver := .direct16) safe path
  exact marked.preserved ((saved.slot_eq (by decide)).trans (held.slot_eq (by decide)))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
