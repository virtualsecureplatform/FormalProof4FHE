module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrSharedGuard

@[expose] public section
/-! Keep the shared parameter and form allocations disjoint from the nested transcript borrow. -/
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

theorem AlgebraEntry.shared
    (st : AlgebraEntry g ℓ tx origin) (safe : RowStorage lib) (extra : SharedRows lib)
    (declared : d ∈ sharedRoots (algebraFor ver)) (live : d ∈ algebraStart)
    (base₀ : atRow d root origin) (apart₀ : tx ≠ root)
    (reach : Before lib (algebraFor ver) j origin mem)
    (pc : j ∈ rowPrior (algebraFor ver) ∨ j = 86) :
    RowKept algebraStart root origin mem := by
  have active : algebraFor ver ∈ rowFrames := by cases ver <;> decide
  have checked := List.all_eq_true.mp row_regions _ active
  simp only [rowValid,Bool.and_eq_true,decide_eq_true_eq] at checked
  have loc : inInterval (rowPrior (algebraFor ver)) (rowEnd (algebraFor ver)) j = true := by
    rcases pc with old | rfl
    · simp [inInterval,old]
    cases ver <;> rfl
  refine row_last (F := RowKept algebraStart root origin)
    (row_history reach loc checked.1.2 (algebra_bound ver) (RowKept.refl _ _ _) ?_)
  intro j m t zone _ kept trn
  have held := (kept.slot_eq (by decide)).trans st.txRef
  have ⟨code,loans⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (algebra_start_guard ver) _ zone)
  refine kept.trans (row_transition trn live (kept.address live base₀)
    (extra.at_site zone declared (by cases ver <;> decide)) safe.clean ?_ code)
  rcases Bool.or_eq_true_iff.mp loans with loan | empty
  · have same : j = 29 := by
      have h := List.contains_iff_mem.mp loan
      cases ver <;> exact List.mem_singleton.mp h
    subst j
    refine row_loan (d := 80) (by cases ver <;> rfl) (by cases ver <;> rfl) ?_ apart₀
    intro _ ops
    exact ops.extract (lo := 5) (len := 1) held (by cases ver <;> rfl)
      (fun _ ref => by rw [←overwrite ref]; cases ver <;> rfl)
  exact no_row_loans empty

theorem AlgebraEntry.flight_helper
    (st : AlgebraEntry g ℓ tx origin) (safe : RowStorage lib) (extra : SharedRows lib)
    (ptr₀ : HelperAt ver 2 n root ptr origin) (apart₀ : tx ≠ root)
    (prior : Before lib (algebraFor ver) 29 origin mem) :
    ∃ r p, tx ≠ r ∧ HelperAt ver 2 n r p mem :=
  ⟨root,ptr,apart₀,ptr₀.held (st.shared safe extra (by cases ver <;> decide)
    (by decide) ptr₀.root apart₀ prior (.inl (by cases ver <;> decide))) (by decide)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
