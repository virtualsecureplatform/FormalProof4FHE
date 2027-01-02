module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRoleReached

@[expose] public section
/-! Track shared roots across wrapper loops, including the paired digit transcript reborrow. -/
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

theorem pair_digit_loan
    (clean : lib.cleanup = Parents.discard)
    (prior : Parents.History lib 13 12 origin mem (RowKept keep root origin))
    (start : origin (.localSlot 1) = txCell tx) (one : 1 ∈ keep) (free : tx ≠ root) :
    RowLoans 13 12 root keep mem := by
  obtain ⟨_,held,path⟩ := prior.segment (pcs := [7]) (srcPC := 7) (back := rowBack 13)
    (by decide +kernel) (by decide) rfl
  obtain ⟨_,op,save⟩ := ImportAt.exit (keep := [17]) (no_call_import rfl)
    clean path.single rfl
  have arg := op.extract (lo := 5) (len := 1) (dst := 17) (val := txCell tx)
    ((held.slot_eq one).trans start) rfl (fun _ h => by rw [←overwrite h];rfl)
  refine row_loan (d := 17) rfl rfl ?_ free
  intro _ ops
  exact ((ops.kept (keep := [17]) rfl).slot_eq List.mem_cons_self).trans
    ((save.slot_eq List.mem_cons_self).trans arg)

theorem shared_wrapper_loan
    (clean : lib.cleanup = Parents.discard)
    (prior : Parents.History lib i j origin mem (RowKept keep root origin))
    (start : origin (.localSlot 1) = txCell tx) (one : 1 ∈ keep) (free : tx ≠ root)
    (outer : i ∈ rowOuter) (mutable : j ∈ rowMutable i) :
    RowLoans i j root keep mem := by
  simp only [rowOuter,List.mem_cons,List.not_mem_nil,or_false] at outer
  rcases outer with rfl|rfl|rfl|rfl <;>
    simp only [rowMutable,List.mem_singleton] at mutable <;> try contradiction
  all_goals subst j
  · exact pair_digit_loan clean prior start one free
  have ref := ((row_last prior).slot_eq one).trans start
  refine row_loan (d := 9) rfl rfl ?_ free
  intro _ ops
  exact ops.extract (lo := 21) (len := 1) ref rfl (fun _ h => by rw [←overwrite h];rfl)

theorem SharedRows.wrapper (guarded₀ : SharedRows lib)
    (clean : lib.cleanup = Parents.discard)
    (view : atRow d root origin)
    (start : origin (.localSlot 1) = txCell tx) (free : tx ≠ root)
    (prior : Before lib i j origin mem)
    (reach : j ∈ rowPrior i ∨ j = rowEnd i)
    (outer : i ∈ rowOuter) (active : i ∈ rowFrames) (shared : d ∈ sharedRoots i)
    (live : d ∈ keep) (one : 1 ∈ keep) (sub : keep.all (sharedSlots i).contains = true)
    (fixed : (rowPrior i).all (guarded keep (rowMutable i) i) = true) :
    RowKept keep root origin mem := by
  have checked := List.all_eq_true.mp row_regions _ active
  simp only [rowValid,Bool.and_eq_true,decide_eq_true_eq] at checked
  have loc : inInterval (rowPrior i) (rowEnd i) j = true := by
    rcases reach with old | rfl <;> simp_all only [inInterval,List.contains_iff_mem,
      Bool.or_eq_true,beq_iff_eq,true_or,or_true]
  refine row_last (F := RowKept keep root origin)
    (row_history prior loc checked.1.2 checked.1.1.1 (RowKept.refl _ _ _) ?_)
  intro j m t zone history kept trn
  obtain ⟨code,loans⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp fixed j zone)
  refine kept.trans (row_transition trn live (kept.address live view)
    (guarded₀.at_site zone shared sub) clean ?_ code)
  rcases Bool.or_eq_true_iff.mp loans with loan | empty
  · exact shared_wrapper_loan clean history start one free outer (List.contains_iff_mem.mp loan)
  exact no_row_loans empty

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
