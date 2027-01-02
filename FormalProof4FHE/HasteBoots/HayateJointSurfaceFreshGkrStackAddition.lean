module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackInterval

@[expose] public section
/-! Bound the Rust integer cast and wrapping addition in both batch wrappers. -/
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
def padBack (b : Bool) : Incoming := fun j =>
  if j = stackPC b 73 then some (stackPC b 69) else
  if j = stackPC b 69 then some (stackPC b 65) else none

theorem BatchDepth.operands (calls : BatchDepth lib b) (extra : SharedRows lib)
    (clean : lib.cleanup = Parents.discard)
    (view : HelperAt .direct16 3 n root ptr origin)
    (start : origin (.localSlot 1) = txCell tx) (free : tx ≠ root)
    (gates₀ : origin (.localSlot (digitReg b 5)) = .bits k)
    (fit : k < 2^64) (small : Nat.clog 2 k < 64)
    (prior : Before lib (stackFrame b) (stackPC b 73) origin mem) :
    mem (.localSlot (depthReg b)) = .bits n ∧
    mem (.localSlot (stackReg b 143)) = .bits (Nat.clog 2 k) := by
  obtain ⟨_,seen,walk⟩ := prior.segment (srcPC := stackPC b 65) (back := padBack b)
    (pcs := [stackPC b 65,stackPC b 69]) (by cases b <;> decide +kernel)
    (by cases b <;> decide) (by cases b <;> decide)
  have kept := extra.batch clean view start free seen (by cases b <;> decide)
  exact calls.bits fit small ((kept.slot_eq (by simp)).trans gates₀)
    (calls.at_padding extra clean view start free seen) walk

theorem initial_ops (ops : Locals i j mem after)
    (fixed : (source i j).any (fun b =>
      (b.body.drop l).all (Loop.Wiring.Scratch.operation [d])) = true)
    (value₀ : readPart i j 0 l d mem = some v) :
    after (.localSlot d) = v := by
  obtain ⟨_,hit,run⟩ := ops
  obtain ⟨_,early,late⟩ := splitSteps (n := l) run
  simp only [readPart,hit,Option.bind_eq_bind,Option.bind_some,List.drop_zero,
    early,pure,Option.some.injEq] at value₀
  rw [hit,Option.any_some] at fixed
  exact ((Loop.Wiring.Scratch.locals_kept late fixed).slot_eq List.mem_cons_self).trans value₀

theorem stacked_addition (ops : Locals (stackFrame b) (stackPC b 73) mem after)
    (depth₀ : mem (.localSlot (depthReg b)) = .bits n)
    (log : mem (.localSlot (stackReg b 143)) = .bits k)
    (small : k < 64) (fit : n+k < 2^64) :
    after (.localSlot (stackReg b 145)) = .bits (n+k) := by
  have scalar : wrappedDepth n (k % 2^32 % 2^64) = n+k := by
    rw [Nat.mod_eq_of_lt (show k < 2^32 by omega),
      Nat.mod_eq_of_lt (show k < 2^64 by omega),wrappedDepth_eq fit]
  apply initial_ops ops (l := 9) (by cases b <;> rfl)
  rw [←scalar,←overwrite depth₀,←overwrite log]
  cases b <;> rfl

theorem RowImport.exit (safe : RowImport lib i j slot keep) (live : slot ∈ keep)
    (ref : atRow slot ℓ mem) (clean : lib.cleanup = Parents.discard)
    (tr : Transition lib i j mem after)
    (fixed : (source i j).any (fun b =>
      b.body.all (Loop.Wiring.Scratch.operation [slot])) = true)
    (code : plainExit keep i j = true) :
    ∃ m, Locals i j mem m ∧ RowKept keep ℓ m after := by
  obtain ⟨p,_,_,valid,rfl,rfl,rfl⟩ := tr
  simp only [plainExit,valid.hit,Option.any_some,Bool.and_eq_true] at code
  have ops : Locals i p.number p.mem p.middle := ⟨_,valid.hit,valid.localRun⟩
  have at₀ := (row_kept (ops.kept fixed)).address List.mem_cons_self ref
  exact ⟨_,ops,row_exit safe live at₀ clean (no_row_loans code.2)
    code.1 valid.hit rfl valid.localRun valid.called valid.leaves⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
