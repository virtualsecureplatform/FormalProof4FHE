module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackAddition

@[expose] public section
/-! Deliver the bound on the padded variable count to verify_stacked_virtual. -/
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
def depthSuffix (b : Bool) := [77,81,86,91,98,102,106].map (stackPC b)

theorem depth_suffix (b : Bool) :
    tracedInterval (stackFrame b) (stackPC b 73) (stackPC b 110) (depthSuffix b) = true ∧
    (depthSuffix b).all (rowPrior (stackFrame b)).contains = true ∧
    (depthSuffix b).all (plainBlock [3,stackReg b 145] (stackFrame b)) = true := by
  cases b <;> decide +kernel

structure StackBase (b : Bool) (n k : Nat) (m : Heap) : Prop where
  gates : m (.localSlot (digitReg b 5)) = .bits k
  fit : k < 2^64
  log : Nat.clog 2 k < 64
  sum : n + Nat.clog 2 k + 3 < 2^64
  helper : ∃ tx root ptr, m (.localSlot 1) = txCell tx ∧ tx ≠ root ∧
    HelperAt .direct16 3 n root ptr m

theorem StackBase.total (init : StackBase b n k origin) (calls : BatchDepth lib b)
    (extra : SharedRows lib) (clean : lib.cleanup = Parents.discard)
    (prior : Before lib (stackFrame b) (stackPC b 110) origin mem) :
    mem (.localSlot (stackReg b 145)) = .bits (n + Nat.clog 2 k) := by
  obtain ⟨tx,root,ptr,start,free,view⟩ := init.helper
  obtain ⟨region,inside,code⟩ := depth_suffix b
  have preserve (j : Nat) (zone : j ∈ rowPrior (stackFrame b)) :=
    extra.at_site zone (d := 3) (keep := [3,stackReg b 145])
      (by cases b <;> decide) (by cases b <;> decide)
  refine interval_fact (F := fun m => m (.localSlot (stackReg b 145)) = .bits (n + Nat.clog 2 k))
    prior region (by cases b <;> decide) (by cases b <;> decide) ?_ ?_
  · intro m t at₀ step
    have active : stackPC b 73 ∈ rowPrior (stackFrame b) := by cases b <;> decide
    have current := extra.batch clean view start free at₀ active
    obtain ⟨a,c⟩ := calls.operands extra clean view start free init.gates init.fit init.log at₀
    obtain ⟨_,ops,held⟩ := (preserve _ active).exit List.mem_cons_self
      (current.address (by simp) view.root) clean step (by cases b <;> rfl) (by cases b <;> rfl)
    have fit := init.sum
    exact (held.slot_eq (by simp)).trans (stacked_addition ops a c init.log (by omega))
  intro j m t zone older data step
  obtain ⟨fixed,loans⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp code _ zone)
  have active := List.contains_iff_mem.mp (List.all_eq_true.mp inside _ zone)
  have current := extra.batch clean view start free older active
  have held := row_transition step List.mem_cons_self (current.address (by simp) view.root)
    (preserve j active) clean (no_row_loans loans) fixed
  exact (held.slot_eq (by simp)).trans data

theorem StackBase.transmitted (init : StackBase b n k origin) (calls : BatchDepth lib b)
    (extra : SharedRows lib) (clean : lib.cleanup = Parents.discard)
    (jobs : JobMethods lib make (jobSite b .batch))
    (first : Nested lib (stackFrame b) (stackPC b 122) 22 origin after) :
    after (.localSlot 3) = .bits (n + Nat.clog 2 k) := by
  obtain ⟨m,prior,sent⟩ := first
  obtain ⟨_,seen,walk⟩ := prior.segment (back := (jobSite b .batch).previous)
    (srcPC := stackPC b 110) (pcs := [stackPC b 110,stackPC b 116])
    (by cases b <;> decide +kernel) (by cases b <;> decide) (by cases b <;> decide)
  obtain ⟨_,read,tail⟩ := walk.uncons
  obtain ⟨_,_,_,ops,_,rfl,args⟩ := sent.unpack (keep := []) (by cases b <;> rfl)
  have rows : ReadOnlyAt lib (stackFrame b) (stackPC b 110) derefVec := by
    cases b <;> exact jobs.rows
  have forms : ReadOnlyAt lib (stackFrame b) (stackPC b 116) derefVec := by
    cases b <;> exact jobs.forms
  obtain ⟨_,prep,out⟩ := ImportAt.exit (keep := [stackReg b 179]) rows.imports clean read
    (by cases b <;> rfl)
  have total := init.total calls extra clean seen
  have copy := prep.extract (lo := 12) (len := 1) (dst := stackReg b 179)
    (val := .bits (n + Nat.clog 2 k)) total (by cases b <;> rfl)
    (fun _ h => by rw [←overwrite h];cases b <;> rfl)
  have final := unchanged_import tail.single clean
    (forms.imports (keep := [stackReg b 179])) (by cases b <;> rfl)
  have held := out.trans (final.trans (ops.kept (by cases b <;> rfl)))
  exact (args 2 (stackReg b 179) (by cases b <;> rfl)).trans
    (congrArg (value push) ((held.slot_eq List.mem_cons_self).trans copy))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
