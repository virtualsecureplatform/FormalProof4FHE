module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathFill

@[expose] public section
/-!
# Track the outer loop through changes to the current vector
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathOuter

open HayateRustSource (sourceBody count siteHooks)
open HayateRustUllbc (BasicBlock End Invocation Step Place Operand)
open HayateRustUllbcHeap (Heap Datum Root Address)
open HayateRustUllbcMerkleEntry (Layout method raw Context Accept proceed tested top)
open HayateRustUllbcMerkleQueries (Validated)
open HayateRustUllbcMerkleCursor (Cursor)
open HayateRustUllbcHashState (digest Output Read)
open HayateRustUllbcFixedVisible (Visible visible)
open HayateRustUllbcFixedDrops (Owned)
open HayateRustUllbcRelocate (address value push map_eq)
open HayateRustUllbcMirror (Mirror mirror enter)
open HayateRustUllbcStore (replace write store load_store)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcGroupFields (edit)
open HayateRustUllbcDriver (Handler Next Receipt block run invoke call answer)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcStack (Imports handler)
open HayateRustUllbcCall (Request Reply Service prepare)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcFixedServices (Codec)
open HayateRustUllbcTableServices (Eval)
open HayateRustUllbcNodeServices (libraryAt)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcBranchReads (present read_slot)
open HayateRustUllbcPathData (Row Rows row vector path digests Tree Valid vector_owned
  owned_value path_owned digests_owned digest_owned pointed)
open HayateRustUllbcPathPlan (Event pair single single_fields Separate Pairs Layers TreePlan parents)
open HayateRustUllbcPathOrder (Sorted Small Earlier successors ordered parents_sorted
  parents_small levels bounded distinct)
open HayateRustUllbcPathKeys (Fits faithful unique)
open HayateRustUllbcPhases (phases instructions Phase)
open HayateRustUllbcBlock (tick)
open HayateRustUllbcNodeFields (Args)
open HayateRustUllbcFixedCalls (site)
open HayateRustUllbcPathWalk (PathRun Walk Facts Copied Recorded Emits plain)
open HayateRustUllbcPathStart (Leads follow)
open HayateRustUllbcFixedResponses (local_write)
open HayateRustUllbcVectors (items element push_iff)
open HayateRustUllbcEval (vectorLen)
open HayateRustUllbcDigestAdapters (equal)
open HayateRustUllbcFixedFrame (rootAt ptr)
open HayateRustUllbcMerkleEntry (end_value)
open HayateRustUllbcMerkleTests (word_lt)
open HayateRustUllbcLeafCounter (nonwrapping)
open HayateRustUllbcPathCalls (Operation info localCalls shape request moves moved respond
  observed responding)
open HayateRustUllbcPathVectors (assigned indexed reserved appended)
open HayateRustUllbcMerkleCursor (saved)
open HayateRustUllbcMerkleBounds (guarded)
open HayateRustUllbcMerkleRead (index_read copied)
open HayateRustUllbcMove (take)
open HayateRustUllbcPathScan (validated_walk)
open HayateRustUllbcPathAllocate (Filling)
open HayateRustUllbcPathFill (initial_rows)
open HayateRustUllbcPathKeys (small_zip)
open HayateRustUllbcPathVectors (length)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n m d u t₀ x y z fuel depth gas ix : Nat}
    {bb : BasicBlock} {inv : Invocation} {l : Layout} {req : Request} {ans : Reply}
    {base mem post after out cur changed : Heap} {r : Next S} {s t : S} {pc : Option Nat}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {eval : Eval} {codec : Codec} {read : Read} {addr a b : Address}
    {vs xs₀ : List Datum} {val : Datum} {rc : Option Receipt}
    {a₀ b₀ g first second root parent : Output} {aux restAux leaves : List Output}
variable {q : Tree} {e e' : Row} {xs ys rows current prev todo : Rows}
    {level height layer idx pos start seen size : Nat}
variable {ev ev' : Event} {es events more later past : List Event}
local notation "run₀" => PathRun codec eval p orders read env cleanup fuel depth
variable {i₀ j₀ k₀ : Nat} {next : Rows}
/-- Live data at the outer loop header. Dropping the old vector may
    reclaim storage, so only occupied caller cells are preserved. -/
structure Ready (base : Heap) (q : Tree) (layer pos : Nat) (xs : Rows) (mem : Heap) : Prop where
  valid : Valid q base
  checks : Validated q.layout
  vis : Visible base mem
  root : mem (.localSlot 1) = .pointer (address push q.layout.root) none
  height : mem (.localSlot 2) = .bits q.layout.height
  proof : mem (.localSlot 5) = .pointer (address push q.layout.proof) none
  rows : mem (.localSlot 42) = vector xs
  aux : mem (.localSlot 59) = .bits pos
  counter : mem (.localSlot 60) = .bits layer
  size : xs.length < 2^64
  small : Small xs
  fit : pos ≤ q.aux.length
  le : layer ≤ q.layout.height

def outer (mem : Heap) (q : Tree) (layer pos : Nat) (xs : Rows) :=
  edit mem [(1,.pointer (address push q.layout.root) none),(2,.bits q.layout.height),
    (5,.pointer (address push q.layout.proof) none),(42,vector xs),
    (59,.bits pos),(60,.bits layer)]

theorem Ready.values (c : Ready base q layer pos xs mem) : outer mem q layer pos xs = mem := by
  simp only [outer,edit,List.foldl_cons,List.foldl_nil,overwrite c.root,overwrite c.height,
    overwrite c.proof,overwrite c.rows,overwrite c.aux,overwrite c.counter]

theorem Ready.keep (c : Ready base q layer pos xs mem) (after : Heap)
    (vis : ∀ a, after (push a) = mem (push a))
    (root : after (.localSlot 1) = .pointer (address push q.layout.root) none)
    (height : after (.localSlot 2) = .bits q.layout.height)
    (proof : after (.localSlot 5) = .pointer (address push q.layout.proof) none)
    (rows : after (.localSlot 42) = vector xs) (aux : after (.localSlot 59) = .bits pos)
    (counter : after (.localSlot 60) = .bits layer) : Ready base q layer pos xs after :=
  ⟨c.valid,c.checks,c.vis.change vis,root,height,proof,rows,aux,counter,c.size,c.small,c.fit,c.le⟩

theorem Ready.short (c : Ready base q layer pos xs mem) : q.layout.height < 2^64 :=
  Nat.lt_of_le_of_lt c.checks.shallow (by decide)

theorem Ready.count (c : Ready base q layer pos xs mem) : layer < 2^64 :=
  Nat.lt_of_le_of_lt c.le c.short

theorem Ready.used (c : Ready base q layer pos xs mem) : pos < 2^64 :=
  Nat.lt_of_le_of_lt c.fit c.valid.size
theorem first_layer (valid : Valid q base)
    (ok : Accept run₀ cleanup gas (some 0) (enter method base q.layout.args) s) :
    ∃ n after t, Ready base q 0 0 (q.layout.ids.zip q.leaves) after ∧
      Accept run₀ cleanup n (some 43) after t ∧
      Leads run₀ cleanup 0 (enter method base q.layout.args) s 43 after t := by
  obtain ⟨checks,_,_,_,c,tail,l₀⟩ := initial_rows valid ok
  obtain ⟨n,r,_,ran,tail⟩ := proceed tail
  have start : r.pc = some 43 ∧ Ready base q 0 0 (q.layout.ids.zip q.leaves) r.heap := by
    cases ran
    refine ⟨rfl,valid,checks,(visible c.image).change ?_,c.root,c.height,c.proof,c.store,
      rfl,rfl,?_,small_zip checks _,Nat.zero_le _,Nat.zero_le _⟩
    · intro a
      cases a <;> rfl
    rw [List.length_zip]
    exact Nat.lt_of_le_of_lt (min_le_left _ _) c.valid.count
  obtain ⟨tail,l₄₀⟩ := follow ran tail start.1 trivial (by decide)
  exact ⟨n,r.heap,r.state,start.2,tail,fun w => l₀ (l₄₀ w)⟩

theorem test_layer (c : Ready base q layer pos xs mem)
    (ran : block h cleanup method (raw 43) mem s = some r) :
    r.pc = some (if layer < q.layout.height then 47 else 48) ∧ Ready base q layer pos xs r.heap := by
  let m := ((raw 43).body.foldlM step (outer mem q layer pos xs)).getD mem
  have body : (raw 43).body.foldlM step mem = some m := by
    conv => lhs; rw [← c.values]
    rfl
  have bit : m (.localSlot 61) = .bits (decide (layer < q.layout.height)).toNat := by
    rw [← word_lt c.count c.short]
    rfl
  obtain ⟨go,eq,_⟩ := tested (d := 61) (x := 47) (y := 48) rfl body bit ran
  rw [eq]
  exact ⟨by simpa only [decide_eq_true_eq] using go,
    c.keep _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathOuter
