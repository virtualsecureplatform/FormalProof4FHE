module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathLevel

@[expose] public section
/-!
# Connect the inner loop guard to the current row vector
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathInner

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
open HayateRustUllbcPathOuter (Ready outer first_layer test_layer)
open HayateRustUllbcMerkleLengths (word_ne)
open HayateRustUllbcPathLevel (rows_length refRow indexed_row word_eq prepare_level reserve_level)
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
/-- The inner loop consumes one or two source rows for every
    appended parent. These inequalities rule out wrapping cursors. -/
structure Busy (base : Heap) (q : Tree) (layer pos : Nat) (xs : Rows)
    (k : Nat) (ys : Rows) (mem : Heap) : Prop extends Ready base q layer pos xs mem where
  active : layer < q.layout.height
  level : mem (.localSlot 64) = .bits (layer+1)
  next : mem (.localSlot 67) = vector ys
  index : mem (.localSlot 70) = .bits k
  bound : k ≤ xs.length
  capacity : ys.length ≤ k

def inner (mem : Heap) (q : Tree) (layer pos : Nat) (xs : Rows) (k : Nat) (ys : Rows) :=
  edit (outer mem q layer pos xs) [(64,.bits (layer+1)),(67,vector ys),(70,.bits k)]

theorem Busy.live (c : Busy base q layer pos xs k ys mem) :
    inner mem q layer pos xs k ys = mem := by
  rw [inner,c.values]
  simp only [edit,List.foldl_cons,List.foldl_nil,overwrite c.level,overwrite c.next,
    overwrite c.index]

theorem Busy.preserve (c : Busy base q layer pos xs k ys mem) (after : Heap)
    (vis : ∀ a, after (push a) = mem (push a))
    (root : after (.localSlot 1) = .pointer (address push q.layout.root) none)
    (height : after (.localSlot 2) = .bits q.layout.height)
    (proof : after (.localSlot 5) = .pointer (address push q.layout.proof) none)
    (rows : after (.localSlot 42) = vector xs) (aux : after (.localSlot 59) = .bits pos)
    (counter : after (.localSlot 60) = .bits layer)
    (level : after (.localSlot 64) = .bits (layer+1))
    (next : after (.localSlot 67) = vector ys) (index : after (.localSlot 70) = .bits k) :
    Busy base q layer pos xs k ys after :=
  ⟨c.keep after vis root height proof rows aux counter,c.active,level,next,index,c.bound,c.capacity⟩

theorem Busy.fits (c : Busy base q layer pos xs k ys mem) : k < 2^64 :=
  Nat.lt_of_le_of_lt c.bound c.size

theorem begin_layer (c : Ready base q layer pos xs mem) (lt : layer < q.layout.height)
    (ok : Accept run₀ cleanup gas (some 47) mem s) :
    ∃ n after t, n < gas ∧ Busy base q layer pos xs 0 [] after ∧
      Accept run₀ cleanup n (some 55) after t ∧ Leads run₀ cleanup 47 mem s 55 after t := by
  obtain ⟨_,r,h₁,ran,tail⟩ := proceed ok
  obtain ⟨go,c,level,count⟩ := prepare_level c lt ran
  obtain ⟨tail,l₄₇⟩ := follow ran tail go trivial (by decide)
  obtain ⟨_,r,h₂,ran,tail⟩ := proceed tail
  obtain ⟨go,c,level,next⟩ := reserve_level c level count ran
  obtain ⟨tail,l₅₀⟩ := follow ran tail go trivial (by decide)
  obtain ⟨n,r,h₃,ran,tail⟩ := proceed tail
  have start : r.pc = some 55 ∧ Busy base q layer pos xs 0 [] r.heap := by
    cases ran
    exact ⟨rfl,c.keep _ (by intro a; cases a <;> rfl) c.root c.height c.proof c.rows c.aux c.counter,
      lt,level,next,rfl,Nat.zero_le _,Nat.zero_le _⟩
  obtain ⟨tail,l₅₂⟩ := follow ran tail start.1 trivial (by decide)
  exact ⟨n,r.heap,r.state,by omega,start.2,tail,fun w => l₄₇ (l₅₀ (l₅₂ w))⟩
theorem measure (c : Busy base q layer pos xs k ys mem)
    (ran : block run₀ cleanup method (raw 55) mem s = some r) :
    r.pc = some 59 ∧ Busy base q layer pos xs k ys r.heap ∧
      r.heap (.localSlot 72) = .bits k ∧ r.heap (.localSlot 73) = .bits xs.length := by
  let m := inner mem q layer pos xs k ys
  rw [← c.live] at ran
  have mv : moves 55 m = some (request 55 [ptr 42],moved 55 m) := rfl
  obtain ⟨go,heap⟩ := rows_length (xs := xs) (by decide +kernel) rfl ran mv rfl
  rw [heap]
  exact ⟨go,c.preserve _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl,rfl,rfl⟩

theorem test_row (c : Busy base q layer pos xs k ys mem)
    (index : mem (.localSlot 72) = .bits k) (size : mem (.localSlot 73) = .bits xs.length)
    (ran : block h cleanup method (raw 59) mem s = some r) :
    r.pc = some (if k < xs.length then 64 else 65) ∧ Busy base q layer pos xs k ys r.heap := by
  let m := edit (inner mem q layer pos xs k ys) [(72,.bits k),(73,.bits xs.length)]
  have installed : m = mem := by
    unfold m
    rw [c.live]
    simp only [edit,List.foldl_cons,List.foldl_nil,overwrite index,overwrite size]
  let post := ((raw 59).body.foldlM step m).getD mem
  have body : (raw 59).body.foldlM step mem = some post := by
    conv => lhs; rw [← installed]
    rfl
  have bit : post (.localSlot 71) = .bits (decide (k < xs.length)).toNat := by
    rw [← word_lt c.fits c.size]
    rfl
  obtain ⟨go,heap,_⟩ := tested (d := 71) (x := 64) (y := 65) rfl body bit ran
  rw [heap]
  exact ⟨by simpa only [decide_eq_true_eq] using go,
    c.preserve _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathInner
