module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathFields

@[expose] public section
/-!
# Recover both values copied from each selected row
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathSelected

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
open HayateRustUllbcPathInner (Busy inner begin_layer measure test_row)
open HayateRustUllbcPathFields (checked part row_load row_part copy_part elementAt pick)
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
/-- Values copied out of the row reference before the parity test. -/
structure Selected (base : Heap) (q : Tree) (layer pos : Nat) (xs : Rows)
    (k : Nat) (ys : Rows) (x : Nat) (g : Output) (mem : Heap) : Prop
    extends Busy base q layer pos xs k ys mem where
  hit : xs[k]? = some (x,g)
  key : mem (.localSlot 75) = .bits x
  node : mem (.localSlot 76) = digest g

def selected (mem : Heap) (q : Tree) (layer pos : Nat) (xs : Rows)
    (k : Nat) (ys : Rows) (x : Nat) (g : Output) :=
  edit (inner mem q layer pos xs k ys) [(75,.bits x),(76,digest g)]

theorem Selected.values (c : Selected base q layer pos xs k ys x g mem) :
    selected mem q layer pos xs k ys x g = mem := by
  rw [selected,c.live]
  simp only [edit,List.foldl_cons,List.foldl_nil,overwrite c.key,overwrite c.node]

theorem Selected.limit (c : Selected base q layer pos xs k ys x g mem) : x < 2^32 :=
  c.small (x,g) (List.mem_of_getElem? c.hit)

theorem Selected.lt (c : Selected base q layer pos xs k ys x g mem) : k < xs.length :=
  (List.getElem?_eq_some_iff.mp c.hit).choose

theorem Selected.succ (c : Selected base q layer pos xs k ys x g mem) : k+1 < 2^64 :=
  Nat.lt_of_le_of_lt c.lt c.size
theorem select_row (c : Busy base q layer pos xs k ys mem)
    (ptr₀ : mem (.localSlot 77) = refRow k) (hit : xs[k]? = some (x,g))
    (ran : block h cleanup method (raw 69) mem s = some r) :
    r.pc = some 73 ∧ Selected base q layer pos xs k ys x g r.heap ∧
      r.heap (.localSlot 85) = .bits x ∧ Copied 69 1 75 mem := by
  let m := edit (inner mem q layer pos xs k ys) [(77,refRow k)]
  have installed : m = mem := by
    unfold m
    rw [c.live]
    simp only [edit,List.foldl_cons,List.foldl_nil,overwrite ptr₀]
  let prior := edit m [(79,.vacant),(78,.vacant),(75,.vacant)]
  let fst := replace prior (.localSlot 75) (.bits x)
  let reset := replace fst (.localSlot 76) .vacant
  let snd := replace reset (.localSlot 76) (digest g)
  let post := (((raw 69).body.drop 7).foldlM step snd).getD mem
  have left : step prior (copy_part 77 74837 0 827 75) = some fst :=
    part rfl hit rfl _ _ _ _ (.inl rfl) rfl
  have right : step reset (copy_part 77 74837 1 1221 76) = some snd :=
    part rfl hit rfl _ _ _ _ (.inr rfl) rfl
  have body : (raw 69).body.foldlM step mem = some post := by
    conv => lhs; rw [← installed]
    change (copy_part 77 74837 0 827 75 :: (raw 69).body.drop 5).foldlM step prior = _
    rw [List.foldlM_cons,left]
    change (copy_part 77 74837 1 1221 76 :: (raw 69).body.drop 7).foldlM step reset = _
    rw [List.foldlM_cons,right]
    rfl
  obtain ⟨go,heap⟩ := checked (j := 73) (u := 58) (d := 86)
    (reason := .remainder (.copy (.slot 102 827))) rfl body ran
  rw [heap]
  refine ⟨go,⟨c.preserve _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl,hit,rfl,rfl⟩,rfl,?_⟩
  intro svc out run
  rw [← installed] at run
  change [copy_part 77 74837 0 827 75].foldlM step prior = some out at run
  rw [List.foldlM_cons,left] at run
  cases run
  exact ⟨x,rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathSelected
