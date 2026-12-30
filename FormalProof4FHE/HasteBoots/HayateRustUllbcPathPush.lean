module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathLeaves

@[expose] public section
/-!
# Append exactly the indexed row to the initial Rust vector
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathPush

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
open HayateRustUllbcPathAllocate (Filling setup allocate begin_fill test_index)
open HayateRustUllbcPathLeaves (query_bound leaf_bound atLeaf leaf_read)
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
theorem fill_push (valid : Valid q base) (c : Filling base q.layout k xs mem)
    (lt : k < q.layout.ids.length) (ok : k < q.leaves.length) (size : xs.length = k)
    (dst : mem (.localSlot 49) = ptr 42)
    (idx : mem (.localSlot 51) = .bits q.layout.ids[k])
    (ix₀ : mem (.localSlot 56) = .bits k)
    (ran : block run₀ cleanup method (raw 46) mem s = some r) :
    r.pc = some 49 ∧ Filling base q.layout k (xs ++ [(q.layout.ids[k],q.leaves[k])]) r.heap := by
  let m := edit (setup mem q.layout k xs) [(49,ptr 42),(51,.bits q.layout.ids[k])]
  have installed : m = mem := by
    unfold m
    rw [c.values]
    simp only [edit,List.foldl_cons,List.foldl_nil,overwrite dst,overwrite idx]
  let w := replace m (.localSlot 55) (digest q.leaves[k])
  let updated := (((raw 46).body.drop 1).foldlM step w).getD mem
  let after := edit updated [(49,.vacant),(50,.vacant)]
  let e : Row := (q.layout.ids[k],q.leaves[k])
  have body : (raw 46).body.foldlM step mem = some updated := by
    let op := Step.assign (.slot 55 1221) (.use (.copy atLeaf) true)
    change (op :: (raw 46).body.drop 1).foldlM step mem = _
    rw [List.foldlM_cons,show step mem op = _ from leaf_read valid c.toContext ix₀ ok]
    conv => lhs; rw [← installed]
    rfl
  have mv : moves 46 mem = some (request 46 [ptr 42,row e],after) := by
    rw [moves,body]
    rfl
  obtain ⟨go,heap⟩ := appended (xs := xs) (by decide +kernel) rfl ran mv rfl
    (by have := c.valid.count; omega)
  rw [heap]
  refine ⟨go,c.preserve _ ?_ rfl rfl rfl rfl rfl,rfl,rfl,rfl⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl
theorem increment (c : Filling base l k xs mem) (lt : k < l.ids.length)
    (ran : block h cleanup method (raw 49) mem s = some r) :
    r.pc = some 38 ∧ Filling base l (k+1) xs r.heap := by
  rw [← c.values] at ran
  cases ran
  refine ⟨rfl,c.preserve _ ?_ rfl rfl rfl rfl rfl,rfl,rfl,?_⟩
  · intro root
    refine Eq.trans ?_ (c.image root)
    cases root <;> rfl
  exact congrArg Datum.bits (nonwrapping (by have := c.valid.count; omega))
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathPush
