module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathPush

@[expose] public section
/-!
# Recover the full row vector from an arbitrary accepted check_multi run
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathFill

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
open HayateRustUllbcPathPush (increment fill_push)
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
theorem iteration (valid : Valid q base) (checks : Validated q.layout)
    (c : Filling base q.layout k ((q.layout.ids.zip q.leaves).take k) mem)
    (lt : k < q.layout.ids.length) (ok : Accept run₀ cleanup gas (some 39) mem s) :
    ∃ n after t, n < gas ∧
      Filling base q.layout (k+1) ((q.layout.ids.zip q.leaves).take (k+1)) after ∧
      Accept run₀ cleanup n (some 38) after t ∧ Leads run₀ cleanup 39 mem s 38 after t := by
  have size := checks.matched.trans valid.count
  have bound : k < (q.layout.ids.zip q.leaves).length := by rw [List.length_zip]; omega
  rw [List.take_succ_eq_append_getElem bound,List.getElem_zip]
  obtain ⟨_,r,h₁,ran,tail⟩ := proceed ok
  obtain ⟨go,c,dst,idx⟩ := query_bound c ran
  obtain ⟨tail,l₃₉⟩ := follow ran tail go trivial (by decide)
  obtain ⟨_,r,h₂,ran,tail⟩ := proceed tail
  obtain ⟨go,c,dst,x,idx⟩ := leaf_bound c lt dst idx ran
  obtain ⟨tail,l₄₂⟩ := follow ran tail go trivial (by decide)
  obtain ⟨_,r,h₃,ran,tail⟩ := proceed tail
  obtain ⟨go,c⟩ := fill_push valid c lt (by omega)
    (by rw [List.length_take]; omega) dst x idx ran
  obtain ⟨tail,l₄₆⟩ := follow ran tail go trivial (by decide)
  obtain ⟨n,r,h₄,ran,tail⟩ := proceed tail
  obtain ⟨go,c⟩ := increment c lt ran
  obtain ⟨tail,l₄₉⟩ := follow ran tail go trivial (by decide)
  exact ⟨n,r.heap,r.state,by omega,c,tail,fun w => l₃₉ (l₄₂ (l₄₆ (l₄₉ w)))⟩
theorem fill (valid : Valid q base) (checks : Validated q.layout)
    (c : Filling base q.layout k ((q.layout.ids.zip q.leaves).take k) mem)
    (le : k ≤ q.layout.ids.length) (ok : Accept run₀ cleanup gas (some 38) mem s) :
    ∃ n after t, Filling base q.layout q.layout.ids.length (q.layout.ids.zip q.leaves) after ∧
      Accept run₀ cleanup n (some 40) after t ∧ Leads run₀ cleanup 38 mem s 40 after t := by
  induction gas using Nat.strongRecOn generalizing k mem s with
  | ind gas ih =>
    obtain ⟨_,r,h₁,ran,tail⟩ := proceed ok
    obtain ⟨go,c⟩ := test_index c le ran
    by_cases lt : k < q.layout.ids.length
    · rw [ite_eq_left lt] at go
      obtain ⟨tail,l₃₈⟩ := follow ran tail go trivial (by decide)
      obtain ⟨n,_,_,h₂,c,tail,l₃₉⟩ := iteration valid checks c lt tail
      obtain ⟨_,m,t,c,tail,back⟩ := ih n (by omega) c lt tail
      exact ⟨_,m,t,c,tail,fun w => l₃₈ (l₃₉ (back w))⟩
    rw [ite_eq_right lt] at go
    obtain ⟨tail,l₃₈⟩ := follow ran tail go trivial (by decide)
    have eq : k = q.layout.ids.length := by omega
    subst k
    rw [List.take_of_length_le (by rw [List.length_zip]; omega)] at c
    exact ⟨_,_,_,c,tail,fun w => l₃₈ w⟩

theorem initial_rows (valid : Valid q base)
    (ok : Accept run₀ cleanup gas (some 0) (enter method base q.layout.args) s) :
    Validated q.layout ∧
    ∃ n after t, Filling base q.layout q.layout.ids.length (q.layout.ids.zip q.leaves) after ∧
      Accept run₀ cleanup n (some 40) after t ∧
      Leads run₀ cleanup 0 (enter method base q.layout.args) s 40 after t := by
  obtain ⟨checks,_,_,_,c,tail,l₀⟩ := validated_walk (q := q) valid.layout ok
  obtain ⟨_,_,_,c,tail,l₃₀⟩ := begin_fill c tail
  obtain ⟨n,after,t,c,tail,l₃₈⟩ := fill (k := 0) valid checks c (Nat.zero_le _) tail
  exact ⟨checks,n,after,t,c,tail,fun w => l₀ (l₃₀ (l₃₈ w))⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathFill
