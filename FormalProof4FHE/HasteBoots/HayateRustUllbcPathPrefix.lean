module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathLone

@[expose] public section
/-!
# Lift each actual operand choice into the recursive pairing relation
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathPrefix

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
open HayateRustUllbcPathSelected (Selected selected select_row)
open HayateRustUllbcPathParity (parity test_even measure_next test_next)
open HayateRustUllbcPathSibling (pick_next pick_sibling test_sibling)
open HayateRustUllbcPathJoin (Combined jumped joined)
open HayateRustUllbcFixedDestructors (vacant dropped)
open HayateRustUllbcMerkleRead (word_ge)
open HayateRustUllbcPathReject (drop_rows cleanup_vote reject54 reject61 reject72 reject81)
open HayateRustUllbcPathStopped (height_required failed_layer)
open HayateRustUllbcPathComplete (complete exhausted)
open HayateRustUllbcPathAdvance (advance finished)
open HayateRustUllbcPathAvailable (siblings aux_load aux_length available)
open HayateRustUllbcPathConsume (Pending pick_aux consume)
open HayateRustUllbcPathOrderChildren (ordered_children)
open HayateRustUllbcPathLone (lone)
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
/-- Consuming this prefix lets any valid suffix be extended by
    exactly the hash of the prepared operands, whatever digest the
    child call returns. -/
def Extends (level : Nat) (xs : Rows) (aux : List Output) (k pos k' pos' x : Nat)
    (first second : Output) :=
  ∀ (g : Output) {es rest}, Pairs level (xs.drop k') (aux.drop pos') es rest →
    Pairs level (xs.drop k) (aux.drop pos) (pair level x first second g :: es) rest

def Assembled (h : Handler S) (cleanup : Dispose) (gas : Nat) (base : Heap) (q : Tree)
    (layer pos : Nat) (xs : Rows) (k : Nat) (ys : Rows) (j : Nat) (mem : Heap) (s : S) :=
  ∃ k' pos' x first second n after t, n < gas ∧
    Extends (layer+1) xs q.aux k pos k' pos' x first second ∧
    Combined base q layer pos' xs k' ys x first second after ∧
    Accept h cleanup n (some 100) after t ∧ Leads h cleanup j mem s 100 after t

theorem Assembled.before (done : Assembled h cleanup n base q layer pos xs k ys i after t)
    (less : n < gas) (link : Leads h cleanup j mem s i after t) :
    Assembled h cleanup gas base q layer pos xs k ys j mem s := by
  obtain ⟨_,_,_,_,_,_,_,_,lt,e,c,tail,rest⟩ := done
  exact ⟨_,_,_,_,_,_,_,_,Nat.lt_trans lt less,e,c,tail,fun w => link (rest w)⟩

theorem front {α : Type} {a : α} {l : List α} (hit : l[k]? = some a) :
    l.drop k = a :: l.drop (k+1) := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
  rw [List.drop_eq_getElem_cons lt,eq]

theorem from_pair (c : Selected base q layer pos xs k ys x g mem)
    (even : x%2 = 0) (hit : xs[k+1]? = some (x+1,b₀))
    (ok : Accept run₀ cleanup gas (some 95) mem s) :
    Assembled run₀ cleanup gas base q layer pos xs k ys 95 mem s := by
  obtain ⟨_,_,_,lt,out,tail,link⟩ := joined c hit ok
  refine ⟨_,_,_,_,_,_,_,_,lt,?_,out,tail,fun w => link w⟩
  intro result es rest suffix
  rw [front c.hit,front hit]
  exact .join even result suffix
theorem from_lone (c : Selected base q layer pos xs k ys x g mem)
    (apart : Separate x (xs.drop (k+1)))
    (ok : Accept run₀ cleanup gas (some 83) mem s) :
    Assembled run₀ cleanup gas base q layer pos xs k ys 83 mem s := by
  obtain ⟨b₀,_,_,_,hit,lt,out,tail,link⟩ := lone c ok
  refine ⟨_,_,_,_,_,_,_,_,lt,?_,out,tail,fun w => link w⟩
  intro result es rest suffix
  rw [front c.hit,front hit]
  have eq : pair (layer+1) x (if x%2 = 0 then g else b₀) (if x%2 = 0 then b₀ else g) result =
      single (layer+1) x g b₀ result := by
    unfold single
    split <;> rfl
  rw [eq]
  exact .lone apart result suffix
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathPrefix
