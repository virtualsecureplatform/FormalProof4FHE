module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathJoin

@[expose] public section
/-!
# Exclude every failed final check across vector destruction and return
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathReject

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
theorem drop_rows (ran : block run₀ cleanup method (raw j) mem s = some r)
    (term : (raw j).exit = .drop (.slot d 74827) 2936 k u)
    (body : (raw j).body.foldlM step mem = some cur) (slot : cur (.localSlot d) = vector xs) :
    r.pc = some k ∧ (∀ n, r.heap (.localSlot n) = vacant cur d (.localSlot n)) ∧
      (∀ base, Visible base cur → Visible base r.heap) := by
  obtain ⟨go,_,_,eff⟩ := dropped (i := method) (j := j) (codec := codec)
    (eval := eval) (p := HayateRustUllbcNodeServices.install p) (orders := orders)
    (read := read) (env := env) (fuel := fuel) (depth := depth) ran term body slot
  have safe := vector_owned xs
  exact ⟨go,safe.keeps eff,fun _ vis => safe.retains eff (vis.write _ _)⟩

theorem returned (ok : Accept h cleanup gas (some 67) mem s) :
    mem (.localSlot 0) = .bits 1 ∧ Walk h cleanup (some 67) mem s [] := by
  obtain ⟨_,r,_,ran,tail⟩ := proceed ok
  have props : r.pc = none ∧ r.heap (.localSlot 0) = mem (.localSlot 0) := by
    obtain ⟨cur,out,done,called,last⟩ := completed ran
    have term : (raw 67).exit = .ret := rfl
    rw [term] at called last
    have eq : cur = out := (Prod.mk.inj (Option.some.inj called)).1
    subst out
    rw [leave] at last
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp last
    have same := Prod.mk.inj (Option.some.inj eq)
    rw [← same.2]
    cases done
    exact ⟨same.1.symm,rfl⟩
  rw [props.1] at tail
  have yes := end_value tail
  refine ⟨props.2.symm.trans yes,plain ran trivial (by decide) ?_⟩
  rw [props.1]
  exact .done yes

theorem cleanup_vote (rows : mem (.localSlot 42) = vector xs)
    (ok : Accept run₀ cleanup gas (some 62) mem s) :
    mem (.localSlot 0) = .bits 1 ∧ Walk run₀ cleanup (some 62) mem s [] := by
  obtain ⟨_,r,_,ran,tail⟩ := proceed ok
  let m := ((raw 62).body.foldlM step mem).getD mem
  have body : (raw 62).body.foldlM step mem = some m := rfl
  obtain ⟨go,same,_⟩ := drop_rows (d := 42) (k := 67) (u := 44) ran rfl body (xs := xs) rows
  obtain ⟨tail,l₆₂⟩ := follow ran tail go trivial (by decide)
  obtain ⟨yes,walk⟩ := returned tail
  exact ⟨(same 0).symm.trans yes,l₆₂ walk⟩

theorem no_vote (rows : mem (.localSlot 42) = vector xs)
    (ok : Accept run₀ cleanup gas (some 57) mem s) : False := by
  obtain ⟨_,r,_,ran,tail⟩ := proceed ok
  have props : r.pc = some 62 ∧ r.heap (.localSlot 42) = vector xs ∧
      r.heap (.localSlot 0) = .bits 0 := by
    cases ran
    exact ⟨rfl,rows,rfl⟩
  rw [props.1] at tail
  have eq := props.2.2.symm.trans (cleanup_vote props.2.1 tail).1
  cases eq
theorem reject54 (rows : mem (.localSlot 42) = vector xs)
    (ok : Accept run₀ cleanup gas (some 54) mem s) : False := by
  obtain ⟨_,r,_,ran,tail⟩ := proceed ok
  have props : r.pc = some 57 ∧ r.heap (.localSlot 42) = vector xs := by
    cases ran
    exact ⟨rfl,rows⟩
  rw [props.1] at tail
  exact no_vote props.2 tail

theorem reject61 (rows : mem (.localSlot 42) = vector xs)
    (ok : Accept run₀ cleanup gas (some 61) mem s) : False := by
  obtain ⟨_,r,_,ran,tail⟩ := proceed ok
  have props : r.pc = some 57 ∧ r.heap (.localSlot 42) = vector xs := by
    cases ran
    exact ⟨rfl,rows⟩
  rw [props.1] at tail
  exact no_vote props.2 tail

theorem reject72 (rows : mem (.localSlot 42) = vector xs)
    (ok : Accept run₀ cleanup gas (some 72) mem s) : False := by
  obtain ⟨_,r,_,ran,tail⟩ := proceed ok
  have props : r.pc = some 57 ∧ r.heap (.localSlot 42) = vector xs := by
    cases ran
    exact ⟨rfl,rows⟩
  rw [props.1] at tail
  exact no_vote props.2 tail

theorem reject81 (rows : mem (.localSlot 42) = vector xs)
    (ok : Accept run₀ cleanup gas (some 81) mem s) : False := by
  obtain ⟨_,r,_,ran,tail⟩ := proceed ok
  have props : r.pc = some 57 ∧ r.heap (.localSlot 42) = vector xs := by
    cases ran
    exact ⟨rfl,rows⟩
  rw [props.1] at tail
  exact no_vote props.2 tail
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathReject
