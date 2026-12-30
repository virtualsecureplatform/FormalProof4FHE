module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathVectors

@[expose] public section
/-!
# Allocate the row vector and check the pairing loop counter
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathAllocate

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
structure Filling (base : Heap) (l : Layout) (k : Nat) (rows : Rows) (mem : Heap) : Prop
    extends Context base l mem where
  count : mem (.localSlot 17) = .bits l.ids.length
  store : mem (.localSlot 42) = vector rows
  counter : mem (.localSlot 44) = .bits k

def setup (mem : Heap) (l : Layout) (k : Nat) (rows : Rows) :=
  edit (edit mem l.params) [(17,.bits l.ids.length),(42,vector rows),(44,.bits k)]

theorem Filling.values (c : Filling base l k rows mem) : setup mem l k rows = mem := by
  rw [setup,c.ready]
  simp only [edit,List.foldl_cons,List.foldl_nil,overwrite c.count,overwrite c.store,
    overwrite c.counter]

theorem allocate (c : Cursor base l l.ids.length mem)
    (ran : block run₀ cleanup method (raw 30) mem s = some r) :
    r.pc = some 35 ∧ Context base l r.heap ∧
      r.heap (.localSlot 17) = .bits l.ids.length ∧ r.heap (.localSlot 42) = vector [] := by
  let m := saved mem l l.ids.length
  rw [← c.installed] at ran
  have mv : moves 30 m = some (request 30 [.bits l.ids.length],moved 30 m) := rfl
  obtain ⟨go,heap⟩ := reserved (by decide +kernel) rfl ran mv c.valid.count
  rw [heap]
  refine ⟨go,c.preserve _ ?_ rfl rfl rfl rfl rfl,rfl,rfl⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl

theorem begin_fill (c : Cursor base l l.ids.length mem)
    (ok : Accept run₀ cleanup gas (some 30) mem s) :
    ∃ n after t, Filling base l 0 [] after ∧ Accept run₀ cleanup n (some 38) after t ∧
      Leads run₀ cleanup 30 mem s 38 after t := by
  obtain ⟨_,r,_,ran,tail⟩ := proceed ok
  obtain ⟨go,c,count,store⟩ := allocate c ran
  obtain ⟨tail,l₃₀⟩ := follow ran tail go trivial (by decide)
  obtain ⟨n,r,_,ran,tail⟩ := proceed tail
  have start : r.pc = some 38 ∧ Filling base l 0 [] r.heap := by
    cases ran
    refine ⟨rfl,c.preserve _ ?_ c.root c.height c.ids c.leaves c.proof,count,store,rfl⟩
    intro root
    refine Eq.trans ?_ (c.image root)
    cases root <;> rfl
  obtain ⟨tail,l₃₅⟩ := follow ran tail start.1 trivial (by decide)
  exact ⟨n,r.heap,r.state,start.2,tail,fun w => l₃₀ (l₃₅ w)⟩
theorem test_index (c : Filling base l k rows mem) (le : k ≤ l.ids.length)
    (ran : block h cleanup method (raw 38) mem s = some r) :
    r.pc = some (if k < l.ids.length then 39 else 40) ∧ Filling base l k rows r.heap := by
  let before := setup mem l k rows
  let m := ((raw 38).body.foldlM step before).getD mem
  have body : (raw 38).body.foldlM step mem = some m := by
    conv => lhs; rw [← c.values]
    rfl
  have bit : m (.localSlot 45) = .bits (decide (k < l.ids.length)).toNat := by
    rw [← word_lt (Nat.lt_of_le_of_lt le c.valid.count) c.valid.count]
    rfl
  obtain ⟨go,eq,_⟩ := tested (d := 45) (x := 39) (y := 40) rfl body bit ran
  rw [eq]
  refine ⟨by simpa only [decide_eq_true_eq] using go,
    c.preserve _ ?_ rfl rfl rfl rfl rfl,rfl,rfl,rfl⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathAllocate
