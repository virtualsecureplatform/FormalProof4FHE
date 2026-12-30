module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathOuter

@[expose] public section
/-!
# Recover vector lengths, row addresses and the exact Rust layer byte
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathLevel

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
theorem rows_length (loc : j ∈ localCalls) (op : (info j).op = .length)
    (ran : block run₀ cleanup method (raw j) mem s = some r)
    (mv : moves j mem = some (request j [ptr 42],after))
    (stored : after (.localSlot 42) = vector xs) :
    r.pc = some (info j).next ∧
      r.heap = replace after (.localSlot (info j).dst) (.bits xs.length) := by
  have load : (rootAt 42).load after = some (.vector (xs.map row)) := by
    change (after (.localSlot 42)).present = _
    rw [stored]
    rfl
  simpa only [List.length_map] using length loc op ran mv load

def refRow (k : Nat) := Datum.pointer (.element (rootAt 42) k) none

theorem indexed_row (loc : j ∈ localCalls) (op : (info j).op = .index)
    (ran : block run₀ cleanup method (raw j) mem s = some r)
    (mv : moves j mem = some (request j [ptr 42,.bits k],after))
    (stored : after (.localSlot 42) = vector xs) (size : xs.length < 2^64)
    (lt : k < xs.length) :
    r.pc = some (info j).next ∧
      r.heap = replace after (.localSlot (info j).dst) (refRow k) := by
  have load : (rootAt 42).load after = some (.vector (xs.map row)) := by
    change (after (.localSlot 42)).present = _
    rw [stored]
    rfl
  refine indexed (val := row xs[k]) loc op ran mv load (by rwa [List.length_map]) ?_
  rw [List.getElem?_map,List.getElem?_eq_getElem lt]
  rfl

theorem word_eq (small : x < 2^64) (short : y < 2^64) :
    (HayateRustWordEval.apply (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) .eq).toNat =
      (decide (x = y)).toNat := by
  rw [HayateRustWordEval.apply,HayateRustWordEval.flag_eq]
  by_cases eq : x = y
  · subst x; simp
  have diff : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := by
    intro same
    have e := congrArg BitVec.toNat same
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt short] at e
    exact eq e
  rw [beq_eq_false_iff_ne.mpr diff,decide_eq_false eq]
theorem prepare_level (c : Ready base q layer pos xs mem) (lt : layer < q.layout.height)
    (ran : block run₀ cleanup method (raw 47) mem s = some r) :
    r.pc = some 50 ∧ Ready base q layer pos xs r.heap ∧
      r.heap (.localSlot 64) = .bits (layer+1) ∧ r.heap (.localSlot 68) = .bits xs.length := by
  let m := outer mem q layer pos xs
  rw [← c.values] at ran
  have mv : moves 47 m = some (request 47 [ptr 42],moved 47 m) := rfl
  obtain ⟨go,heap⟩ := rows_length (xs := xs) (by decide +kernel) rfl ran mv rfl
  rw [heap]
  refine ⟨go,c.keep _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl,?_,rfl⟩
  have le := c.checks.shallow
  have add : layer + 1 < 2^64 := by omega
  change Datum.bits (((BitVec.ofNat 64 layer + BitVec.ofNat 64 1).toNat % 2^64) % 2^8) = _
  rw [nonwrapping add,Nat.mod_eq_of_lt add,Nat.mod_eq_of_lt (show layer+1 < 2^8 by omega)]

theorem reserve_level (c : Ready base q layer pos xs mem)
    (level : mem (.localSlot 64) = .bits (layer+1))
    (count : mem (.localSlot 68) = .bits xs.length)
    (ran : block run₀ cleanup method (raw 50) mem s = some r) :
    r.pc = some 52 ∧ Ready base q layer pos xs r.heap ∧
      r.heap (.localSlot 64) = .bits (layer+1) ∧ r.heap (.localSlot 67) = vector [] := by
  let m := edit (outer mem q layer pos xs) [(68,.bits xs.length)]
  have installed : m = mem := by
    unfold m
    rw [c.values]
    simp only [edit,List.foldl_cons,List.foldl_nil,overwrite count]
  rw [← installed] at ran
  have mv : moves 50 m = some (request 50 [.bits xs.length],moved 50 m) := rfl
  obtain ⟨go,heap⟩ := reserved (by decide +kernel) rfl ran mv c.size
  rw [heap]
  exact ⟨go,c.keep _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl,level,rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathLevel
