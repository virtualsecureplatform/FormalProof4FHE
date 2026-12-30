module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathSibling

@[expose] public section
/-!
# Read the sibling digest and advance over exactly two rows
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathJoin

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
/-- Inputs just before extracting the two hash operands. The
    cursor and auxiliary position have already advanced. -/
structure Combined (base : Heap) (q : Tree) (layer pos : Nat) (xs : Rows)
    (k : Nat) (ys : Rows) (x : Nat) (first second : Output) (mem : Heap) : Prop
    extends Busy base q layer pos xs k ys mem where
  space : ys.length < k
  limit : x < 2^32
  key : mem (.localSlot 75) = .bits x
  children : mem (.localSlot 82) = .tuple [digest first,digest second]

theorem jumped (term : bb.exit = .jump j)
    (body : bb.body.foldlM step mem = some after)
    (ran : block h cleanup method bb mem s = some r) :
    r.pc = some j ∧ r.heap = after := by
  obtain ⟨cur,out,done,called,last⟩ := completed ran
  rw [body] at done
  cases done
  rw [term] at called last
  have eq : after = out := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  exact ⟨(Prod.mk.inj (Option.some.inj last)).1.symm,
    (Prod.mk.inj (Option.some.inj last)).2.symm⟩

theorem advance_two (bound : k+2 < 2^64) :
    (BitVec.ofNat 64 k + BitVec.ofNat 64 2).toNat = k+2 := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show k < 2^64 by omega),
    Nat.mod_eq_of_lt (show 2 < 2^64 by decide),Nat.mod_eq_of_lt bound]
theorem join (c : Selected base q layer pos xs k ys x g mem)
    (ptr₀ : mem (.localSlot 101) = refRow (k+1)) (hit : xs[k+1]? = some (x+1,b₀))
    (ran : block h cleanup method (raw 98) mem s = some r) :
    r.pc = some 100 ∧ Combined base q layer pos xs (k+2) ys x g b₀ r.heap := by
  let m := edit (selected mem q layer pos xs k ys x g) [(101,refRow (k+1))]
  have installed : m = mem := by
    unfold m
    rw [c.values]
    simp only [edit,List.foldl_cons,List.foldl_nil,overwrite ptr₀]
  let prior := edit m [(103,.vacant),(102,.vacant)]
  let snd := replace prior (.localSlot 100) (digest b₀)
  let post := (((raw 98).body.drop 3).foldlM step snd).getD mem
  have right : step prior (copy_part 101 74843 1 1221 100) = some snd :=
    part rfl hit rfl _ _ _ _ (.inr rfl) rfl
  have body : (raw 98).body.foldlM step mem = some post := by
    conv => lhs; rw [← installed]
    change (copy_part 101 74843 1 1221 100 :: (raw 98).body.drop 3).foldlM step prior = _
    rw [List.foldlM_cons,right]
    rfl
  obtain ⟨go,heap⟩ := jumped (j := 100) rfl body ran
  have le : k+2 ≤ xs.length := (List.getElem?_eq_some_iff.mp hit).choose
  have cap := c.capacity
  rw [heap]
  exact ⟨go,⟨c.keep _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl,
    c.active,rfl,rfl,congrArg Datum.bits (advance_two (Nat.lt_of_le_of_lt le c.size)),le,
    by omega⟩,by omega,c.limit,rfl,rfl⟩

theorem joined (c : Selected base q layer pos xs k ys x g mem)
    (hit : xs[k+1]? = some (x+1,b₀))
    (ok : Accept run₀ cleanup gas (some 95) mem s) :
    ∃ n after t, n < gas ∧ Combined base q layer pos xs (k+2) ys x g b₀ after ∧
      Accept run₀ cleanup n (some 100) after t ∧ Leads run₀ cleanup 95 mem s 100 after t := by
  obtain ⟨_,r,h₁,ran,tail⟩ := proceed ok
  obtain ⟨go,c,ptr₀⟩ := pick_sibling c (List.getElem?_eq_some_iff.mp hit).choose ran
  obtain ⟨tail,l₉₅⟩ := follow ran tail go trivial (by decide)
  obtain ⟨n,r,h₂,ran,tail⟩ := proceed tail
  obtain ⟨go,c⟩ := join c ptr₀ hit ran
  obtain ⟨tail,l₉₈⟩ := follow ran tail go trivial (by decide)
  exact ⟨n,r.heap,r.state,by omega,c,tail,fun w => l₉₅ (l₉₈ w)⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathJoin
