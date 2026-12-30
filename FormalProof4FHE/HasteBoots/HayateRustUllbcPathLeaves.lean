module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathAllocate

@[expose] public section
/-!
# Pair the Rust query and digest reads at the same checked offset
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathLeaves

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
theorem query_bound (c : Filling base l k xs mem)
    (ran : block h cleanup method (raw 39) mem s = some r) :
    r.pc = some 42 ∧ Filling base l k xs r.heap ∧
      r.heap (.localSlot 49) = ptr 42 ∧ r.heap (.localSlot 52) = .bits k := by
  let m := ((raw 39).body.foldlM step (setup mem l k xs)).getD mem
  have body : (raw 39).body.foldlM step mem = some m := by
    conv => lhs; rw [← c.values]
    rfl
  obtain ⟨go,eq⟩ := guarded (j := 42) (u := 41) (d := 54)
    (reason := .bounds (.move (.slot 65 827)) (.copy (.slot 64 827))) rfl body ran
  rw [eq]
  refine ⟨go,⟨c.preserve _ ?_ rfl rfl rfl rfl rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl

theorem leaf_bound (c : Filling base l k xs mem) (lt : k < l.ids.length)
    (ptr₀ : mem (.localSlot 49) = ptr 42) (ix₀ : mem (.localSlot 52) = .bits k)
    (ran : block h cleanup method (raw 42) mem s = some r) :
    r.pc = some 46 ∧ Filling base l k xs r.heap ∧ r.heap (.localSlot 49) = ptr 42 ∧
      r.heap (.localSlot 51) = .bits l.ids[k] ∧ r.heap (.localSlot 56) = .bits k := by
  let m := replace (setup mem l k xs) (.localSlot 51) (.bits l.ids[k])
  let last := (((raw 42).body.drop 1).foldlM step m).getD mem
  have body : (raw 42).body.foldlM step mem = some last := by
    have cp := copied c.toContext ix₀ lt 51
    let op := Step.assign (.slot 51 827) (.use (.copy (HayateRustUllbcMerkleRead.atIndex 52)) true)
    change (op :: (raw 42).body.drop 1).foldlM step mem = _
    rw [List.foldlM_cons,show step mem op = _ from cp]
    conv => lhs; rw [← c.values]
    rfl
  obtain ⟨go,eq⟩ := guarded (j := 46) (u := 41) (d := 58)
    (reason := .bounds (.move (.slot 69 827)) (.copy (.slot 68 827))) rfl body ran
  rw [eq]
  refine ⟨go,⟨c.preserve _ ?_ rfl rfl rfl rfl rfl,rfl,rfl,rfl⟩,ptr₀,rfl,rfl⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl
def atLeaf := Place.index (.deref (.slot 4 55703) 48112) (.copy 56 827) 1221

theorem leaf_read (valid : Valid q base) (ctx : Context base q.layout mem)
    (arg : mem (.localSlot 56) = .bits k) (lt : k < q.leaves.length) :
    step mem (.assign (.slot 55 1221) (.use (.copy atLeaf) true)) =
      some (replace mem (.localSlot 55) (digest q.leaves[k])) := by
  have ptr : HayateRustUllbcHeap.address mem atLeaf =
      some (.element (.slice (address push q.layout.digests) q.leaves.length) k) := by
    simp only [atLeaf,HayateRustUllbcHeap.address,HayateRustUllbcHeap.position,
      Address.load,ctx.leaves,valid.count,arg,Datum.present,Datum.target,Datum.bits?,
      Option.bind_eq_bind,Option.bind_some]
    rfl
  have stored : (Address.slice (address push q.layout.digests) q.leaves.length).load mem =
      some (digests q.leaves) := pointed (visible ctx.image) valid.leaves (digests_owned _)
  have seen : HayateRustUllbcHeap.read mem atLeaf = some (digest q.leaves[k]) := by
    rw [HayateRustUllbcHeap.read,ptr,Option.bind_eq_bind,Option.bind_some,Address.load,stored]
    simp only [digests,Option.bind_eq_bind,Option.bind_some,Datum.elements,List.getElem?_map,
      List.getElem?_eq_getElem lt,Option.map_some]
    rfl
  have got : take mem (.copy atLeaf) = some (digest q.leaves[k],mem) := by
    change (HayateRustUllbcHeap.read mem atLeaf).bind _ = _
    rw [seen]
    rfl
  rw [step,assign,evaluate,got]
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathLeaves
