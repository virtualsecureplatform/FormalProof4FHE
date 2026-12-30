module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathInner

@[expose] public section
/-!
# Identify both fields read from a Rust vector of Merkle rows
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathFields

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
theorem checked {reason : HayateRustUllbc.Panic}
    (term : bb.exit = .check (.move (.slot d 2098)) false reason j u)
    (body : bb.body.foldlM step mem = some after)
    (ran : block h cleanup method bb mem s = some r) :
    r.pc = some j ∧ r.heap = replace after (.localSlot d) .vacant := by
  obtain ⟨cur,out,done,called,last⟩ := completed ran
  rw [body] at done
  cases done
  rw [term] at called last
  have eq : after = out := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  obtain ⟨go,read⟩ := HayateRustUllbcExit.asserted last
  obtain ⟨v,_,_,took⟩ := HayateRustUllbcExit.bits read
  rw [take] at took
  obtain ⟨_,_,moved⟩ := Option.bind_eq_some_iff.mp took
  exact ⟨go,(Prod.mk.inj (Option.some.inj moved)).2.symm⟩

def elementAt (k : Nat) := Address.element (rootAt 42) k

theorem row_load (stored : mem (.localSlot 42) = vector xs) (hit : xs[k]? = some e) :
    (elementAt k).load mem = some (row e) := by
  simp only [elementAt,rootAt,Address.load,stored,vector,Datum.present,Datum.elements,
    Option.bind_eq_bind,Option.bind_some,List.getElem?_map,hit,Option.map_some]
  rfl

def row_part (d ty n t₀ : Nat) :=
  Place.field (.deref (.slot d ty) 74826) (.tuple 2) n t₀

def copy_part (d ty n t₀ dst : Nat) :=
  Step.assign (.slot dst t₀) (.use (.copy (row_part d ty n t₀)) true)

theorem part (stored : mem (.localSlot 42) = vector xs) (hit : xs[k]? = some e)
    (ptr : mem (.localSlot d) = refRow k) (ty n t₀ dst : Nat) (fieldTy : t₀ = 827 ∨ t₀ = 1221)
    (valid : ((row e).fields (.tuple 2)).bind (fun fields =>
      fields[n]?.bind Datum.present) = some val) :
    step mem (copy_part d ty n t₀ dst) = some (replace mem (.localSlot dst) val) := by
  have addr : HayateRustUllbcHeap.address mem (row_part d ty n t₀) =
      some (.field (elementAt k) (.tuple 2) n) := by
    simp only [row_part,HayateRustUllbcHeap.address,Address.load,ptr,refRow,
      Datum.present,Datum.target,Option.bind_eq_bind,Option.bind_some]
    rfl
  have seen : HayateRustUllbcHeap.read mem (row_part d ty n t₀) = some val := by
    rw [HayateRustUllbcHeap.read,addr,Option.bind_eq_bind,Option.bind_some,Address.load,
      row_load stored hit,Option.bind_eq_bind,Option.bind_some]
    exact valid
  have got : take mem (.copy (row_part d ty n t₀)) = some (val,mem) := by
    change (HayateRustUllbcHeap.read mem _).bind _ = _
    rw [seen]
    rfl
  rw [copy_part,step,assign,evaluate,got]
  rcases fieldTy with rfl|rfl <;> rfl
theorem pick (c : Busy base q layer pos xs k ys mem) (lt : k < xs.length)
    (ran : block run₀ cleanup method (raw 64) mem s = some r) :
    r.pc = some 69 ∧ Busy base q layer pos xs k ys r.heap ∧
      r.heap (.localSlot 77) = refRow k := by
  let m := inner mem q layer pos xs k ys
  rw [← c.live] at ran
  have mv : moves 64 m = some (request 64 [ptr 42,.bits k],moved 64 m) := rfl
  obtain ⟨go,heap⟩ := indexed_row (by decide +kernel) rfl ran mv rfl c.size lt
  rw [heap]
  exact ⟨go,c.preserve _ (by intro a; cases a <;> rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl,rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathFields
