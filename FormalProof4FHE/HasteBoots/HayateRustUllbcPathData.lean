module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcNodeReplay
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMerkleQueries

@[expose] public section
/-!
# Model the owned rows and borrowed proof in the release Merkle checker
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathData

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
abbrev Row := Nat × Output
abbrev Rows := List Row

def row (e : Row) := Datum.tuple [.bits e.1,digest e.2]
def vector (rows : Rows) := Datum.vector (rows.map row)
def path (aux : List Output) := Datum.data 92 none [.vector (aux.map digest)]
def digests (leaves : List Output) := Datum.array (leaves.map digest)

structure Tree where
  layout : Layout
  root : Output
  leaves : List Output
  aux : List Output

structure Valid (q : Tree) (base : Heap) : Prop where
  layout : q.layout.Valid base
  root : q.layout.root.load base = some (digest q.root)
  leaves : (Address.slice q.layout.digests q.leaves.length).load base = some (digests q.leaves)
  count : q.layout.size = q.leaves.length
  proof : q.layout.proof.load base = some (path q.aux)
  size : q.aux.length < 2^64

variable {q : Tree} {e : Row} {xs ys rows : Rows}

theorem digest_owned (g : Output) : Owned (digest g) := by
  apply Owned.data
  intro v h
  rw [List.mem_singleton] at h
  subst v
  apply Owned.array
  intro v h
  obtain ⟨_,rfl⟩ := List.mem_ofFn.mp h
  exact .bits _

theorem row_owned (e : Row) : Owned (row e) := by
  apply Owned.tuple
  intro v h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact .bits _
  exact digest_owned _

theorem vector_owned (xs : Rows) : Owned (vector xs) := by
  apply Owned.vector
  intro v h
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
  exact row_owned e
theorem owned_value (owned : Owned val) : value push val = val := by
  induction owned with
  | bits => rfl
  | data _ _ _ ih | vector _ ih | tuple _ ih | array _ ih =>
    simp only [value,map_eq,List.map_congr_left ih]
    congr 1
    exact List.map_id _

theorem path_owned (aux : List Output) : Owned (path aux) := by
  apply Owned.data
  intro v h
  rw [List.mem_singleton] at h
  subst v
  apply Owned.vector
  intro v h
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp h
  exact digest_owned g

theorem digests_owned (ds : List Output) : Owned (digests ds) := by
  apply Owned.array
  intro v h
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp h
  exact digest_owned g

theorem pointed (vis : Visible base mem) (seen : a.load base = some val)
    (owned : Owned val) : (address push a).load mem = some val := by
  rw [vis.load seen,owned_value owned]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathData
