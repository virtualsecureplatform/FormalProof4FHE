module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathOrder

@[expose] public section
/-!
# Justify both Rust casts and uniqueness of the replay keys
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathKeys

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
theorem sorted_zip {ids : List Nat} (h : ids.Pairwise (· < ·)) (leaves : List Output) :
    Sorted (ids.zip leaves) := by
  induction ids generalizing leaves with
  | nil => exact .nil
  | cons x xs ih =>
    cases leaves with
    | nil => exact .nil
    | cons a tail =>
      obtain ⟨lt,ordered⟩ := List.pairwise_cons.mp h
      refine List.pairwise_cons.mpr ⟨?_,ih ordered tail⟩
      intro y mem
      exact lt y.1 (List.of_mem_zip mem).1

theorem small_zip (ok : Validated l) (leaves : List Output) : Small (l.ids.zip leaves) := by
  intro y mem
  exact Nat.lt_of_lt_of_le (ok.range _ (List.of_mem_zip mem).1)
    (Nat.pow_le_pow_right (by decide) ok.shallow)

def Fits (ev : Event) := ev.level < 256 ∧ ev.index < 2^32

/-- Success prevents truncation of either unsigned field, and
    distinct visits use distinct level and index pairs. -/
theorem faithful (ok : TreePlan q es) :
    (∀ ev ∈ es, Fits ev) ∧ es.Pairwise Earlier := by
  obtain ⟨valid,p⟩ := ok
  refine ⟨?_,distinct p (sorted_zip valid.sorted _)⟩
  intro ev hit
  have le := (levels p hit).2.trans valid.shallow
  exact ⟨lt_of_le_of_lt le (by decide),bounded p (small_zip valid _) hit⟩

theorem unique (ok : TreePlan q es) :
    (es.map fun ev => (ev.level % 256,ev.index % 2^32)).Nodup := by
  obtain ⟨fits,ordered⟩ := faithful ok
  apply List.pairwise_map.mpr
  refine ordered.imp_of_mem ?_
  intro a b ha hb ab
  obtain ⟨la,ia⟩ := fits a ha
  obtain ⟨lb,ib⟩ := fits b hb
  intro eq
  obtain ⟨lev,ix⟩ := Prod.mk.inj eq
  simp only [Nat.mod_eq_of_lt la,Nat.mod_eq_of_lt ia,Nat.mod_eq_of_lt lb,
    Nat.mod_eq_of_lt ib] at lev ix
  unfold Earlier at ab
  omega
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathKeys
