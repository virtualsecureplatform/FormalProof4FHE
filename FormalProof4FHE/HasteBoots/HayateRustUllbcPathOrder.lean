module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathPlan

@[expose] public section
/-!
# Order release parent indices within and across Merkle layers
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathOrder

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
def Sorted (xs : Rows) := xs.Pairwise fun a b => a.1 < b.1
def Small (xs : Rows) := ∀ e ∈ xs, e.1 < 2^32
def Earlier (a b : Event) := a.level < b.level ∨ a.level = b.level ∧ a.index < b.index

theorem successors (sorted : Sorted ((x,first)::xs)) (apart : Separate x xs)
    (hit : e ∈ xs) : x/2 < e.1/2 := by
  obtain ⟨after,order⟩ := List.pairwise_cons.mp sorted
  have lt : x < e.1 := after e hit
  by_cases even : x % 2 = 0
  · have neq : e.1 ≠ x + 1 := by
      cases xs with
      | nil => contradiction
      | cons y tail =>
        obtain ⟨_,later⟩ := List.pairwise_cons.mp order
        obtain ⟨z,b⟩ := y
        have gap := apart even z b tail rfl
        have : x < z := after _ List.mem_cons_self
        rcases List.mem_cons.mp hit with rfl|mem
        · exact gap
        have : z < e.1 := (List.pairwise_cons.mp order).1 e mem
        omega
    omega
  omega

theorem ordered (p : Pairs level xs aux es restAux) (sorted : Sorted xs) :
    es.Pairwise fun a b => a.index < b.index := by
  induction p with
  | done => exact .nil
  | @join x a b xs aux es rest even g next ih =>
    have ok := (List.pairwise_cons.mp sorted).2
    obtain ⟨later,order⟩ := List.pairwise_cons.mp ok
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih order⟩
    intro ev h
    obtain ⟨_,y,hit,eq⟩ := next.member h
    have : x + 1 < y.1 := later y hit
    change x / 2 < ev.index
    omega
  | @lone x a b xs aux es rest apart g next ih =>
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih (List.pairwise_cons.mp sorted).2⟩
    intro ev h
    obtain ⟨_,y,hit,eq⟩ := next.member h
    have key : (single level x a b g).index = x / 2 :=
      congrArg Prod.fst (single_fields _ _ _ _ _).2
    rw [key,eq]
    exact successors sorted apart hit
theorem parents_sorted (p : Pairs level xs aux es restAux) (sorted : Sorted xs) :
    Sorted (parents es) :=
  List.pairwise_map.mpr (ordered p sorted)

theorem parents_small (p : Pairs level xs aux es restAux) (bound : Small xs) :
    Small (parents es) := by
  intro y hit
  obtain ⟨ev,h,rfl⟩ := List.mem_map.mp hit
  obtain ⟨_,e,ok,index⟩ := p.member h
  have : e.1 < 2^32 := bound e ok
  change ev.index < 2^32
  omega

theorem levels (p : Layers height root layer xs aux es) (hit : ev ∈ es) :
    layer < ev.level ∧ ev.level ≤ height := by
  induction p with
  | done => contradiction
  | more lt first next ih =>
    rcases List.mem_append.mp hit with here|later
    · rw [(first.member here).1]
      omega
    obtain ⟨_,_⟩ := ih later
    omega

theorem bounded (p : Layers height root layer xs aux es) (small : Small xs) (hit : ev ∈ es) :
    ev.index < 2^32 := by
  induction p with
  | done => contradiction
  | more lt first next ih =>
    rcases List.mem_append.mp hit with here|later
    · obtain ⟨_,e,ok,index⟩ := first.member here
      have : e.1 < 2^32 := small e ok
      omega
    exact ih (parents_small first small) later

theorem distinct (p : Layers height root layer xs aux es) (sorted : Sorted xs) :
    es.Pairwise Earlier := by
  induction p with
  | done => exact .nil
  | more lt first next ih =>
    refine List.pairwise_append.mpr ⟨?_,ih (parents_sorted first sorted),?_⟩
    · refine (ordered first sorted).imp_of_mem ?_
      intro a b ha hb ab
      exact .inr ⟨((first.member ha).1).trans (first.member hb).1.symm,ab⟩
    intro a ha b hb
    exact .inl ((first.member ha).1 ▸ (levels next hb).1)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathOrder
