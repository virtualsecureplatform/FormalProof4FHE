module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathData

@[expose] public section
/-!
# Specify the ordered node calls and auxiliary reads of a Merkle multiproof
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathPlan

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
/-- A call event contains the untruncated natural numbers. The
    bounds below will justify both casts at the Rust call site. -/
structure Event where
  level : Nat
  index : Nat
  left : Output
  right : Output
  result : Output

def Event.row (ev : Event) : Row := (ev.index,ev.result)
def parents (events : List Event) : Rows := events.map Event.row

def pair (level x : Nat) (first second g : Output) : Event :=
  ⟨level,x/2,first,second,g⟩

def single (level x : Nat) (leaf sibling g : Output) :=
  if x%2 = 0 then pair level x leaf sibling g else pair level x sibling leaf g

def Separate (x : Nat) (xs : Rows) :=
  x%2 = 0 → ∀ y b ys, xs = (y,b) :: ys → y ≠ x + 1

/-- One complete layer, with exactly the unused suffix of the
    auxiliary digests after processing its last row. -/
inductive Pairs (level : Nat) : Rows → List Output → List Event → List Output → Prop
  | done {aux : List Output} : Pairs level [] aux [] aux
  | join {x : Nat} {a b : Output} {xs : Rows} {aux : List Output} {es : List Event}
      {rest : List Output} (even : x%2 = 0) (g : Output)
      (next : Pairs level xs aux es rest) :
      Pairs level ((x,a) :: (x+1,b) :: xs) aux (pair level x a b g :: es) rest
  | lone {x : Nat} {a b : Output} {xs : Rows} {aux : List Output} {es : List Event}
      {rest : List Output} (apart : Separate x xs) (g : Output)
      (next : Pairs level xs aux es rest) :
      Pairs level ((x,a) :: xs) (b :: aux) (single level x a b g :: es) rest

/-- The successful final check consumes all auxiliary digests and
    compares a singleton at index zero with the committed root. -/
inductive Layers (height : Nat) (root : Output) :
    Nat → Rows → List Output → List Event → Prop
  | done : Layers height root height [(0,root)] [] []
  | more {k : Nat} {xs : Rows} {aux : List Output} {here : List Event}
      {rest : List Output} {later : List Event} (lt : k < height)
      (first : Pairs (k+1) xs aux here rest)
      (next : Layers height root (k+1) (parents here) rest later) :
      Layers height root k xs aux (here ++ later)

def TreePlan (q : Tree) (es : List Event) :=
  Validated q.layout ∧
    Layers q.layout.height q.root 0 (q.layout.ids.zip q.leaves) q.aux es
variable {ev ev' : Event} {es events more later past : List Event}

theorem single_fields (level x : Nat) (a b g : Output) :
    (single level x a b g).level = level ∧ (single level x a b g).row = (x/2,g) := by
  unfold single
  split <;> exact ⟨rfl,rfl⟩

theorem Pairs.length (p : Pairs level xs aux es restAux) :
    es.length ≤ xs.length ∧ restAux.length ≤ aux.length := by
  induction p with
  | done => exact ⟨le_rfl,le_rfl⟩
  | join _ _ _ ih | lone _ _ _ ih => simp only [List.length_cons]; omega

theorem Pairs.member (p : Pairs level xs aux es restAux) (hit : ev ∈ es) :
    ev.level = level ∧ ∃ row ∈ xs, ev.index = row.1 / 2 := by
  induction p with
  | done => contradiction
  | @join x a b xs aux es rest even g next ih =>
    rcases List.mem_cons.mp hit with rfl|tail
    · exact ⟨rfl,_,List.mem_cons_self,rfl⟩
    obtain ⟨lvl,y,h,eq⟩ := ih tail
    exact ⟨lvl,y,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h),eq⟩
  | @lone x a b xs aux es rest apart g next ih =>
    rcases List.mem_cons.mp hit with rfl|tail
    · obtain ⟨lvl,h⟩ := single_fields level x a b g
      exact ⟨lvl,_,List.mem_cons_self,congrArg Prod.fst h⟩
    obtain ⟨lvl,y,h,eq⟩ := ih tail
    exact ⟨lvl,y,List.mem_cons_of_mem _ h,eq⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathPlan
