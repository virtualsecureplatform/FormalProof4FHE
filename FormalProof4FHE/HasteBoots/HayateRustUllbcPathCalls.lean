module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPathScan

@[expose] public section
/-!
# Resolve the local Vec and digest operations inside check_multi
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPathCalls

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
inductive Operation
  | reserve | append | length | index | equal

structure Call where
  dst : Nat
  decl : Nat
  next : Nat
  unwind : Nat
  op : Operation

def localCalls : List Nat := [30,46,47,50,53,55,60,64,70,71,76,80,83,87,88,94,95,105]

def info : Nat → Call
  | 30 => ⟨42,2672,35,34,.reserve⟩
  | 46 => ⟨48,2673,49,41,.append⟩
  | 47 => ⟨68,2674,50,41,.length⟩
  | 50 => ⟨67,2672,52,41,.reserve⟩
  | 53 => ⟨149,2268,56,41,.length⟩
  | 55 => ⟨73,2674,59,58,.length⟩
  | 60 => ⟨152,2674,66,41,.length⟩
  | 64 => ⟨77,2675,69,58,.index⟩
  | 70 => ⟨141,2674,74,58,.length⟩
  | 71 => ⟨156,2675,75,41,.index⟩
  | 76 => ⟨90,2674,82,58,.length⟩
  | 80 => ⟨159,2675,87,41,.index⟩
  | 83 => ⟨109,2268,90,58,.length⟩
  | 87 => ⟨0,1795,91,41,.equal⟩
  | 88 => ⟨94,2675,92,58,.index⟩
  | 94 => ⟨112,2676,97,58,.index⟩
  | 95 => ⟨101,2675,98,58,.index⟩
  | 105 => ⟨134,2673,106,58,.append⟩
  | _ => ⟨0,0,0,0,.length⟩

def moves (j : Nat) (mem : Heap) : Option (Request × Heap) := do
  let cur ← (raw j).body.foldlM step mem
  prepare cur (site method j)

def moved (j : Nat) (mem : Heap) := ((moves j mem).map Prod.snd).getD mem

def request (j : Nat) (vs : List Datum) : Request :=
  ⟨site method j,.direct (info j).decl,vs⟩

def respond (mem : Heap) (vs : List Datum) : Operation → Option Reply
  | .reserve => HayateRustUllbcVectors.eval mem .withCapacity vs
  | .append => HayateRustUllbcVectors.eval mem .push vs
  | .index => HayateRustUllbcVectors.eval mem .index vs
  | .length => match vs with
    | [x] => (vectorLen mem x).map fun n => ⟨.bits n,[]⟩
    | _ => none
  | .equal => (equal mem vs).map fun v => ⟨v,[]⟩

def observed (j : Nat) (mem : Heap) (vs : List Datum) (ans : Reply) : Option Receipt :=
  match (info j).op with
  | .length => none
  | _ => some ⟨mem,request j vs,ans⟩

theorem shape (loc : j ∈ localCalls) :
    (raw j).number = j ∧
    (raw j).exit = .call (site method j) (info j).next (info j).unwind ∧
    (site method j).dest.direct = some (info j).dst := by
  simp only [localCalls,List.mem_cons,List.not_mem_nil,or_false] at loc
  rcases loc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact ⟨rfl,rfl,rfl⟩
def lengthAt (mem : Heap) (vs : List Datum) :=
  match vs with
  | [x] => vectorLen mem x
  | _ => none

def model (j : Nat) (s : S) (mem : Heap) (vs : List Datum) :=
  match (info j).op with
  | .length => do
    let n ← lengthAt mem vs
    return ((⟨.bits n,[]⟩ : Reply),s,(none : Option Receipt))
  | _ => do
    let (r,t) ← (respond mem vs (info j).op).map fun a => (a,s)
    return (r,t,some (⟨mem,request j vs,r⟩ : Receipt))

theorem model_eq (loc : j ∈ localCalls) :
    answer run₀ method j s mem (request j vs) = model j s mem vs := by
  simp only [localCalls,List.mem_cons,List.not_mem_nil,or_false] at loc
  rcases loc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · rcases vs with _|⟨_,_|⟨_,_⟩⟩ <;> rfl
  · rfl
  · rcases vs with _|⟨_,_|⟨_,_⟩⟩ <;> rfl
  · rcases vs with _|⟨_,_|⟨_,_⟩⟩ <;> rfl
  · rcases vs with _|⟨_,_|⟨_,_⟩⟩ <;> rfl
  · rfl
  · rcases vs with _|⟨_,_|⟨_,_⟩⟩ <;> rfl
  · rfl
  · rcases vs with _|⟨_,_|⟨_,_⟩⟩ <;> rfl
  · rfl
  · rcases vs with _|⟨_,_|⟨_,_⟩⟩ <;> rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem responding (loc : j ∈ localCalls) :
    answer run₀ method j s mem (request j vs) =
      (respond mem vs (info j).op).map (fun r => (r,s,observed j mem vs r)) := by
  rw [model_eq loc]
  unfold model observed
  cases op : (info j).op
  all_goals try (cases respond mem vs _ <;> rfl)
  rcases vs with _|⟨x,_|⟨_,_⟩⟩ <;> try rfl
  simp only [lengthAt,respond]
  cases vectorLen mem x <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPathCalls
