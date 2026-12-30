module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcNodeFields

@[expose] public section
/-!
# Recover the six input bytes of the internal node header
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcNodeHeader

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Place Operand)
open HayateRustUllbcHeap (Heap Datum Address Root)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcDriver (Handler Receipt Next block invoke answer call run)
open HayateRustUllbcCall (Service Request Reply prepare)
open HayateRustUllbcExit (Dispose leave checked)
open HayateRustUllbcHashState (Bytes Output encode digest owner update Read)
open HayateRustUllbcHashCall (executed)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcLocalLibrary (Local library local_call replay)
open HayateRustUllbcTableServices (helpers)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcStack (handler Imports)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write replace store load_store root_eq)
open HayateRustUllbcGroupFields (edit)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcRelocate (value address push map_eq)
open HayateRustUllbcMirror (enter Mirror mirror)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcFixedServices (Codec)
open HayateRustUllbcFixedCalls (raw site)
open HayateRustUllbcDigestAdapters (view equal field)
open HayateRustUllbcHashState (history_iff message_iff update_iff reset_iff effect_iff)
open TranscriptFrame (littleEndian)
open HayateRustUllbcNodeServices (method libraryAt decl response request calls answering)
open HayateRustUllbcNodeSteps (next dst moves Ran called shape)
open HayateRustUllbcFixedResponses (local_write)
open HayateRustUllbcFixedFrame (rootAt ptr)
open HayateRustUllbcHashState (message)
open HayateRustUllbcNodeFields (Args Pair Started Encoded Updated assigned afterMoves Recorded)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n t u l fuel gas depth : Nat}
    {mem after post out base cur changed : Heap} {r : Next S} {s s' : S}
    {bb : BasicBlock} {inv : Invocation} {req : Request} {ans : Reply}
    {h env : Handler S} {read : Read} {p : Local} {orders : Order S} {cleanup : Dispose}
    {lib : Imports S} {eval : HayateRustUllbcTableServices.Eval}
    {ev : Option Receipt} {vs xs : List Datum} {v y : Datum} {a b : Address}
    {msg data : Bytes} {pc : Option Nat}
variable {codec : Codec} {len : Option Nat}
variable {used : Nat} {reply : Reply} {cap : Nat} {xs₀ : List Datum}
variable {x₀ x₁ : Output} {lv : Fin 256} {ix : Fin (2^32)}
variable {q : Args} {init : Heap}
/-- Slot contents at each of the four array bounds checks. The
    equality with each generated block is proved in progress. -/
def part (q : Args) : Nat → Datum
  | 0 => .bits (q.index.val % 256)
  | 1 => .bits (q.index.val / 256 % 256)
  | _ => .bits (q.index.val / 256 / 256 % 256)

def seed (q : Args) (mem : Heap) :=
  replace (replace mem (.localSlot 1) (.bits q.level.val))
    (.localSlot 6) (HayateRustUllbcNodeServices.bytes q.index.val)

def second (q : Args) (mem : Heap) := edit (seed q mem)
  [(7,.vacant),(8,.vacant),(9,.vacant),(9,ptr 5),(10,.vacant),(11,.vacant),(12,.vacant),
    (13,.vacant),(14,.vacant),(14,.bits q.level.val),(15,.vacant),(16,.vacant),(16,.bits 0),
    (17,.bits 1),(17,.vacant)]

def third (q : Args) (mem : Heap) := edit (second q mem)
  [(15,part q 0),(18,.vacant),(19,.vacant),(19,.bits 1),(20,.bits 1),(20,.vacant)]

def fourth (q : Args) (mem : Heap) := edit (third q mem)
  [(18,part q 1),(21,.vacant),(22,.vacant),(22,.bits 2),(23,.bits 1),(23,.vacant)]

def ready (q : Args) (mem : Heap) := edit (fourth q mem)
  [(21,part q 2),(24,.vacant),(25,.vacant),(25,.bits 3),(26,.bits 1),(26,.vacant)]

def stateAt (q : Args) (mem : Heap) (j : Nat) :=
  match j with
  | 4 => seed q mem
  | 7 => second q mem
  | 8 => third q mem
  | 9 => fourth q mem
  | _ => ready q mem

def Checked (base : Heap) (q : Args) (j : Nat) (mem : Heap) :=
  ∃ start, Encoded base q start ∧ mem = stateAt q start j

theorem start (ok : Encoded base q mem) : Checked base q 4 mem := by
  refine ⟨mem,ok,?_⟩
  simp only [stateAt,seed,overwrite ok.one,overwrite ok.six]

def headerBlocks := [4,7,8,9]
def toBlock (j : Nat) := if j = 4 then 7 else j+1

theorem progress (loc : j ∈ headerBlocks) (ok : Checked base q j mem)
    (ran : block h cleanup method (raw method j) mem s = some r) :
    r.pc = some (toBlock j) ∧ Checked base q (toBlock j) r.heap := by
  obtain ⟨start,valid,rfl⟩ := ok
  have eq : r = ⟨some (toBlock j),stateAt q start (toBlock j),s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    simp only [headerBlocks,List.mem_cons,List.not_mem_nil,or_false] at loc
    rcases loc with rfl|rfl|rfl|rfl <;> rfl
  rw [eq]
  exact ⟨rfl,start,valid,rfl⟩
def address₆ := rootAt 13
def header (q : Args) (mem : Heap) := afterMoves 10 (stateAt q mem 10)

theorem assembled (ok : Checked base q 10 mem) :
    ∃ m, moves 10 mem = some (request 10 [ptr 5,.pointer address₆ (some 6)],m) ∧
      Pair base q m ∧ m (.localSlot 5) = owner .shake [] ∧
      message m address₆ 6 = some q.head := by
  obtain ⟨start,h,rfl⟩ := ok
  let m := header q start
  have im : Mirror base m := by
    intro z
    exact Eq.trans (by cases z <;> rfl) (h.visible z)
  refine ⟨m,rfl,⟨im,h.three,h.four⟩,h.owner₅,?_⟩
  apply message_iff.mpr
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcNodeHeader
