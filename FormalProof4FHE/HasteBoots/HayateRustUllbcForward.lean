module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcReborrow

@[expose] public section
/-!
# Actual declaration and arguments reached by two-block PQ128 entry points
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcForward

open HayateRustUllbc HayateRustUllbcHeap
open HayateRustUllbcCall (Service)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcConditions (source)
open HayateRustUllbcFrame (Image enter)
open HayateRustCalls (Call)
open HayateRustAccepted (Surface)
open HayateRustPrepared (demo prepared)
open HayateRustSource (sourceBody)
open HayateRustUllbcPublic
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcExecute (invoke)
open HayateRustUllbcExecute (run)
open HayateRustUllbcDispatch
open HayateRustUllbcResume (fixed query advance resume)
open HayateRustUllbcFrame (layout)
open HayateRustUllbcReborrow
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {s : Surface} {a : Call α} {i fuel : Nat}
variable {x : Input} {mem : Heap} {v : Datum}
variable {next : Check} {reply : Answer} {wrapper : Bool}
def sent (r : Answer) : Option Reply :=
  do return ⟨← r.value,[]⟩

def start (s : Surface) (wrapper : Bool) (a : Call α) (x : Input) :=
  layout (sourceBody (HayateRustPrepared.entry s wrapper)) a (x.image s)

theorem opened :
    execute next s wrapper fuel a x =
      (run (service next) cleanup (HayateRustPrepared.entry s wrapper) fuel (some 0)
        (start s wrapper a x)).bind (fun out => (out (.localSlot 0)).present) := by
  simp only [execute,invoke,initialized,start,Option.bind_eq_bind,Option.bind_some]

theorem direct_args :
    query (service next) (prepared .direct16) 0 (start .direct16 false a x) =
      sent (verify next .direct16 x) := by rfl

theorem wrapBatch :
    Reborrow (demo .batch16) 0 4 5 1803 x.rows.length (start .batch16 true a x) := by
  constructor <;> rfl

theorem wrapPrefix :
    Reborrow (demo .nand17) 0 4 5 1803 x.rows.length (start .nand17 true a x) := by
  constructor <;> rfl

theorem wrapper_args :
    query (service next) (demo s) 0 (start s true a x) =
      sent (forward next s x) := by
  cases s with
  | direct16 | wired17 => rfl
  | batch16 =>
    rw [(wrapBatch (a := a) (x := x)).observed]
    let m := held (ready (demo .batch16) 0 4 5 x.rows.length (start .batch16 true a x))
      (block (demo .batch16) 0).exit
    exact three next (sourceBody (prepared .batch16)).decl (mem := m) (x := x)
      (first := x.ready) (third := .data (proofType .batch16) none x.proof) rfl rfl rfl
  | nand17 =>
    rw [(wrapPrefix (a := a) (x := x)).observed]
    let m := held (ready (demo .nand17) 0 4 5 x.rows.length (start .nand17 true a x))
      (block (demo .nand17) 0).exit
    exact three next (sourceBody (prepared .nand17)).decl (mem := m) (x := x)
      (first := x.ready) (third := .data (proofType .nand17) none x.proof) rfl rfl rfl
def short (lib : Service) (i : Nat) (mem : Heap) (r : Answer) :=
  ((advance (fixed (sent r)) cleanup i 0 mem).bind
    (fun out => run lib cleanup i 1 out.1 out.2)).bind
      (fun out => (out (.localSlot 0)).present)

theorem direct_result :
    short (service next) (prepared .direct16) (start .direct16 false a x) reply =
      reply.normal := by cases reply <;> rfl

theorem wrapper_result :
    short (service next) (demo s) (start s true a x) reply = reply.normal := by
  unfold short
  cases s with
  | direct16 | wired17 => cases reply <;> rfl
  | batch16 =>
    rw [(wrapBatch (a := a) (x := x)).advanced]
    cases reply <;> rfl
  | nand17 =>
    rw [(wrapPrefix (a := a) (x := x)).advanced]
    cases reply <;> rfl
theorem wrapper_two :
    execute next s true 2 a x = (forward next s x).normal := by
  rw [opened]
  change (run _ _ (demo s) _ _ _).bind _ = _
  rw [resume wrapper_args]
  exact wrapper_result

theorem direct_two :
    execute next .direct16 false 2 a x = (verify next .direct16 x).normal := by
  rw [opened]
  change (run _ _ (prepared .direct16) _ _ _).bind _ = _
  rw [resume direct_args]
  exact direct_result
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcForward
