module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcForward

@[expose] public section
/-!
# Gate counts and the success and rejection branches of the prepared verifier
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGate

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
open HayateRustUllbcReborrow (complete)
open HayateRustUllbcForward
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {s : Surface} {a : Call α} {i fuel : Nat}
variable {x : Input} {mem : Heap} {v : Datum}
variable {next : Check} {reply : Answer} {wrapper : Bool}
variable {b : Bool}
def counted (s : Surface) (a : Call α) (x : Input) : Heap :=
  let mem := start s false a x
  let i := prepared s
  let out := match s with
    | .batch16 | .nand17 =>
      complete (fixed none) i (ready i 0 5 6 x.rows.length mem) (block i 0).exit
    | _ => advance (fixed none) cleanup i 0 mem
  (out.map Prod.snd).getD mem

theorem batch :
    Reborrow (prepared .batch16) 0 5 6 3755 x.rows.length (start .batch16 false a x) := by
  constructor <;> rfl

theorem nand :
    Reborrow (prepared .nand17) 0 5 6 3755 x.rows.length (start .nand17 false a x) := by
  constructor <;> rfl

theorem reads (many : s ≠ .direct16) :
    advance (service next) cleanup (prepared s) 0 (start s false a x) =
      some (some 2,counted s a x) := by
  cases s with
  | direct16 => contradiction
  | batch16 => rw [(batch (a := a) (x := x)).advanced]; rfl
  | nand17 => rw [(nand (a := a) (x := x)).advanced]; rfl
  | wired17 => rfl

theorem actual_size (many : s ≠ .direct16) :
    counted s a x (.localSlot 5) = .bits (x.size s) := by
  cases s <;> first | contradiction | rfl

def flag (b : Bool) : Option Reply := some ⟨.bits b.toNat,[]⟩

theorem gate_reply (many : s ≠ .direct16) :
    query (service next) (prepared s) 2 (counted s a x) = flag (x.valid s) := by
  cases s <;> first | contradiction | rfl
def tested (s : Surface) (a : Call α) (x : Input) (b : Bool) : Heap :=
  let mem := counted s a x
  ((advance (fixed (flag b)) cleanup (prepared s) 2 mem).map Prod.snd).getD mem

def selected (s : Surface) (a : Call α) (x : Input) (b : Bool) : Heap :=
  let mem := tested s a x b
  ((advance (fixed none) cleanup (prepared s) 4 mem).map Prod.snd).getD mem

theorem stored (many : s ≠ .direct16) :
    advance (fixed (flag b)) cleanup (prepared s) 2 (counted s a x) =
      some (some 4,tested s a x b) := by
  cases s <;> first | contradiction | rfl

theorem decision (many : s ≠ .direct16) :
    advance (service next) cleanup (prepared s) 4 (tested s a x b) =
      some (some (if b then 5 else 6),selected s a x b) := by
  cases s <;> cases b <;> first | contradiction | rfl

theorem branch (many : s ≠ .direct16) :
    execute next s false (fuel+3) a x =
      (run (service next) cleanup (prepared s) fuel (some (if x.valid s then 5 else 6))
        (selected s a x (x.valid s))).bind (fun out => (out (.localSlot 0)).present) := by
  rw [opened]
  change (run _ _ (prepared s) _ _ _).bind _ = _
  rw [HayateRustUllbcResume.unroll,reads many,Option.bind_some,resume (gate_reply many),
    stored many,Option.bind_some,HayateRustUllbcResume.unroll,decision many,Option.bind_some]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGate
