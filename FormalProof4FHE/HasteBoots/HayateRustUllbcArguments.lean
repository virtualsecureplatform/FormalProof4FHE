module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPacking

@[expose] public section
/-!
# Initialize a verifier frame from the four actual public arguments
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcArguments

open HayateRustAccepted (Surface)
open HayateRustCalls (Value Call)
open HayateRustUllbcFrame (Image enter layout)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcPublic (Input pointer proofType deref slice)
open HayateRustUllbcPacking (Layout pack child sequence)
open HayateRustSource (sourceBody)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {s : Surface} {a : Call α} {x : Input}
    {fmt : Layout α} {values : List Datum} {seed : Image} {mem : Heap}
/-- Give the borrowed key a frame-local base instead of retaining
    the unused fields of Prepared. The other three public allocations
    and the backing storage retain their original indices. -/
def image (global extra : Nat → Datum) (bundle key stmt proof : Datum) : Image where
  argument
    | 0 => pointer 1
    | 1 => pointer 0
    | 2 => pointer 2 (match stmt with | .array xs => some xs.length | _ => none)
    | 3 => pointer 3
    | _ => .vacant
  global := global
  allocated
    | 0 => key
    | 1 => bundle
    | 2 => stmt
    | 3 => proof
    | k+4 => extra k

def bind (global extra : Nat → Datum) : List Datum → Option Image
  | [bundle,key,stmt,proof] => some (image global extra bundle key stmt proof)
  | _ => none

theorem arity {global extra : Nat → Datum} (ok : bind global extra values = some seed) :
    values.length = 4 := by
  unfold bind at ok
  split at ok <;> first | rfl | contradiction
def actual (x : Input) (s : Surface) :=
  image x.global x.extra (.data 0 none x.bundle) (.data 4 none x.verifier)
    (x.statement s) (.data (proofType s) none x.proof)

theorem receive :
    bind x.global x.extra (x.verifierArgs s) = some (actual x s) := rfl

theorem startup :
    enter s.id a (actual x s) = some (layout (sourceBody s.id) a (actual x s)) := by
  cases s <;> rfl

/-- Resolve the four references from the actual local argument slots. -/
def readBack (mem : Heap) : Option (List Datum) :=
  [1,2,3,4].mapM fun k => deref mem (mem (.localSlot k))

theorem reads (ok : enter s.id a (actual x s) = some mem) :
    readBack mem = some (x.verifierArgs s) := by
  rw [startup] at ok
  cases ok
  cases s with
  | direct16 | wired17 => rfl
  | batch16 =>
    let h := layout (sourceBody Surface.batch16.id) a (actual x .batch16)
    have row : deref h (h (.localSlot 3)) = some (.array x.rows) :=
      slice (x := x) (mem := h) rfl
    change readBack h = _
    simp only [readBack,List.mapM_cons,row]
    rfl
  | nand17 =>
    let h := layout (sourceBody Surface.nand17.id) a (actual x .nand17)
    have row : deref h (h (.localSlot 3)) = some (.array x.rows) :=
      slice (x := x) (mem := h) rfl
    change readBack h = _
    simp only [readBack,List.mapM_cons,row]
    rfl
theorem storage (ok : enter s.id a (actual x s) = some mem) :
    (∀ k, mem (.global k) = x.global k) ∧
    (∀ k, mem (.allocation (k+4)) = x.extra k) ∧
    (mem (.localSlot 3)).metadata = x.metadata s := by
  rw [startup] at ok
  cases ok
  cases s <;> exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem passed (ok : bind x.global x.extra (x.verifierArgs s) = some seed)
    (start : enter s.id a seed = some mem) :
    readBack mem = some (x.verifierArgs s) ∧
      (mem (.localSlot 3)).metadata = x.metadata s := by
  rw [receive] at ok
  cases ok
  exact ⟨reads start,(storage start).2.2⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcArguments
