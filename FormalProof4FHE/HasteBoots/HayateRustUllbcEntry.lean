module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMethod

@[expose] public section
/-!
# Compose actual wrapper and prepared ULLBC execution
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcEntry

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
open HayateRustUllbcGate (selected branch)
open HayateRustUllbcDelegation (five)
open HayateRustUllbcLength (exactLength budget)
open HayateRustUllbcMethod (cost served wrapped)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {s : Surface} {a : Call α} {i fuel : Nat}
variable {x : Input} {mem : Heap} {v : Datum}
variable {next : Check} {reply : Answer} {wrapper : Bool}
variable {gas : Nat}
/-- Pass the values actually reached by the wrapper into the prepared
    method. Preserve the profile allocation and the backing storage for
    indirect fields. Slice metadata comes from the statement array. -/
def relocate (seed : Image) (obj stmt proof : Datum) : Image where
  argument
    | 0 => pointer 0
    | 1 => pointer 2 (match stmt with | .array xs => some xs.length | _ => none)
    | 2 => pointer 3
    | _ => .vacant
  global := seed.global
  allocated
    | 0 => obj
    | 1 => seed.allocated 1
    | 2 => stmt
    | 3 => proof
    | k+4 => seed.allocated (k+4)

theorem transferred (x : Input) (s : Surface) :
    relocate (x.image s) x.ready (x.statement s) (.data (proofType s) none x.proof) =
      x.image s := by cases s <;> rfl

def classify : Option Datum → Answer
  | some (.data 10 (some 0) [.tuple []]) => .accepted
  | _ => .failed

theorem classify_iff {r : Option Datum} :
    classify r = .accepted ↔ r = some unitResult := by
  constructor
  · intro ok
    unfold classify at ok
    split at ok
    · rfl
    · contradiction
  · intro ok
    rw [ok]
    rfl

def handler (next : Check) (s : Surface) (fuel : Nat) (a : Call α) (seed : Image) :
    Check := fun decl args =>
  if decl = (sourceBody (prepared s)).decl then
    match args with
    | [obj,stmt,proof] =>
      classify (invoke (service next) cleanup (prepared s) fuel a (relocate seed obj stmt proof))
    | _ => .failed
  else .failed

theorem pass :
    forward (handler next s gas a (x.image s)) s x = classify (execute next s false gas a x) := by
  simp only [forward,handler,Input.publicArgs,transferred]
  rfl
/-- Execute the prepared method directly or through the actual wrapper.
    The single external verifier receives its resolved declaration and
    the four argument values read from the prepared frame. -/
def runPublic (next : Check) (s : Surface) (wrapper : Bool) (fuel gas : Nat)
    (a : Call α) (x : Input) :=
  if wrapper then
    execute (handler next s gas a (x.image s)) s true fuel a x
  else execute next s false gas a x

theorem returned :
    runPublic next s wrapper fuel gas a x = some v ↔
      (wrapper = true → 2 ≤ fuel) ∧ cost s ≤ gas ∧ x.valid s = true ∧
      verify next s x = .accepted ∧ v = unitResult := by
  cases wrapper with
  | false => simp [runPublic,served]
  | true => simp [runPublic,wrapped,pass,classify_iff,served,and_assoc]

theorem accepts :
    (∃ fuel gas v, runPublic next s wrapper fuel gas a x = some v) ↔
      x.valid s = true ∧ verify next s x = .accepted := by
  constructor
  · rintro ⟨fuel,gas,v,ok⟩
    obtain ⟨_,_,valid,correct,_⟩ := returned.mp ok
    exact ⟨valid,correct⟩
  · rintro ⟨valid,correct⟩
    exact ⟨2,cost s,unitResult,returned.mpr ⟨fun _ => Nat.le_refl _,Nat.le_refl _,valid,correct,rfl⟩⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcEntry
