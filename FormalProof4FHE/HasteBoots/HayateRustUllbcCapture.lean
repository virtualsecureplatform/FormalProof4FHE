module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOperands

@[expose] public section
/-!
# Recover intermediate memory states from a direct block execution
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcCapture

open HayateRustUllbc HayateRustUllbcHeap HayateRustUllbcPhases
open HayateRustUllbcCall (Service)
open HayateRustUllbcBlock (tick beforeExit run)
open HayateRustUllbcExit (Dispose leave checked)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j : Nat} {bb : BasicBlock} {lib : Service} {cleanup : Dispose}
    {mem after : Heap} {ph : Phase} {phs : List Phase}
structure Write where
  phase : Phase
  before : Heap
  after : Heap

/-- Reconstruct the intermediate states from the input memory and
    service. No prover-supplied register or storage snapshots. -/
def collect (lib : Service) : List Phase → Heap → Option (List Write × Heap)
  | [], mem => some ([],mem)
  | p :: ps, mem => do
    let next ← tick lib mem p
    let (xs,out) ← collect lib ps next
    return (⟨p,mem,next⟩ :: xs,out)

theorem result (lib : Service) (ps : List Phase) (mem : Heap) :
    (collect lib ps mem).map Prod.snd = ps.foldlM (tick lib) mem := by
  induction ps generalizing mem with
  | nil => rfl
  | cons p ps ih =>
    rw [collect,List.foldlM_cons]
    cases step : tick lib mem p with
    | none => rfl
    | some next =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      have eq := ih next
      cases hit : collect lib ps next with
      | none => rw [hit] at eq; exact eq
      | some pair =>
        obtain ⟨xs,out⟩ := pair
        rw [hit] at eq
        exact eq

theorem first {xs : List Write} (ok : collect lib (ph :: phs) mem = some (xs,after)) :
    ∃ next tail, tick lib mem ph = some next ∧ collect lib phs next = some (tail,after) ∧
      xs = ⟨ph,mem,next⟩ :: tail := by
  rw [collect] at ok
  obtain ⟨next,step,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨tail,out⟩,more,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨next,tail,step,more,rfl⟩
structure Segment where
  writes : List Write
  last : Heap
  next : Option Nat
  out : Heap

def capture (lib : Service) (cleanup : Dispose) (i : Nat) (bb : BasicBlock)
    (mem : Heap) : Option Segment := do
  let (xs,last) ← collect lib (phases i bb) mem
  let (pc,out) ← leave cleanup (checked i) (beforeExit i bb last) bb.exit
  return ⟨xs,last,pc,out⟩

theorem captured {s : Segment} (ok : capture lib cleanup i bb mem = some s) :
    collect lib (phases i bb) mem = some (s.writes,s.last) ∧
      leave cleanup (checked i) (beforeExit i bb s.last) bb.exit = some (s.next,s.out) := by
  rw [capture] at ok
  obtain ⟨⟨xs,last⟩,got,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨pc,out⟩,done,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact ⟨got,done⟩
/-- Capturing states never inserts an extra success condition.
    Erasing them gives the original block result, including failure. -/
theorem erase (lib : Service) (cleanup : Dispose) (i : Nat) (bb : BasicBlock) (mem : Heap) :
    (capture lib cleanup i bb mem).map (fun s => (s.next,s.out)) =
      run lib cleanup i bb mem := by
  have eq := HayateRustUllbcBlock.same i bb lib mem
  rw [← result] at eq
  rw [capture,run,← bind_assoc]
  change _ = ((bb.body.foldlM HayateRustUllbcRvalue.step mem).bind _).bind _
  rw [← eq]
  cases collect lib (phases i bb) mem with
  | none => rfl
  | some pair =>
    obtain ⟨xs,last⟩ := pair
    simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
    cases leave cleanup (checked i) (beforeExit i bb last) bb.exit <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcCapture
