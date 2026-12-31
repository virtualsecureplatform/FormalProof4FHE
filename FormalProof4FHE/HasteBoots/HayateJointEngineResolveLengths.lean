module
public import FormalProof4FHE.HasteBoots.HayateJointEngineResolveOuter

@[expose] public section
/-! Execute both directory length tests. Each mismatch exits before invoking the shared allocation routine. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateSwitch.Source
open Wire Wire.Replay
open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8)
open HayateReadRows (Plan)
open HayateRustChannel (Reader reply)
open HayateRustBatch (channel)
open NativeFieldVector (State)
open HayateDeferredOrder (Stage Stages)
open WhirProofBytes (Vec)
open Library Library.Deferred
set_option maxRecDepth 36000
set_option maxHeartbeats 2700000
set_option exponentiation.threshold 1024

namespace NativeBatch.Engine

variable {r n j cap : ℕ} {w : Fin 1024} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof} {u : Input p} {W : World} {s t parent : Transcript}
    {ps : List (Sextic × Sextic)} {xs : List Reader} {as : List Sextic}

open HayateRustUllbc
open WhirMultiProof (Raw)
open WhirTableSlots (Tables)
namespace Resolution
variable (H : Wire.Hash) {t i m : ℕ}

open HayateRustGroups (Packed)
namespace Outer
variable (x : Args) (out : Option Packed) (gs : Packed)

def checkCounts : Site Item Unit := ⟨6,x.entry.keep,()⟩
def ready : Site Item Unit := ⟨13,x.entry.keep,()⟩
def bad (pc : ℕ) : Site Item Unit := ⟨pc,[],()⟩

theorem check_trees (b : Bank Item) :
    (code H x out).run x.entry b 3 =
      .atBlock (if decide (x.trees.len ≠ x.roots.len) then 5 else 6)
        ((code H x out).before x.entry b 2 4) := rfl

theorem check_counts (b : Bank Item) :
    (code H x out).run (checkCounts x) b 3 =
      .atBlock (if decide (x.roots.len ≠ x.counts.len) then 12 else 13)
        ((code H x out).before (checkCounts x) b 2 11) := rfl

theorem trees (ok : x.trees.len = x.roots.len) :
    (code H x out).leads x.entry (checkCounts x) := by
  refine Code.hop 3 (m := fun b => (code H x out).before x.entry b 2 4) ?_ (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)
  intro b
  simpa only [decide_eq_false (not_not.mpr ok : ¬x.trees.len ≠ x.roots.len)] using!
    check_trees H x out b

theorem counts (ok : x.roots.len = x.counts.len) :
    (code H x out).leads (checkCounts x) (ready x) := by
  refine Code.hop 3 (m := fun b => (code H x out).before (checkCounts x) b 2 11) ?_ (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)
  intro b
  simpa only [decide_eq_false (not_not.mpr ok : ¬x.roots.len ≠ x.counts.len)] using!
    check_counts H x out b

theorem length_err : (code H x out).agrees (bad 7) wrong () True := by
  refine (Code.ends (ans := wrong) (out := ()) 1 ?_).change (by simp)
  intro b
  change Progress.returned (Cell.data 1 _) () = Progress.returned (Cell.data 1 _) ()
  congr 2
  funext i
  match i with
  | 0 =>
    apply congrArg (Cell.data 0)
    funext j
    match j with
    | 0 | _+1 => rfl
  | _+1 => rfl

theorem length_fail (ne : ¬(x.trees.len = x.roots.len ∧ x.roots.len = x.counts.len)) :
    run H x out = some wrong := by
  have fail : (code H x out).leads x.entry (bad 7) := by
    by_cases eq : x.trees.len = x.roots.len
    · apply (trees H x out eq).trans
      have go : (code H x out).leads (checkCounts x) (bad 12) := by
        refine Code.hop 3 (m := fun b => (code H x out).before (checkCounts x) b 2 11) ?_ (fun _ => ⟨rfl,trivial⟩)
        intro b
        have neq : x.roots.len ≠ x.counts.len := fun h => ne ⟨eq,h⟩
        simpa only [decide_eq_true neq] using! check_counts H x out b
      exact go.trans (Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,trivial⟩))
    have go : (code H x out).leads x.entry (bad 5) := by
      refine Code.hop 3 (m := fun b => (code H x out).before x.entry b 2 4) ?_ (fun _ => ⟨rfl,trivial⟩)
      intro b
      have neq : x.trees.len ≠ x.roots.len := eq
      simpa only [decide_eq_true neq] using! check_trees H x out b
    exact go.trans (Code.path 1 (fun _ => rfl) (fun _ => ⟨rfl,trivial⟩))
  rw [run,Code.reached (fail.agree (length_err H x out))]
  rfl

end Outer

end Resolution

end NativeBatch.Engine

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
