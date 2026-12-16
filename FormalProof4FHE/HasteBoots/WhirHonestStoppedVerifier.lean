module
public import FormalProof4FHE.HasteBoots.WhirHonestMeasuredOutput
public import FormalProof4FHE.HasteBoots.WhirHonestCommandCut

@[expose] public section
/-! An explicit command cap discharges the external cost condition. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStoppedVerifier
open MeasureTheory
open WhirHonestQueryRule (verifier)
open WhirHonestAdaptivePlan (value)
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open NativeRootMessage (Digest)
noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

open WhirHonestAdaptivePlan (cost)
open WhirHonestMeasuredRelease (Pass Reported)
open WhirHonestSelectedVerifier (incorrect)
open WhirHonestCommandCut (stop)
open WhirHonestLogCount (count width)
open WhirAcceptTransfer (event flagged)

def run := stop (verifier u recipes space aux l fields) (2^46)

theorem calls (w : World) : cost (run u recipes space aux l fields) w ≤ 2^46 := by
  rw [run,WhirHonestCommandCut.length]
  exact min_le_left _ _

theorem accepted (w : World) :
    value (run u recipes space aux l fields) w ≠ none ↔ Pass u recipes space aux l fields w :=
  WhirHonestCommandCut.passes _ _ _

theorem reports :
    law {w | value (run u recipes space aux l fields) w ≠ none ∧
      ¬ Reported u recipes space aux l fields w} ≤ 1 / 2^80 := by
  simp only [accepted]
  exact WhirHonestMeasuredRelease.anyLayout u recipes space aux l fields

theorem output :
    law (event (run u recipes space aux l fields) (fun _ => incorrect u)) ≤ 1 / 2^81 := by
  refine (measure_mono ?_).trans (WhirHonestMeasuredOutput.output u recipes space aux l fields)
  rintro w ⟨a,ok,bad⟩
  exact ⟨bad,(accepted u recipes space aux l fields w).mp
    (Option.ne_none_iff_exists'.mpr ⟨a,ok⟩)⟩

theorem threshold :
    let bad := flagged (run u recipes space aux l fields) (fun _ => incorrect u)
    count bad * 2^81 ≤ 256 ^ width bad :=
  WhirHonestCommandCut.threshold _ _ 81 (output u recipes space aux l fields)

end
end FormalProof4FHE.HasteBoots.WhirHonestStoppedVerifier
