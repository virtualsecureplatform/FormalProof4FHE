module
public import FormalProof4FHE.HasteBoots.WhirInputIncidence

@[expose] public section
/-! Exact expected distinct input count from finite selector traces,
including paths that never return. -/
namespace FormalProof4FHE.HasteBoots.WhirReadExpectation
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case Trace record)
open WhirLifetimeSearch (path prefixAt expectation measurable_cost)
open WhirMerkleCache (keys)
open WhirPreludeCases (logs)
open WhirSharedMachine (shared)
open WhirSwitchWork (reads)
open scoped Classical
noncomputable section

variable {S : Type} (step : S → OracleMachine.Command S Case) (start : S)

def inputs (q : ℕ) (w : World) := (keys (path (prefixAt step start q) w)).toFinset

theorem increasing (w : World) : Monotone (fun q => inputs step start q w) := by
  intro i j le
  obtain ⟨l,h⟩ := OracleMachine.log_prefix step i j le start (shared w)
  change inputs step start i w ⊆ inputs step start j w
  unfold inputs path prefixAt keys
  rw [← h,List.filterMap_append,List.toFinset_append]
  exact Finset.subset_union_left

def average (q : ℕ) :=
  ∑ l ∈ logs (record (prefixAt step start q)),
    law (WhirAuxFinish.cell l) * (keys l).toFinset.card

theorem exact_reads :
    (∫⁻ w, reads step start w ∂law) = ⨆ q, average step start q := by
  let f := fun q w => ((inputs step start q w).card : ENNReal)
  have mono : Monotone f := fun _ _ le w =>
    Nat.cast_le.mpr (Finset.card_le_card (increasing step start w le))
  have meas : ∀ q, Measurable (f q) := fun q =>
    measurable_cost (prefixAt step start q) (fun l => ((keys l).toFinset.card : ENNReal))
  change (∫⁻ w, ⨆ q, f q w ∂law) = _
  rw [lintegral_iSup meas mono]
  exact congrArg iSup (funext fun q => expectation (prefixAt step start q)
    (fun l => ((keys l).toFinset.card : ENNReal)))

theorem bounded (b : ENNReal) :
    (∫⁻ w, reads step start w ∂law) ≤ b ↔ ∀ q, average step start q ≤ b := by
  rw [exact_reads,iSup_le_iff]

theorem stable {n : ℕ} (done : ∀ w, ∃ c, WhirLifetimeSearch.output step start n w = .inr c) :
    (∫⁻ w, reads step start w ∂law) = average step start n := by
  have eq : reads step start = fun w => ((inputs step start n w).card : ENNReal) := by
    funext w
    refine le_antisymm (iSup_le fun q => ?_) (le_iSup
      (fun q => ((inputs step start q w).card : ENNReal)) n)
    refine Nat.cast_le.mpr (Finset.card_le_card ?_)
    rcases le_total q n with le|le
    · exact increasing step start w le
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨c,h⟩ := done w
    unfold inputs path prefixAt
    rw [OracleMachine.completed_run step n k start (shared w) c h]
  rw [eq]
  exact expectation (prefixAt step start n) (fun l => ((keys l).toFinset.card : ENNReal))

end
end FormalProof4FHE.HasteBoots.WhirReadExpectation
