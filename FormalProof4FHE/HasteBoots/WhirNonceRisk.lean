module
public import FormalProof4FHE.HasteBoots.WhirNonceSparse

@[expose] public section
/-! Sum first-hit probabilities directly over joint residual logs.
No independence premise on the verifier and nonce search is needed. -/
namespace FormalProof4FHE.HasteBoots.WhirNonceRisk
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case Trace seen)
open WhirAuxFinish (cell)
open WhirJointQueries (Seed)
open WhirPowRetries (cycle)
open WhirNonceSelector (step first)
open WhirCompactSelection (event)
open WhirForcedLifetime (uncertified joint)
open WhirCertificateInterval (lower failed)
open WhirNonceSparse (score)
open scoped Classical
noncomputable section

variable (b : ℕ) (s : Seed) (pick : ℕ → Case)

def win (i : ℕ) := {w | first b (cycle s) i w}

theorem measurable (i : ℕ) : MeasurableSet (win b s i) := by
  have eq : win b s i = WhirSearchSurvival.avoid (WhirNonceOverlap.test b (cycle s))
      (Finset.range i) ∩ (WhirNonceOverlap.test b (cycle s) i).hit := by
    ext w
    simp [win,first,WhirNonceSelector.hit,WhirSearchSurvival.avoid,WhirNonceOverlap.test,and_comm]
  rw [eq]
  exact (WhirSearchSurvival.avoid_measurable _ _).inter (WhirSearchSurvival.measurable _)

theorem event_measurable (c : Case) : MeasurableSet (event c) := by
  have eq : event c = ⋃ r ∈ joint c, cell r := by
    ext w
    simp only [event,joint,WhirSelectionBias.covered_iff,Set.mem_iUnion,exists_prop]
  rw [eq]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => assignment_measurable _ _

def term (i : ℕ) := ∑ r ∈ joint (pick i),
  score b s r i * (256 : ENNReal)⁻¹ ^ (seen r).card

def total (q : ℕ) := ∑ i ∈ Finset.range q, term b s pick i

theorem branch (grind : b = 17 ∨ b = 18) {i : ℕ} (hi : i < 2^64) :
    law (win b s i ∩ event (pick i)) = term b s pick i := by
  have meas := measurable b s i
  unfold event term joint
  rw [Set.inter_comm,← Measure.restrict_apply' meas,Case.mass]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Measure.restrict_apply' meas,Set.inter_comm,win,WhirNoncePosterior.exact b s r hi,
    WhirNonceSparse.exact b s r grind hi,cell,assignment_mass]
  rfl

theorem prefix_mass (grind : b = 17 ∨ b = 18) {q : ℕ} (fit : q ≤ 2^64) :
    lower (step b (cycle s) pick) (.inl 0) q = total b s pick q := by
  let f := fun i => win b s i ∩ event (pick i)
  have eq : failed (step b (cycle s) pick) (.inl 0) q = ⋃ i ∈ Finset.range q, f i := by
    ext w
    constructor
    · rintro ⟨c,out,h⟩
      obtain ⟨i,m,e,a⟩ := (WhirNonceSelector.selected b _ pick q w c).mp out
      subst c
      exact Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr m,a,h⟩
    · intro h
      obtain ⟨i,m,a,e⟩ := Set.mem_iUnion₂.mp h
      exact ⟨pick i,(WhirNonceSelector.selected b _ pick q w _).mpr
        ⟨i,Finset.mem_range.mp m,rfl,a⟩,e⟩
  have dis : Set.PairwiseDisjoint (↑(Finset.range q) : Set ℕ) f := by
    intro i _ j _ ne
    apply Set.disjoint_left.mpr
    rintro w ⟨⟨hi,a⟩,_⟩ ⟨⟨hj,d⟩,_⟩
    exact ne (le_antisymm (le_of_not_gt fun lt => a j lt hj) (le_of_not_gt fun lt => d i lt hi))
  rw [← WhirCertificateInterval.failed_mass,eq,measure_biUnion_finset dis
    (fun i _ => (measurable b s i).inter (event_measurable _))]
  exact Finset.sum_congr rfl fun i m => branch b s pick grind ((Finset.mem_range.mp m).trans_le fit)

theorem exact (grind : b = 17 ∨ b = 18) :
    law (uncertified (step b (cycle s) pick) (.inl 0)) = total b s pick (2^64) :=
  (WhirNonceSelector.cycle_exact b pick s).trans (prefix_mass b s pick grind le_rfl)

theorem interval (grind : b = 17 ∨ b = 18) {q : ℕ} (fit : q ≤ 2^64) :
    total b s pick q ≤ law (uncertified (step b (cycle s) pick) (.inl 0)) ∧
    law (uncertified (step b (cycle s) pick) (.inl 0)) ≤
      total b s pick q + WhirPowRetries.miss b ^ q := by
  have h := WhirCertificateInterval.interval (step b (cycle s) pick) (.inl 0) q
  rwa [prefix_mass b s pick grind fit,← WhirCertificateInterval.pending_mass,
    WhirNonceSelector.pending,WhirPowRetries.before_wrap b grind s q fit] at h

end
end FormalProof4FHE.HasteBoots.WhirNonceRisk
