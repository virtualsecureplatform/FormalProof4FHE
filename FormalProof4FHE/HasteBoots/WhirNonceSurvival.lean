module
public import FormalProof4FHE.HasteBoots.WhirNonceJoin

@[expose] public section
/-! Exact remaining probability of a late nonce winner after arbitrary
observations, excluding worlds where the cycle will never succeed. -/
namespace FormalProof4FHE.HasteBoots.WhirNonceSurvival
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Trace Case)
open WhirAuxFinish (cell)
open WhirPowRetries (cycle pending)
open WhirJointQueries (Seed)
open WhirNonceSelector (step)
open WhirNonceOverlap (test)
open WhirNoncePosterior (chance rest losing separate)
open WhirNonceSparse (survival)
open WhirSearchSurvival (avoid reset untouched)
open WhirForcedLifetime (uncertified)
open WhirCertificateInterval (failed)
open scoped Classical
noncomputable section

variable (b : ℕ) (s : Seed) (l : Trace)

theorem avoid_eq (q : ℕ) :
    pending b (cycle s) q = avoid (test b (cycle s)) (Finset.range q) := by
  rw [WhirPowRetries.pending_eq]
  ext w
  simp [avoid,WhirPowRetries.attempts,test]

theorem product (u : Finset ℕ) (fit : ∀ j ∈ u, j < 2^64) :
    law (avoid (test b (cycle s)) u ∩ cell l) =
      (∏ j ∈ u, (1 - chance b s l j)) * law (cell l) := by
  induction u using Finset.induction_on with
  | empty => simp [avoid]
  | @insert j u hj ih =>
    have lt := fit j (Finset.mem_insert_self _ _)
    have prev (k) (m : k ∈ u) := fit k (Finset.mem_insert_of_mem m)
    have split : avoid (test b (cycle s)) (insert j u) =
        (test b (cycle s) j).hitᶜ ∩ avoid (test b (cycle s)) u := by
      ext w
      simp [avoid]
    have fix : reset (rest b s l j) ⁻¹' cell l = cell l := by
      rw [← WhirAdaptiveSearch.residual_hit]
      exact untouched _ _ Finset.sdiff_disjoint
    have old := WhirSearchSurvival.stable (test b (cycle s)) (rest b s l j) u
      (fun k m => separate b s l lt (prev k m) (by rintro rfl; contradiction))
    rw [split,Set.inter_assoc,losing b s l j (avoid (test b (cycle s)) u ∩ cell l)
      ((WhirSearchSurvival.avoid_measurable _ _).inter (assignment_measurable _ _))
      (fun _ h => h.2) (by rw [Set.preimage_inter,old,fix]),ih prev,Finset.prod_insert hj,mul_assoc]

theorem mass (grind : b = 17 ∨ b = 18) {q : ℕ} (fit : q ≤ 2^64) :
    law (cell l ∩ pending b (cycle s) q) = survival b s l q * law (cell l) := by
  rw [avoid_eq,Set.inter_comm,product b s l _ (fun _ m => (Finset.mem_range.mp m).trans_le fit),
    WhirNonceSparse.survival_eq b s l grind fit]

def late (q : ℕ) := pending b (cycle s) q \ pending b (cycle s) (2^64)

def tail (q : ℕ) :=
  survival b s l q * law (cell l) - survival b s l (2^64) * law (cell l)

theorem exact (grind : b = 17 ∨ b = 18) {q : ℕ} (fit : q ≤ 2^64) :
    law (cell l ∩ late b s q) = tail b s l q := by
  have sub : cell l ∩ pending b (cycle s) (2^64) ⊆ cell l ∩ pending b (cycle s) q := by
    rw [avoid_eq,avoid_eq]
    rintro w ⟨m,h⟩
    exact ⟨m,Set.mem_iInter₂.mpr fun j hj =>
      Set.mem_iInter₂.mp h j (Finset.range_mono fit hj)⟩
  have meas : MeasurableSet (cell l ∩ pending b (cycle s) (2^64)) := by
    rw [avoid_eq]
    exact (show MeasurableSet (cell l) from assignment_measurable _ _).inter
      (WhirSearchSurvival.avoid_measurable _ _)
  have eq : cell l ∩ late b s q =
      (cell l ∩ pending b (cycle s) q) \ (cell l ∩ pending b (cycle s) (2^64)) := by
    unfold late
    grind
  rw [eq,measure_sdiff sub meas.nullMeasurableSet (measure_ne_top _ _),
    mass b s l grind fit,mass b s l grind le_rfl,tail]

theorem cover (pick : ℕ → Case) (q : ℕ) :
    uncertified (step b (cycle s) pick) (.inl 0) ⊆
      failed (step b (cycle s) pick) (.inl 0) q ∪ late b s q := by
  rw [WhirCertificateEvent.exact_event]
  intro w h
  rcases WhirCertificateInterval.cover _ _ q h with yes|wait
  · exact Or.inl yes
  rw [WhirNonceSelector.pending] at wait
  refine Or.inr ⟨wait,?_⟩
  rw [← WhirNonceSelector.pending b (cycle s) pick]
  obtain ⟨n,c,out,_⟩ := h
  obtain ⟨i,_,eq,win⟩ := (WhirNonceSelector.selected b _ pick n w c).mp out
  have done := (WhirNonceSelector.selected b (cycle s) pick (2^64) w c).mpr
    ⟨i,WhirNonceSelector.early _ _ (WhirNonceSelector.wrap s) win,eq,win⟩
  rintro ⟨t,ht⟩
  cases ht.symm.trans done

end
end FormalProof4FHE.HasteBoots.WhirNonceSurvival
