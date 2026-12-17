module
public import FormalProof4FHE.HasteBoots.WhirSeedPrefix
public import FormalProof4FHE.HasteBoots.WhirLiftFreeze

@[expose] public section
/-! Charge a fresh block against only the histories that still survive.
A partial read is included in the past with the full block it exposed. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkSurvival
open InputIndexedOracle NativeTranscript WhirSharedMachine
open NativeRootMessage (Digest)
open ObservationReplay MeasureTheory ProbabilityTheory OracleHistoryCharge
open WhirMerkleCache (past hit stable fresh)
noncomputable section

variable {S A : Type} (step : S → OracleMachine.Command S A) (s : S)

def Known (i : ℕ) (B : Set World) :=
  ∀ u v, (past step s i v).run = (past step s i u).run → (v ∈ B ↔ u ∈ B)

theorem measurable (i : ℕ) (B : Set World) (known : Known step s i B) : MeasurableSet B := by
  let P := past step s i
  have rp := WhirMerkleCache.replay step s i
  let _inst := histories_countable rp
  have part : B = ⋃ h, fiber P h ∩ B := by rw [← Set.iUnion_inter, fibers_cover, Set.univ_inter]
  rw [part]
  apply MeasurableSet.iUnion
  intro h
  rcases Set.eq_empty_or_nonempty (fiber P h ∩ B) with empty|⟨u,hu,hb⟩
  · rw [empty]; exact MeasurableSet.empty
  have sub : fiber P h ⊆ B := fun _ hv => (known u _ (hv.trans hu.symm)).mpr hb
  rw [Set.inter_eq_left.mpr sub]
  exact OracleHistoryCharge.fiber_measurable rp h

theorem charge (i n : ℕ) (B : Set World) (known : Known step s i B) (t : World → Finset Digest)
    (cap : ∀ u, (t u).card ≤ n)
    (fixed : ∀ u v, (past step s i v).run = (past step s i u).run → t v = t u) :
    law (B ∩ hit step s i t) ≤ law B * ((n : ENNReal) / 2^512) := by
  let P := past step s i
  have rp : Replayable P := WhirMerkleCache.replay step s i
  let _inst := histories_countable rp
  let b := (n : ENNReal) / 2^512
  let e := B ∩ hit step s i t
  have localBound (h : Histories P) : law (fiber P h ∩ e) ≤ law (fiber P h ∩ B) * b := by
    by_cases hex : (fiber P h ∩ e).Nonempty
    · obtain ⟨u,hu,hb,x,hx,hf,ht⟩ := hex
      have sub : fiber P h ⊆ B := fun _ hv => (known u _ (hv.trans hu.symm)).mpr hb
      rw [Set.inter_eq_left.mpr sub]
      have he : fiber P h = {v | (P v).run = (P u).run} := by
        change (P u).run = h.val at hu
        rw [hu]
        rfl
      refine (measure_mono (t := fiber P h ∩ {v | block v x 0 64 ∈ t u}) ?_).trans ?_
      · rintro v ⟨hv,_,y,_,hy,hy'⟩
        refine ⟨hv,?_⟩
        rw [he] at hv
        rw [(stable step s (le_refl i) u v hv).1,hf] at hy
        cases hy
        rw [fixed u v hv] at hy'
        exact hy'
      · rw [← cond_mul_eq_inter (OracleHistoryCharge.fiber_measurable rp h),he,
          OracleSeedGuessing.fresh_seed_targets rp u x (t u) (fresh step s i u x hx),mul_comm]
        exact mul_le_mul_of_nonneg_left (ENNReal.div_le_div_right (Nat.cast_le.mpr (cap u)) _) bot_le
    · rw [Set.not_nonempty_iff_eq_empty.mp hex,measure_empty]
      exact bot_le
  calc
    law e = law (⋃ h, fiber P h ∩ e) := by rw [← Set.iUnion_inter, fibers_cover, Set.univ_inter]
    _ ≤ ∑' h, law (fiber P h ∩ e) := measure_iUnion_le _
    _ ≤ ∑' h, law (fiber P h ∩ B) * b := ENNReal.tsum_le_tsum localBound
    _ = law B * b := by
      have disj : Pairwise (fun h j => Disjoint (fiber P h ∩ B) (fiber P j ∩ B)) :=
        fun _ _ ne => (fibers_disjoint P ne).mono Set.inter_subset_left Set.inter_subset_left
      rw [ENNReal.tsum_mul_right, ← measure_iUnion disj
        (fun h => (OracleHistoryCharge.fiber_measurable rp h).inter (measurable step s i B known)),
        ← Set.iUnion_inter, fibers_cover, Set.univ_inter]

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkSurvival
