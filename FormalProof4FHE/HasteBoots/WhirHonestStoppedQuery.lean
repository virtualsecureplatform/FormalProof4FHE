module
public import FormalProof4FHE.HasteBoots.WhirRoundExposure

@[expose] public section
/-! Charge a query at one causal stopping time. The stopped observation
includes the full digest at every exposed key, as in WhirMerkleCache.past. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStoppedQuery
open InputIndexedOracle NativeTranscript MeasureTheory ProbabilityTheory
open OracleMachine ObservationReplay OracleHistoryCharge
open WhirSharedMachine (history seen)
open WhirMerkleCache (cache past cut cut_stable)
open WhirRoundExposure (Pick pick indices conditional sampled)
open NativeIndexRequest (typedDraws)
open scoped Classical
noncomputable section

variable {S A : Type} (step : S → Command S A) (start : S)
    (stop : ℕ → ((S ⊕ A) × List Observation) → Prop) (q : ℕ)

def stopped (u : World) := past step start (cut step start stop q u) u

theorem replay : Replayable (stopped step start stop q) := by
  constructor
  · intro u
    exact (WhirMerkleCache.replay step start _).truthful u
  · intro u v h
    have same := (WhirMerkleCache.replay step start (cut step start stop q u)).replay u v h
    unfold stopped
    rw [cut_stable step start stop q _ u v same le_rfl]
    exact same

theorem cell (u v : World) :
    (stopped step start stop q v).run = (stopped step start stop q u).run ↔
    (past step start (cut step start stop q u) v).run =
      (past step start (cut step start stop q u) u).run := by
  constructor
  · intro h
    apply (WhirMerkleCache.replay step start _).replay
    have ok := (replay step start stop q).truthful v
    rw [h] at ok
    exact ok
  · intro h
    unfold stopped
    rw [cut_stable step start stop q _ u v h le_rfl]
    exact h

def read {B : Type} (f : Pick S A B) (w : World) :=
  pick step start (cut step start stop q w) f w

private theorem fixed {B : Type} (f : Pick S A B) (u v : World)
    (h : (past step start (cut step start stop q u) v).run =
      (past step start (cut step start stop q u) u).run) :
    read step start stop q f v = read step start stop q f u := by
  unfold read
  rw [cut_stable step start stop q _ u v h le_rfl]
  exact WhirRoundExposure.fixed step start _ f u v h

variable (b t : ℕ) (key : Pick S A Input) (good : Pick S A (Finset (Fin (2^b))))

def rare (r : ENNReal) := {w : World |
  let x := read step start stop q key w
  let g := read step start stop q good w
  seen step x (cut step start stop q w) start w = false ∧ ((g.card : ENNReal) / 2^b)^t ≤ r ∧
    ∀ k ∈ indices b t x w, k ∈ g.image Fin.val}

theorem charge (fits : b ≤ 64) (r : ENNReal) :
    law (rare step start stop q b t key good r) ≤ r := by
  let P := stopped step start stop q
  have rp : Replayable P := replay step start stop q
  let _inst := histories_countable rp
  let e := rare step start stop q b t key good r
  have localBound (h : Histories P) : law (fiber P h ∩ e) ≤ law (fiber P h) * r := by
    by_cases hex : (fiber P h ∩ e).Nonempty
    · obtain ⟨u,hu,hx,small,_⟩ := hex
      let x := read step start stop q key u
      let g := read step start stop q good u
      let j := cut step start stop q u
      have he : fiber P h = {v | (past step start j v).run = (past step start j u).run} := by
        change (P u).run = h.val at hu
        ext v
        simp only [Set.mem_ofPred_eq]
        rw [← cell step start stop q u v]
        change (P v).run = h.val ↔ (P v).run = (P u).run
        rw [hu]
      refine (measure_mono (t := fiber P h ∩
        {w | ∀ i, typedDraws b t (block w x 0 (t*8)) i ∈ g}) ?_).trans ?_
      · rintro v ⟨hv,_,_,hit⟩
        refine ⟨hv,?_⟩
        rw [he] at hv
        rw [fixed step start stop q key u v hv,fixed step start stop q good u v hv] at hit
        exact sampled b t x v g hit
      rw [← cond_mul_eq_inter (OracleHistoryCharge.fiber_measurable rp h),he,
        conditional step start j b t fits u x hx g,mul_comm]
      exact mul_le_mul_of_nonneg_left small bot_le
    rw [Set.not_nonempty_iff_eq_empty.mp hex,measure_empty]
    exact bot_le
  calc
    law e = law (⋃ h, fiber P h ∩ e) := by rw [← Set.iUnion_inter, fibers_cover, Set.univ_inter]
    _ ≤ ∑' h, law (fiber P h ∩ e) := measure_iUnion_le _
    _ ≤ ∑' h, law (fiber P h) * r := ENNReal.tsum_le_tsum localBound
    _ = r := by rw [ENNReal.tsum_mul_right, ← measure_iUnion (fibers_disjoint P)
                    (OracleHistoryCharge.fiber_measurable rp), fibers_cover, measure_univ, one_mul]

end
end FormalProof4FHE.HasteBoots.WhirHonestStoppedQuery
