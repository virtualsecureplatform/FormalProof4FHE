module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkConditional
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptivePrefix

import all Init.Data.String.Defs
@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkWeighted
open WhirHonestWorkFocus (count time rank stopped replayable)
open WhirHonestWorkPrior (prior)
open WhirCausalTrial (Packet observe replay event Covered free)
open WhirHonestQueryRank (stop exposedKeys)
open WhirMerkleCache (cut)
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open WhirGoldFour (K)
open WhirJointQueries (Log Seed Nonce powInput queryInput coord budget)
open WhirSharedMachine (first seen history)
open WhirMerkleCache (past)
open WhirFoldTransfer (Attempt valid capSet sample)
open WhirSharedShake (shift)
open ObservationReplay (Replayable)
open WhirHonestNonceScope (Outside outsideTrials)
open WhirHonestAdaptivePrefix (Framed)
open scoped Classical
noncomputable section

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S)
    (q : ℕ) {t b k : ℕ} {u : World} {s : Seed} {n : Nonce}


/-- Any trial after the early window needs a successful block in its past. -/
def Within (t limit : ℕ) (v : World) :=
  count step start q t v ≤ limit ∨
    (6 ≤ limit ∧ limit ≤ 76 ∧ count step start q t v ≤ limit + 66 ∧
      ∀ j, limit ≤ j → j < count step start q t v → time step start q t j v < q →
        v ∈ prior step start q t j)

def effective (limit : ℕ) := (limit : ENNReal) * (81 / 80)

variable (pick : ℕ → Packet (S ⊕ R) → Attempt b k) (w : K) (d t g A : ℕ)

theorem late (j m : ℕ) (fits : b ≤ 64) :
    law (prior step start q t j ∩ {v | v ∈ event step start pick w d t g A (time step start q t j v) m}) ≤ (j : ENNReal) * (1/2^17) *
      ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) := by
  let f := fun p : Log (ℕ × Packet (S ⊕ R)) => pick p.1.1 p.1.2
  have h := WhirHonestWorkConditional.adaptive shift WhirSharedShake.shift_inj
    (past := stopped step start q t j m) (replayable step start q t j m)
    _ (WhirHonestWorkPrior.stable step start q t j m)
    (fun p => powInput (f p).seed (f p).nonce)
    (fun p => queryInput (f p).seed (f p).nonce t) t (2^(24-g)) fits
    (fun p => capSet w d A (f p)) _ (fun _ => WhirFoldTransfer.cap_card _ _ _ _)
  refine (measure_mono ?_).trans (h.trans (mul_le_mul_of_nonneg_right
    (WhirHonestWorkPrior.mass step start q t j) bot_le))
  rintro v ⟨hp,hv⟩
  exact ⟨hp,free step start (time step start q t j v) m hv.1 hv.2.1,hv.2.2⟩


theorem limitBound (limit : ℕ) (lo : 6 ≤ limit) :
    (limit : ENNReal) + 66 * 142 * (1/2^17) ≤ effective limit := by
  unfold effective
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_one,ENNReal.toReal_ofNat,ENNReal.toReal_natCast,ENNReal.toReal_mul]
  have h : (6 : ℝ) ≤ limit := by exact_mod_cast lo
  linarith

theorem threshold (limit : ℕ) (fits : b ≤ 64) :
    ∃ exc : Set World, law exc ≤ effective limit *
        ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) ∧
      ∀ v ∉ exc, Within step start q t limit v → ∀ a, Covered step start q pick t a v → Framed v a.seed → valid w d t g a v →
        A ≤ (sample w d a.word a.alpha a.target).card * 2^k := by
  by_cases lo : 6 ≤ limit ∧ limit ≤ 76
  · let B := ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ)
    let E (j m : ℕ) := {v | v ∈ event step start pick w d t g A (time step start q t j v) m}
    let e (j : ℕ) := {v | ∀ᶠ m in Filter.atTop, v ∈ E j m}
    have eventual (j : ℕ) (D : Set World) (c : ENNReal)
        (bd : ∀ m, law (D ∩ E j m) ≤ c) : law (D ∩ e j) ≤ c := by
      let tails (n : ℕ) := {v | v ∈ D ∧ ∀ m ≥ n, v ∈ E j m}
      have mono : Monotone tails := fun _ _ le _ h => ⟨h.1,fun m hm => h.2 m (le.trans hm)⟩
      refine (measure_mono (t := ⋃ n, tails n) ?_).trans ?_
      · rintro v ⟨hd,hv⟩
        obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 hv
        exact Set.mem_iUnion.mpr ⟨n,hd,hn⟩
      rw [mono.measure_iUnion]
      exact iSup_le fun n => (measure_mono (s := tails n) (t := D ∩ E j n) (fun _ hv => ⟨hv.1,hv.2 n le_rfl⟩)).trans (bd n)
    let first (i : Fin limit) := e i
    let rest (i : Fin 66) := prior step start q t (limit+i.val) ∩ e (limit+i.val)
    have early (i : Fin limit) : law (first i) ≤ B := by
      change law (e i) ≤ B
      rw [← Set.univ_inter (e i)]
      apply eventual
      intro m
      rw [Set.univ_inter]
      exact WhirHonestWorkFocus.trial step start q pick w d t g A i m fits
    have tailBound (i : Fin 66) : law (rest i) ≤ 142 * (1/2^17) * B := by
      refine eventual _ _ _ fun m => (late step start q pick w d t g A (limit+i.val) m fits).trans ?_
      have hj : ((limit + i.val : ℕ) : ENNReal) ≤ 142 := by
        exact_mod_cast (show limit + i.val ≤ 142 by omega)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj bot_le) bot_le
    refine ⟨(⋃ i, first i) ∪ (⋃ i, rest i),?_,?_⟩
    · refine (measure_union_le _ _).trans ((add_le_add
        ((measure_iUnion_fintype_le law first).trans (sum_le_sum fun i _ => early i))
        ((measure_iUnion_fintype_le law rest).trans (sum_le_sum fun i _ => tailBound i))).trans ?_)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
        ← mul_assoc,← add_mul]
      exact mul_le_mul_of_nonneg_right (limitBound limit lo.1) bot_le
    intro v out small a cov frame ok
    obtain ⟨i,h,probe,eq⟩ := cov
    obtain ⟨j,lt,when⟩ := rank step start q i ok.1 frame h probe
    by_contra miss
    apply out
    have hit : v ∈ e j := by
      filter_upwards [eq] with m hm
      simp only [E,when,event,Set.mem_ofPred_eq,hm]
      exact ⟨ok.1,h,WhirFoldTransfer.hit ok miss⟩
    by_cases hj : j < limit
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hit⟩)
    obtain ⟨_,_,le,hp⟩ := small.resolve_left (by omega)
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨j-limit,by omega⟩,?_⟩)
    dsimp only [rest]
    rw [Nat.add_sub_of_le (le_of_not_gt hj)]
    exact ⟨hp j (by omega) lt (by rw [when];exact i.isLt),hit⟩
  · obtain ⟨exc,le,ok⟩ := WhirHonestWorkFocus.threshold step start q pick w d t g A limit fits
    refine ⟨exc,le.trans (mul_le_mul_of_nonneg_right ?_ bot_le),fun v out small =>
      ok v out (small.resolve_right (fun h => lo ⟨h.1,h.2.1⟩))⟩
    exact le_mul_of_one_le_right bot_le (by rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; norm_num : (1 : ENNReal) ≤ 81/80)

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkWeighted
