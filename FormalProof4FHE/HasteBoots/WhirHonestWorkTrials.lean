module
public import FormalProof4FHE.HasteBoots.WhirHonestJointTrials

@[expose] public section
/-! Count only the distinct proof-of-work and coset keys that can initiate
a trial. The machine still executes the complete shared history. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkTrials
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveRounds (sound price residual)
open WhirHonestJointPlan (Setup program joined execution)
open WhirHonestJointOod (fixed)
open WhirRepresentative (step Geometry)
open WhirCausalQueries (ranked_bound nonneg)
open WhirTrialCoverage (aux)
open WhirHonestJointTrials (Checks Machine same)
open WhirHonestRankedTrial (count)
noncomputable section

variable {n m k g : ℕ} [NeZero k] {X : Type} (pre : OracleProgram.Program X)
    (choose : X → Setup n m k g) (pr ctx : Digest) (q : ℕ) (z : Geometry g)

def Within (s : Machine k) (t : ℕ) (w : World) :=
  count (step k) s q 106 w ≤ t ∧ count (step k) s q 78 w ≤ t ∧
  count (step k) s q 47 w ≤ t ∧ count (step k) s q 34 w ≤ t

omit [NeZero k] in
theorem full (s : Machine k) (w : World) : Within q s q w :=
  ⟨WhirHonestRankedTrial.count_le ..,WhirHonestRankedTrial.count_le ..,
    WhirHonestRankedTrial.count_le ..,WhirHonestRankedTrial.count_le ..⟩

variable (t : ℕ)

theorem priced (pub : WhirForkPath.Public n m k) (s : Machine k) :
    ∃ e : Set World, law e ≤ price t g ∧ ∀ u ∉ e, Within q s t u → u ∉ WhirTotalView.bad ∧ Checks pr q z pub s u := by
  let cfg := aux pr pub z q
  obtain ⟨e0,b0,h0⟩ := ranked_bound (step k) s q t cfg.first.toConfig (WhirHonestJointCoverage.read0 pr pub z q s)
  obtain ⟨e1,b1,h1⟩ := ranked_bound (step k) s q t cfg.second.toConfig (WhirHonestJointCoverage.read1 pr pub z q s)
  obtain ⟨e2,b2,h2⟩ := ranked_bound (step k) s q t cfg.third.toConfig (WhirHonestJointCoverage.read2 pr pub z q s)
  obtain ⟨e3,b3,h3⟩ := ranked_bound (step k) s q t cfg.last (WhirHonestJointCoverage.read3 pr pub q s)
  refine ⟨WhirTotalView.bad ∪ ((e0 ∪ e1) ∪ (e2 ∪ e3)),(measure_union_le _ _).trans ?_,?_⟩
  · rw [WhirTotalView.null,zero_add]
    refine (measure_union_le _ _).trans ((add_le_add
      ((measure_union_le _ _).trans (add_le_add b0 b1))
      ((measure_union_le _ _).trans (add_le_add b2 b3))).trans ?_)
    unfold price
    rw [← mul_add,← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ bot_le
    have combine (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
        ENNReal.ofReal (x : ℝ) + ENNReal.ofReal (y : ℝ) = ENNReal.ofReal ((x+y : ℚ) : ℝ) := by
      rw [Rat.cast_add,ENNReal.ofReal_add (by exact_mod_cast hx) (by exact_mod_cast hy)]
    rw [combine _ _ (nonneg ..) (nonneg ..),combine _ _ (nonneg ..) (nonneg ..),
      combine _ _ (add_nonneg (nonneg ..) (nonneg ..)) (add_nonneg (nonneg ..) (nonneg ..))]
    exact le_rfl
  intro u out lim
  simp only [Set.mem_union,not_or] at out
  obtain ⟨good,⟨n0,n1⟩,n2,n3⟩ := out
  exact ⟨good,h0 u n0 lim.1,h1 u n1 lim.2.1,h2 u n2 lim.2.2.1,h3 u n3 lim.2.2.2⟩

set_option maxHeartbeats 500000 in
theorem machine :
    ∃ e : Set World, law e ≤ price t g ∧ ∀ u ∉ e,
      Within q (program pre (fixed choose z) pr ctx q) t u →
      let v := joined pre (fixed choose z) pr ctx q (answer pre u)
      u ∉ residual v → sound v u := by
  let s := program pre (fixed choose z) pr ctx q
  let pub := {(choose (answer pre (fun _ => 0))).pub with ctx := ctx}
  obtain ⟨e,se,he⟩ := priced pr q z t pub s
  refine ⟨e,se,?_⟩
  intro u out lim v clean a p o tr hit
  obtain ⟨good,checks⟩ := he u out lim
  have actual : Checks v.pr v.q v.z v.pub s u := by
    exact (same pr ctx q z (choose (answer pre u)).pub (choose (answer pre (fun _ => 0))).pub s u).mpr checks
  obtain ⟨h0,h1,h2,h3⟩ := actual
  simp only [WhirHonestAdaptiveRounds.residual,Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at clean
  have eq := congrArg Prod.snd (execution pre (fixed choose z) pr ctx q u)
  have safe := mt (WhirHonestLogRecovery.seed q eq 32).mpr clean.2
  obtain ⟨c0,c1,c2,c3,ok⟩ := WhirHonestJointCoverage.machine v.pr v.pub v.z v.q s v.fuel v.init
    eq hit clean.1 good safe
  exact ⟨h0 _ c0,h1 _ c1,h2 _ c2,ok,h3 _ c3 ok⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkTrials
