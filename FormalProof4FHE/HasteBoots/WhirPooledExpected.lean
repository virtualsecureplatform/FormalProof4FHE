module
public import FormalProof4FHE.HasteBoots.WhirPooledTrial
public import FormalProof4FHE.HasteBoots.WhirHonestWorkTrials
public import FormalProof4FHE.HasteBoots.WhirHonestWorkVerifier

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledExpected
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveRounds (sound residual)
open WhirHonestJointPlan (Setup program joined execution)
open WhirHonestJointOod (fixed)
open WhirRepresentative (step Geometry)
open WhirCausalQueries (nonneg)
open WhirTrialCoverage (aux)
open WhirHonestJointTrials (Machine Config read0 read1 read2 read3)
open WhirCausalTrace (selectors)
open WhirNonceOffsets (initial)
open WhirInitialReplay (offset)
open WhirRepresentative (setup)
open WhirHonestAdaptivePrefix (Framed)
open WhirHonestWorkWeighted (effective)
noncomputable section

variable {n m k g : ℕ} [NeZero k] {X : Type} (pre : OracleProgram.Program X)
    (choose : X → Setup n m k g) (pr ctx : Digest) (q : ℕ) (z : Geometry g)


open WhirSharedMachine (history)
open WhirPooledTrial (mass active)
open WhirHonestWorkTrials (Checks same)
open WhirHonestAdaptivePlan (cost)

def rate (g : ℕ) := ENNReal.ofReal (WhirCausalQueries.sumPrice g : ℝ)

theorem live {A : Type} (p : OracleProgram.Program A) (u : World) (i : ℕ)
    (h : u ∈ active OracleProgramMachine.step p i) : i < cost p u := by
  by_contra! ge
  change CausalSeedExposure.request OracleProgramMachine.step (history OracleProgramMachine.step i p u).1 ≠ none at h
  unfold history at h
  apply h
  rw [OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data _ _ _).2.1,
    List.getElem?_eq_none ge]
  rfl

variable (D : World → ℕ) (md : Measurable D)
include md
private theorem focused {S R : Type} {b j d t : ℕ}
    (stepFn : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (small : ∀ u i, u ∈ active stepFn start i → i < D u)
    (cfg : WhirOodBinding.Config b j d t g)
    (pick : ℕ → WhirCausalTrial.Packet (S ⊕ R) → WhirFoldTransfer.Attempt b j) :
    ∃ e : Set World, law e ≤ mass law D *
        ENNReal.ofReal (WhirCausalQueries.price g b j t cfg.cert.A : ℝ) ∧
      ∀ u ∉ e, ∀ a,
        WhirCausalTrial.Covered stepFn start q pick t a u →
        WhirCausalQueries.Tested cfg a u :=
  WhirPooledTrial.threshold stepFn start q pick cfg.w d t g cfg.cert.A D md small
    (by have := cfg.params.2.1; omega)

theorem priced (pub : WhirForkPath.Public n m k) (s : Machine k) (small : ∀ u, cost s u ≤ D u) :
    ∃ e : Set World, law e ≤ mass law D * rate g ∧ ∀ u ∉ e, u ∉ WhirTotalView.bad ∧ Checks pr q z pub s u := by
  let cfg := aux pr pub z q
  obtain ⟨e0,b0,h0⟩ := focused D md (step k) s q (fun u i h => (live s u i h).trans_le (small u)) cfg.first.toConfig (WhirHonestJointCoverage.read0 pr pub z q s)
  obtain ⟨e1,b1,h1⟩ := focused D md (step k) s q (fun u i h => (live s u i h).trans_le (small u)) cfg.second.toConfig (WhirHonestJointCoverage.read1 pr pub z q s)
  obtain ⟨e2,b2,h2⟩ := focused D md (step k) s q (fun u i h => (live s u i h).trans_le (small u)) cfg.third.toConfig (WhirHonestJointCoverage.read2 pr pub z q s)
  obtain ⟨e3,b3,h3⟩ := focused D md (step k) s q (fun u i h => (live s u i h).trans_le (small u)) cfg.last (WhirHonestJointCoverage.read3 pr pub q s)
  refine ⟨WhirTotalView.bad ∪ ((e0 ∪ e1) ∪ (e2 ∪ e3)),(measure_union_le _ _).trans ?_,?_⟩
  · rw [WhirTotalView.null,zero_add]
    refine (measure_union_le _ _).trans ((add_le_add
      ((measure_union_le _ _).trans (add_le_add b0 b1))
      ((measure_union_le _ _).trans (add_le_add b2 b3))).trans ?_)
    unfold rate
    rw [← mul_add,← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ bot_le
    have combine (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
        ENNReal.ofReal (x : ℝ) + ENNReal.ofReal (y : ℝ) = ENNReal.ofReal ((x+y : ℚ) : ℝ) := by
      rw [Rat.cast_add,ENNReal.ofReal_add (by exact_mod_cast hx) (by exact_mod_cast hy)]
    rw [combine _ _ (nonneg ..) (nonneg ..),combine _ _ (nonneg ..) (nonneg ..),
      combine _ _ (add_nonneg (nonneg ..) (nonneg ..)) (add_nonneg (nonneg ..) (nonneg ..))]
    exact le_rfl
  intro u out
  simp only [Set.mem_union,not_or] at out
  obtain ⟨good,⟨n0,n1⟩,n2,n3⟩ := out
  exact ⟨good,fun a cov _ => h0 u n0 a cov,fun a cov _ => h1 u n1 a cov,
    fun a cov _ => h2 u n2 a cov,fun a cov _ => h3 u n3 a cov⟩

set_option maxHeartbeats 500000 in
theorem machine (small : ∀ u, cost (program pre (fixed choose z) pr ctx q) u ≤ D u) :
    ∃ e : Set World, law e ≤ mass law D * rate g ∧ ∀ u ∉ e,
      let v := joined pre (fixed choose z) pr ctx q (answer pre u)
      u ∉ residual v → sound v u := by
  let s := program pre (fixed choose z) pr ctx q
  let pub := {(choose (answer pre (fun _ => 0))).pub with ctx := ctx}
  obtain ⟨e,se,he⟩ := priced pr q z D md pub s small
  refine ⟨e,se,?_⟩
  intro u out v clean a p o tr hit
  obtain ⟨good,checks⟩ := he u out
  have actual : Checks v.pr v.q v.z v.pub s u := by
    exact (same pr ctx q z (choose (answer pre u)).pub (choose (answer pre (fun _ => 0))).pub s u).mpr checks
  obtain ⟨h0,h1,h2,h3⟩ := actual
  simp only [WhirHonestAdaptiveRounds.residual,Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at clean
  have eq := congrArg Prod.snd (execution pre (fixed choose z) pr ctx q u)
  have safe := mt (WhirHonestLogRecovery.seed q eq 32).mpr clean.2
  obtain ⟨c0,c1,c2,c3,ok⟩ := WhirHonestJointCoverage.machine v.pr v.pub v.z v.q s v.fuel v.init
    eq hit clean.1 good safe
  obtain ⟨f0,f1,f2,f3⟩ := WhirHonestTrialFrame.machine v.pr v.pub v.z v.q v.fuel v.init hit
  exact ⟨h0 _ c0 f0,h1 _ c1 f1,h2 _ c2 f2,ok,h3 _ c3 f3 ok⟩

end
end FormalProof4FHE.HasteBoots.WhirPooledExpected
