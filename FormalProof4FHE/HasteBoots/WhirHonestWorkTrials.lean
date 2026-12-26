module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkWeighted
public import FormalProof4FHE.HasteBoots.WhirHonestTrialFrame
public import FormalProof4FHE.HasteBoots.WhirHonestJointTrials

@[expose] public section
/-! Count only the distinct proof-of-work and coset keys that can initiate
a trial. The machine still executes the complete shared history. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkTrials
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

def price (limit g : ℕ) := effective limit * ENNReal.ofReal (WhirCausalQueries.sumPrice g : ℝ)

def Within (s : Machine k) (t : ℕ) (w : World) :=
  WhirHonestWorkWeighted.Within (step k) s q 106 t w ∧ WhirHonestWorkWeighted.Within (step k) s q 78 t w ∧
  WhirHonestWorkWeighted.Within (step k) s q 47 t w ∧ WhirHonestWorkWeighted.Within (step k) s q 34 t w

omit [NeZero k] in
theorem full (s : Machine k) (w : World) : Within q s q w :=
  ⟨Or.inl (WhirHonestWorkFocus.count_le ..),Or.inl (WhirHonestWorkFocus.count_le ..),
    Or.inl (WhirHonestWorkFocus.count_le ..),Or.inl (WhirHonestWorkFocus.count_le ..)⟩

section
variable (sel : WhirKeyCache.Selectors) (l off : ℕ)
    (s : Machine k) (cfg : Config q g k)

def tests (u : World) :=
  let test := fun {b d t j : ℕ} (c : WhirOodBinding.Config b j d t g) reader =>
    ∀ a, WhirCausalTrial.Covered (step k) s q reader t a u → Framed u a.seed → WhirCausalQueries.Tested c a u
  test cfg.first.toConfig (read0 pr ctx q sel l off s cfg) ∧
  test cfg.second.toConfig (read1 pr ctx q sel l off s cfg) ∧
  test cfg.third.toConfig (read2 pr ctx q sel l off s cfg) ∧
  test cfg.last (read3 pr ctx q sel l s)

omit [NeZero k] in
private theorem replaceConfig (u : World) (a b : WhirFinalPath.Setup (Machine k)
    (Option (WhirForkVerifier.Result k)) q g) (h : a.w = b.w) :
    tests pr ctx q sel l off s (WhirFinalPath.Setup.build q a) u =
      tests pr ctx q sel l off s (WhirFinalPath.Setup.build q b) u := by
  cases a
  cases b
  cases h
  rfl
end

def Checks (data : WhirForkPath.Public n m k) (s : Machine k) (u : World) :=
  tests pr data.ctx q (selectors pr data) (initial pr data) (offset pr data) s (aux pr data z q) u

theorem same (a b : WhirForkPath.Public n m k) (s : Machine k) (u : World) :
    Checks pr q z {a with ctx := ctx} s u = Checks pr q z {b with ctx := ctx} s u := by
  let a' := {a with ctx := ctx}
  let b' := {b with ctx := ctx}
  have len : initial pr a' = initial pr b' := rfl
  have off : offset pr a' = offset pr b' := rfl
  change Checks pr q z a' s u = Checks pr q z b' s u
  rw [Checks,Checks,len,off,WhirHonestJointPlan.same_selectors pr a' b']
  unfold aux setup
  apply replaceConfig
  exact Eq.trans (b := z.w) rfl rfl


variable (t : ℕ)

private theorem focused {S R : Type} {b j d t : ℕ}
    (stepFn : S → OracleMachine.Command S R) (start : S) (q limit : ℕ)
    (cfg : WhirOodBinding.Config b j d t g)
    (pick : ℕ → WhirCausalTrial.Packet (S ⊕ R) → WhirFoldTransfer.Attempt b j) :
    ∃ e : Set World, law e ≤ effective limit *
        ENNReal.ofReal (WhirCausalQueries.price g b j t cfg.cert.A : ℝ) ∧
      ∀ u ∉ e, WhirHonestWorkWeighted.Within stepFn start q t limit u → ∀ a,
        WhirCausalTrial.Covered stepFn start q pick t a u → Framed u a.seed →
        WhirCausalQueries.Tested cfg a u :=
  WhirHonestWorkWeighted.threshold stepFn start q pick cfg.w d t g cfg.cert.A limit
    (by have := cfg.params.2.1; omega)

theorem priced (pub : WhirForkPath.Public n m k) (s : Machine k) :
    ∃ e : Set World, law e ≤ price t g ∧ ∀ u ∉ e, Within q s t u → u ∉ WhirTotalView.bad ∧ Checks pr q z pub s u := by
  let cfg := aux pr pub z q
  obtain ⟨e0,b0,h0⟩ := focused (step k) s q t cfg.first.toConfig (WhirHonestJointCoverage.read0 pr pub z q s)
  obtain ⟨e1,b1,h1⟩ := focused (step k) s q t cfg.second.toConfig (WhirHonestJointCoverage.read1 pr pub z q s)
  obtain ⟨e2,b2,h2⟩ := focused (step k) s q t cfg.third.toConfig (WhirHonestJointCoverage.read2 pr pub z q s)
  obtain ⟨e3,b3,h3⟩ := focused (step k) s q t cfg.last (WhirHonestJointCoverage.read3 pr pub q s)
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
  obtain ⟨f0,f1,f2,f3⟩ := WhirHonestTrialFrame.machine v.pr v.pub v.z v.q v.fuel v.init hit
  exact ⟨h0 _ c0 f0,h1 _ c1 f1,h2 _ c2 f2,ok,h3 _ c3 f3 ok⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkTrials
