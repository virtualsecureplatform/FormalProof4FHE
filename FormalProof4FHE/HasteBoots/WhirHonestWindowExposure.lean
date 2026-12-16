module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveScalar

@[expose] public section
/-! Index a first exposure by its position after an adaptively sized prefix.
The prefix is replayed before the indexed observation. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWindowExposure
open InputIndexedOracle NativeTranscript OracleMachine WhirJointQueries WhirGoldFour
open WhirSharedMachine WhirParameters OracleHistoryCharge ObservationReplay WhirRowSearch
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open MeasureTheory ProbabilityTheory Finset TranscriptFrame
open scoped Classical
noncomputable section

variable (profile : Digest) (tag : Input)

open WhirRowReplay (past past_replay past_eq probe fresh)
open WhirLifetimeSearch (path)
open WhirMerkleCache (keys mem_keys)

variable {X : Type} (prep : OracleProgram.Program X) (q : ℕ)
    {S A : Type} (step : S → Command S A) (s : S)
variable {V : Type} (inspect : Input → World → Execution V)
    (certified : ∀ pre, Replayable (inspect pre))
    (safe : ∀ pre u, CausalStreamExposure.seen (inspect pre u).run.2 (streamKey profile tag pre) = false)
    (test : Input → V → K → Prop) (E : ℕ)
    (small : ∀ pre v, (univ.filter (test pre v)).card ≤ E)


def prefixLog (u : World) := (history OracleProgramMachine.step q prep u).2

theorem log_eq (u : World) (le : (path prep u).length ≤ q) :
    prefixLog prep q u = path prep u := by
  unfold prefixLog
  rw [history,OracleProgramMachine.take_run,(WhirPrefixCongruence.prefix_data _ _ _).1]
  exact List.take_of_length_le le

def replayAt (j : ℕ) (u : World) : Execution ((Input × V) ⊕ Unit) := do
  let v ← OracleProgram.run (take (compile OracleProgramMachine.step) q (prep,[])) u
  past profile tag step s inspect ((recover v).2.length + j) u

include certified in
private theorem valid (j : ℕ) : Replayable (replayAt profile tag prep q step s inspect j) := by
  apply bind_replay (OracleProgram.run_replay _)
  exact fun _ => past_replay profile tag step s inspect certified _

private theorem evaluated (j : ℕ) (u : World) :
    (replayAt profile tag prep q step s inspect j u).run =
      let out := (past profile tag step s inspect ((prefixLog prep q u).length + j) u).run
      (out.1, (prefixLog prep q u).map view ++ out.2) := by
  simp only [replayAt,ObservationReplay.run_bind,simulation,recover_pack,prefixLog]
  rfl

private theorem result (j : ℕ) (u : World) (pre : Input)
    (found : first step (history step ((prefixLog prep q u).length + j) s u) =
      some (streamKey profile tag pre)) :
    (replayAt profile tag prep q step s inspect j u).run.1 = .inl (pre,(inspect pre u).run.1) := by
  rw [evaluated]
  exact congrArg Prod.fst (past_eq profile tag step s inspect _ u pre found)

include safe in
private theorem untouched (j : ℕ) (u : World) (pre : Input)
    (found : first step (history step ((prefixLog prep q u).length + j) s u) =
      some (streamKey profile tag pre))
    (free : streamKey profile tag pre ∉ keys (prefixLog prep q u)) :
    CausalStreamExposure.firstRead (probe (V := V) profile tag)
      (replayAt profile tag prep q step s inspect j u).run = some (streamKey profile tag pre) := by
  have skip : CausalStreamExposure.seen ((prefixLog prep q u).map view) (streamKey profile tag pre) = false := by
    rw [exposure]
    exact Bool.eq_false_iff.mpr (fun h => free ((mem_keys _ _).mpr h))
  rw [evaluated]
  have h := fresh profile tag step s inspect safe _ u pre found
  rw [past_eq profile tag step s inspect _ u pre found] at h ⊢
  have append (l r x) : CausalStreamExposure.seen (l ++ r) x =
      (CausalStreamExposure.seen l x || CausalStreamExposure.seen r x) := by
    simp [CausalStreamExposure.seen]
  simpa only [CausalStreamExposure.firstRead,WhirRowReplay.probe,CausalSeedExposure.request,append,skip,
    Bool.false_or] using h

def failure (j : ℕ) : Set World := {u | ∃ pre z,
  first step (history step ((prefixLog prep q u).length + j) s u) = some (streamKey profile tag pre) ∧
  streamKey profile tag pre ∉ keys (prefixLog prep q u) ∧
  sampled profile tag pre (shared u) z ∧ test pre (inspect pre u).run.1 z}

include certified safe small in
theorem adaptive (i : ℕ) :
    law (failure profile tag prep q step s inspect test i) ≤ (E : ENNReal) / goldExt4Size := by
  let p := replayAt profile tag prep q step s inspect i
  have rp : Replayable p := valid profile tag prep q step s inspect certified i
  let _inst := histories_countable rp
  let e := failure profile tag prep q step s inspect test i
  let b := (E : ENNReal) / goldExt4Size
  have localBound (h : Histories p) : law (fiber p h ∩ e) ≤ law (fiber p h) * b := by
    rcases Set.eq_empty_or_nonempty (fiber p h ∩ e) with empty|⟨u,hu,pre,z,found,free,_⟩
    · rw [empty,measure_empty]
      exact bot_le
    change (p u).run = h.val at hu
    let a := (inspect pre u).run.1
    let event := test pre a
    have sub : fiber p h ∩ e ⊆ fiber p h ∩
        {x | ∃ f, (values f 1 (source profile tag pre) x).elim False (fun v => event (v 0))} := by
      rintro x ⟨hx,other,y,firstX,_,sampleX,bad⟩
      refine ⟨hx,?_⟩
      change (p x).run = h.val at hx
      have same := congrArg Prod.fst (hx.trans hu.symm)
      unfold p at same
      rw [result _ _ _ _ _ _ _ _ _ _ firstX,result _ _ _ _ _ _ _ _ _ _ found] at same
      obtain ⟨rfl,eq⟩ := Prod.mk.inj (Sum.inl.inj same)
      obtain ⟨f,hf⟩ := sampled_values sampleX
      refine ⟨f,?_⟩
      rw [hf]
      rw [eq] at bad
      exact bad
    refine (measure_mono sub).trans ?_
    unfold fiber
    rw [← hu,← cond_mul_eq_inter (ObservationReplay.fiber_measurable rp u),mul_comm]
    exact mul_le_mul_of_nonneg_left (scalar (probe profile tag) rp u (source profile tag pre)
      (untouched profile tag prep q step s inspect safe i u pre found free) event E (small _ _)) bot_le
  calc
    law e = law (⋃ h, fiber p h ∩ e) := by rw [← Set.iUnion_inter, fibers_cover, Set.univ_inter]
    _ ≤ ∑' h, law (fiber p h ∩ e) := measure_iUnion_le _
    _ ≤ ∑' h, law (fiber p h) * b := ENNReal.tsum_le_tsum localBound
    _ = b := by rw [ENNReal.tsum_mul_right, ← measure_iUnion (fibers_disjoint p)
                    (OracleHistoryCharge.fiber_measurable rp), fibers_cover, measure_univ, one_mul]

end
end FormalProof4FHE.HasteBoots.WhirHonestWindowExposure
