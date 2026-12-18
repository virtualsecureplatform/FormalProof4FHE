module
public import FormalProof4FHE.HasteBoots.WhirPooledTrial
public import FormalProof4FHE.HasteBoots.WhirGamma
public import FormalProof4FHE.HasteBoots.WhirHonestWorkSurvival

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledVolume
open InputIndexedOracle NativeTranscript OracleMachine WhirJointQueries WhirGoldFour
open WhirSharedMachine WhirParameters OracleHistoryCharge ObservationReplay WhirRowSearch
open NativeRootMessage (Digest)
open NativeFields (goldilocksModulus)
open MeasureTheory ProbabilityTheory Finset TranscriptFrame
open scoped Classical
noncomputable section

open WhirRowReplay
open WhirPooledTrial (active)

variable {S A : Type} (step : S → Command S A) (s : S)

def volume (q : ℕ) := ∑ i : Fin q, law (active step s i)

theorem visible (i : ℕ) : MeasurableSet (active step s i) := by
  apply WhirHonestWorkSurvival.measurable step s i
  intro u v eq
  unfold active
  simp only [Set.mem_ofPred_eq,(WhirMerkleCache.stable step s le_rfl u v eq).1]

section
variable (profile : Digest) (tag : Input)
variable {V : Type} (inspect : Input → World → Execution V)
    (certified : ∀ pre, Replayable (inspect pre))
    (safe : ∀ pre u, CausalStreamExposure.seen (inspect pre u).run.2 (streamKey profile tag pre) = false)
    (test : Input → V → K → Prop) (E : ℕ)
    (small : ∀ pre v, (univ.filter (test pre v)).card ≤ E)

include certified safe small in
theorem adaptive (i : ℕ) :
    law (failure profile tag step s inspect test i) ≤ law (active step s i) * ((E : ENNReal) / goldExt4Size) := by
  let p := past profile tag step s inspect i
  have rp : Replayable p := past_replay profile tag step s inspect certified i
  let _inst := histories_countable rp
  let e := failure profile tag step s inspect test i
  let b := (E : ENNReal) / goldExt4Size
  have localBound (h : Histories p) : law (fiber p h ∩ e) ≤ law (fiber p h ∩ active step s i) * b := by
    rcases Set.eq_empty_or_nonempty (fiber p h ∩ e) with empty|⟨u,hu,pre,z,found,_⟩
    · rw [empty,measure_empty]
      exact bot_le
    change (p u).run = h.val at hu
    have live : fiber p h ⊆ active step s i := by
      intro v hv
      have truth := rp.truthful v
      change (p v).run = h.val at hv
      rw [hv,← hu] at truth
      unfold p at truth
      rw [past_eq _ _ _ _ _ _ _ _ found] at truth
      have same := WhirMerkleCache.history_eq step s i u v
        ((agrees_append _ _ _).mp truth).1
      intro missing
      unfold first at found
      change CausalSeedExposure.request step (history step i s v).1 = none at missing
      rw [same] at missing
      rw [missing] at found
      contradiction
    rw [Set.inter_eq_left.mpr live]
    let a := (inspect pre u).run.1
    let event := test pre a
    have sub : fiber p h ∩ e ⊆ fiber p h ∩
        {x | ∃ f, (values f 1 (source profile tag pre) x).elim False (fun v => event (v 0))} := by
      rintro x ⟨hx,other,y,firstX,sampleX,bad⟩
      refine ⟨hx,?_⟩
      change (p x).run = h.val at hx
      have same := congrArg Prod.fst (hx.trans hu.symm)
      unfold p at same
      rw [past_eq _ _ _ _ _ _ _ _ firstX,past_eq _ _ _ _ _ _ _ _ found] at same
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
      (fresh profile tag step s inspect safe i u pre found) event E (small _ _)) bot_le
  calc
    law e = law (⋃ h, fiber p h ∩ e) := by rw [← Set.iUnion_inter, fibers_cover, Set.univ_inter]
    _ ≤ ∑' h, law (fiber p h ∩ e) := measure_iUnion_le _
    _ ≤ ∑' h, law (fiber p h ∩ active step s i) * b := ENNReal.tsum_le_tsum localBound
    _ = law (active step s i) * b := by
      have disj : Pairwise (fun h j => Disjoint (fiber p h ∩ active step s i) (fiber p j ∩ active step s i)) :=
        fun _ _ ne => (fibers_disjoint p ne).mono Set.inter_subset_left Set.inter_subset_left
      rw [ENNReal.tsum_mul_right,← measure_iUnion disj
        (fun h => (OracleHistoryCharge.fiber_measurable rp h).inter (visible step s i)),
        ← Set.iUnion_inter,fibers_cover,Set.univ_inter]

end

open WhirGamma (observed)
variable {S R V : Type} (step : S → OracleMachine.Command S R) (start : S)
    (profile : Digest) (q : ℕ)

def observed (tag pre : Input) (u : World) (z : K) :=
  seen step (streamKey profile tag pre) q start u = true ∧ sampled profile tag pre (shared u) z

/-- Charge the first observation even when the required side information
is recovered only in the limit of increasing replay budgets. -/
theorem trials (tag : Input) (inspect : ℕ → Input → World → Execution V)
    (certified : ∀ f pre, Replayable (inspect f pre))
    (safe : ∀ f pre u, CausalStreamExposure.seen (inspect f pre u).run.2 (streamKey profile tag pre) = false)
    (test : Input → V → K → Prop) (E : ℕ)
    (small : ∀ pre v, (univ.filter (test pre v)).card ≤ E) :
    ∃ exc : Set World, law exc ≤ volume step start q * ((E : ENNReal) / goldExt4Size) ∧
      ∀ u ∉ exc, ∀ pre z, observed step start profile q tag pre u z →
        ∀ v, (∃ n, ∀ f ≥ n, (inspect f pre u).run.1 = v) → ¬ test pre v z := by
  let hit := fun f (i : Fin q) => failure profile tag step start (inspect f) test i
  let all := fun n : ℕ => {u | ∀ f ≥ n, u ∈ ⋃ i, hit f i}
  have mono : Monotone all := fun _ _ h _ hu f hf => hu f (h.trans hf)
  refine ⟨⋃ n, all n,?_,?_⟩
  · rw [mono.measure_iUnion]
    apply iSup_le
    intro n
    refine (measure_mono (show all n ⊆ ⋃ i, hit n i from fun _ h => h n le_rfl)).trans
      ((measure_iUnion_fintype_le law (hit n)).trans ?_)
    rw [volume,Finset.sum_mul]
    exact Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      adaptive step start profile tag (inspect n) (certified n) (safe n) test E small i
  · rintro u outside pre z ⟨key,sample⟩ v ⟨n,stable⟩ bad
    obtain ⟨i,hi⟩ := first_observation step _ q start u key
    apply outside
    exact Set.mem_iUnion.mpr ⟨n,fun f hf => Set.mem_iUnion.mpr
      ⟨i,pre,z,hi,sample,by rw [stable f hf]; exact bad⟩⟩


end
end FormalProof4FHE.HasteBoots.WhirPooledVolume
