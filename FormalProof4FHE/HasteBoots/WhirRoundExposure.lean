module
public import FormalProof4FHE.HasteBoots.WhirRoundGuarantee
public import FormalProof4FHE.HasteBoots.WhirStoppedCache

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundExposure
open InputIndexedOracle NativeTranscript MeasureTheory ProbabilityTheory
open OracleMachine ObservationReplay OracleHistoryCharge OracleSpec OracleComp
open WhirSharedMachine (history seen view first exposure)
open WhirMerkleCache (cache past stable keys reveal mem_keys replay)
open WhirMultiProof (Cache)
open WhirStoppedCache (before frozenCache)
open NativeIndexRequest (typedDraws)
open scoped Classical
noncomputable section

variable {S A : Type} (step : S → Command S A) (start : S)

theorem free (j : ℕ) (u : World) (x : Input) (hx : seen step x j start u = false) :
    CausalStreamExposure.seen (past step start j u).run.2 x = false := by
  change CausalStreamExposure.seen ((history step j start u).2.map view ++
    (keys (history step j start u).2).map (reveal u)) x = false
  rw [show ∀ l r x, CausalStreamExposure.seen (l ++ r) x =
      (CausalStreamExposure.seen l x || CausalStreamExposure.seen r x) by
        intros; simp [CausalStreamExposure.seen],exposure]
  change (seen step x j start u || _) = false
  rw [hx,Bool.false_or]
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨o,ho,yes⟩ := List.any_eq_true.mp hit
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ho
  simp [CausalStreamExposure.touches,reveal,bytes] at yes
  subst y
  exact Bool.eq_false_iff.mp hx ((mem_keys _ _).mp hy)

def indices (b t : ℕ) (x : Input) (w : World) :=
  (NativeIndexRequest.ordered (2^b) t (bytes w x 0 (t*8))).mergeSort.dedup

theorem positions (b t : ℕ) (s : WhirJointQueries.Seed) (n : WhirJointQueries.Nonce) (w : World) :
    indices b t (WhirJointQueries.queryInput s n t) w =
      (WhirJointQueries.positions s n b t w).mergeSort.dedup := rfl

theorem conditional (j b t : ℕ) (fits : b ≤ 64) (u : World) (x : Input)
    (hx : seen step x j start u = false) (g : Finset (Fin (2^b))) :
    (law[|{v | (past step start j v).run = (past step start j u).run}])
      {w | ∀ i, typedDraws b t (block w x 0 (t*8)) i ∈ g} =
      ((g.card : ENNReal) / 2^b)^t := by
  let μ := law[|{v | (past step start j v).run = (past step start j u).run}]
  have response : μ.map (fun w => block w x 0 (t*8)) = uniformOn Set.univ := by
    unfold μ
    rw [fiber_eq_assignment (replay step start j) u]
    exact CachedOracleResponse.fresh_response _ _ (CachedOracleResponse.shakeCoordinates x 0 (t*8))
      (CachedOracleResponse.shake_distinct x 0 (t*8)) (by
        simpa [CachedOracleResponse.shakeCoordinates] using fun p : Fin (t*8) =>
          CausalStreamExposure.unseen_coordinates _ x (free step start j u x hx) p.val)
  let event := fun raw => ∀ i, typedDraws b t raw i ∈ g
  let selected := Finset.univ.filter event
  have eq : (selected : Set (Fin (t*8) → Byte)) = {a | event a} := by ext; simp [selected]
  rw [← WhirGroundAgreement.all_draws b t g,← NativeAtomicIndexLaw.uniform_draws b t fits]
  change μ ((fun w => block w x 0 (t*8)) ⁻¹' {a | event a}) = _
  rw [← eq,← Measure.map_apply (block_measurable _ _ _) selected.measurableSet,
    response,← Finset.coe_univ,uniformOn_apply_finset,Finset.univ_inter,
    SampleableType.prEvent_uniformSample,Finset.card_univ]

theorem sampled (b t : ℕ) (x : Input) (w : World) (g : Finset (Fin (2^b)))
    (h : ∀ k ∈ indices b t x w, k ∈ g.image Fin.val) :
    ∀ i, typedDraws b t (block w x 0 (t*8)) i ∈ g := by
  change ∀ k ∈ (NativeIndexRequest.ordered (2^b) t (List.ofFn (block w x 0 (t*8)))).mergeSort.dedup,
    k ∈ g.image Fin.val at h
  rw [WhirJointQueries.unique_iff,NativeIndexRequest.ordered_ofFn] at h
  intro i
  have m := h _ (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩)
  obtain ⟨k,hk,e⟩ := Finset.mem_image.mp m
  exact (Fin.ext e : k = typedDraws b t (block w x 0 (t*8)) i) ▸ hk

abbrev Pick (S A B : Type) := ((S ⊕ A) × List Observation) → Cache → B

def pick {B : Type} (j : ℕ) (f : Pick S A B) (w : World) :=
  f (history step j start w) (cache step start j w)

theorem fixed {B : Type} (j : ℕ) (f : Pick S A B) (u v : World)
    (h : (past step start j v).run = (past step start j u).run) :
    pick step start j f v = pick step start j f u := by
  obtain ⟨hh,hc⟩ := stable step start le_rfl u v h
  rw [pick,pick,hh,hc]

variable (j b t : ℕ) (key : Pick S A Input) (good : Pick S A (Finset (Fin (2^b))))

def rare (r : ENNReal) := {w : World |
  let x := pick step start j key w
  let g := pick step start j good w
  seen step x j start w = false ∧ ((g.card : ENNReal) / 2^b)^t ≤ r ∧
    ∀ k ∈ indices b t x w, k ∈ g.image Fin.val}

theorem charge (fits : b ≤ 64) (r : ENNReal) :
    law (rare step start j b t key good r) ≤ r := by
  let P := past step start j
  have rp : Replayable P := replay step start j
  let _inst := histories_countable rp
  let e := rare step start j b t key good r
  have localBound (h : Histories P) : law (fiber P h ∩ e) ≤ law (fiber P h) * r := by
    by_cases hex : (fiber P h ∩ e).Nonempty
    · obtain ⟨u,hu,hx,small,_⟩ := hex
      let x := pick step start j key u
      let g := pick step start j good u
      have he : fiber P h = {v | (P v).run = (P u).run} := by
        change (P u).run = h.val at hu
        rw [hu]
        rfl
      refine (measure_mono (t := fiber P h ∩
        {w | ∀ i, typedDraws b t (block w x 0 (t*8)) i ∈ g}) ?_).trans ?_
      · rintro v ⟨hv,_,_,hit⟩
        refine ⟨hv,?_⟩
        rw [he] at hv
        rw [fixed step start j key u v hv,fixed step start j good u v hv] at hit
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
end FormalProof4FHE.HasteBoots.WhirRoundExposure
