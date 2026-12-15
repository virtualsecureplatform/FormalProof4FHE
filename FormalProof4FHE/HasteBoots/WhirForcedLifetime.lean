module
public import FormalProof4FHE.HasteBoots.WhirForcedSelection

@[expose] public section
/-! A per-tape identity and adaptive case budget for full oracle replies.
The selector itself need not compute the replays, or terminate. -/
namespace FormalProof4FHE.HasteBoots.WhirForcedLifetime
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Trace Case)
open WhirForcedSelection (live live_iff cost)
open WhirLifetimeSearch (prefixAt nominate output eventual exposure)
open WhirAdaptiveSearch (residualTest residual_hit)
open WhirSelectionBias (force)
open WhirAuxFinish (cell)
open WhirCompactSelection (charge event)
open OracleMachine (Command)
open scoped Classical
noncomputable section

variable {S A : Type} (step : S → Command S A) (start : S) (targets : A → Finset Trace)

def active (q : ℕ) (w : World) :=
  live (prefixAt step start q) (nominate targets) w

theorem active_iff (q : ℕ) (w : World) (r : Trace) :
    r ∈ active step start targets q w ↔
      ∃ a, output step start q (force r w) = .inr a ∧ r ∈ targets a := by
  rw [active,live_iff]
  change r ∈ nominate targets (output step start q (force r w)) ↔ _
  cases output step start q (force r w) <;> simp [nominate]

theorem increasing (w : World) : Monotone (fun q => active step start targets q w) := by
  intro i j le r hr
  obtain ⟨a,h,m⟩ := (active_iff _ _ _ _ _ _).mp hr
  exact (active_iff _ _ _ _ _ _).mpr ⟨a,WhirLifetimeSearch.persists step start le _ h,m⟩

def price (w : World) :=
  ⨆ q, cost (prefixAt step start q) (nominate targets) w

theorem sharper (w : World) :
    price step start targets w ≤ exposure step start targets residualTest w := by
  apply iSup_mono
  intro q
  simp only [residual_hit]
  exact Finset.sum_le_sum_of_subset (WhirForcedSelection.subset _ _ w)

theorem exact_risk (unique : WhirForcedSelection.Unique targets) :
    law (eventual step start targets residualTest) =
      ∫⁻ w, price step start targets w ∂law := by
  have uniq : WhirForcedSelection.Unique (nominate (S := S) targets) := by
    intro a
    cases a with
    | inl => simp [nominate]
    | inr a => exact unique a
  have mono : Monotone (fun q => cost (prefixAt step start q) (nominate targets)) := by
    intro i j le w
    exact Finset.sum_le_sum_of_subset (increasing step start targets w le)
  rw [WhirLifetimeSearch.lifetime,
    show price step start targets = fun w =>
      ⨆ q, cost (prefixAt step start q) (nominate targets) w from rfl,
    lintegral_iSup (fun q => WhirForcedSelection.cost_measurable _ _) mono]
  exact iSup_congr fun q => WhirForcedSelection.exact_mass _ _ uniq

section
variable (choose : S → Command S Case) (init : S)

def joint (c : Case) := (c.withMode true).residual

def missed : Set World :=
  {w | ∃ q c, output choose init q w = .inr c ∧ w ∈ event c}

def uncertified : Set World :=
  {w | ∃ q c, output choose init q w = .inr c ∧ ∃ b, ¬ (c.withMode b).Certified w}

theorem failure : uncertified choose init ⊆ missed choose init := by
  rintro w ⟨q,c,out,b,no⟩
  refine ⟨q,c,out,WhirCompactSelection.both c b ?_⟩
  by_contra good
  exact no (Case.valid _ _ good)

theorem exact_joint :
    law (missed choose init) = ∫⁻ w, price choose init joint w ∂law := by
  have eq : missed choose init = eventual choose init joint residualTest := by
    ext w
    rw [WhirLifetimeSearch.eventual_iff]
    simp only [missed,Set.mem_ofPred_eq,event,joint,residual_hit,WhirSelectionBias.covered_iff]
  rw [eq]
  exact exact_risk _ _ _ (fun c => WhirForcedSelection.residual_unique (c.withMode true))

/-- The cover can depend on the entire background tape and on the
prefix length. Only logs still nominated on replay require coverage. -/
theorem covered (q : ℕ) (w : World) (pool : Finset Case)
    (ok : ∀ r ∈ active choose init joint q w, ∃ c ∈ pool, r ∈ joint c) :
    cost (prefixAt choose init q) (nominate joint) w ≤
      ((∑ c ∈ pool, charge c : ℕ) : ENNReal) / 2^92 := by
  have sub : active choose init joint q w ⊆ pool.biUnion joint :=
    fun r hr => Finset.mem_biUnion.mpr (ok r hr)
  refine (Finset.sum_le_sum_of_subset sub).trans ?_
  have double : ∑ r ∈ pool.biUnion joint, law (cell r) ≤
      ∑ c ∈ pool, ∑ r ∈ joint c, law (cell r) := by
    let u := pool.biUnion joint
    have eq (c : Case) (hc : c ∈ pool) :
        ∑ r ∈ joint c, law (cell r) = ∑ r ∈ u, if r ∈ joint c then law (cell r) else 0 := by
      rw [← Finset.sum_filter]
      have same : u.filter (· ∈ joint c) = joint c := by
        ext r
        exact Finset.mem_filter.trans (and_iff_right_of_imp fun m =>
          Finset.mem_biUnion.mpr ⟨c,hc,m⟩)
      rw [same]
    rw [Finset.sum_congr rfl eq,Finset.sum_comm]
    refine Finset.sum_le_sum fun r hr => ?_
    obtain ⟨c,hc,m⟩ := Finset.mem_biUnion.mp hr
    simpa only [ite_eq_left m] using Finset.single_le_sum
      (f := fun d => if r ∈ joint d then law (cell r) else 0) (fun _ _ => zero_le) hc
  refine double.trans ?_
  simp only [Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [joint,← Case.mass]
  exact WhirCompactSelection.one c

/-- Any per-tape budget can upper bound the replay price. It is sufficient
to cover each finite prefix, without choosing a single lifetime pool. -/
theorem expected (units : World → ENNReal)
    (cover : ∀ᵐ w ∂law, ∀ q, ∃ pool : Finset Case,
      (∀ r ∈ active choose init joint q w, ∃ c ∈ pool, r ∈ joint c) ∧
      ((∑ c ∈ pool, charge c : ℕ) : ENNReal) ≤ units w) :
    law (missed choose init) ≤ (∫⁻ w, units w ∂law) / 2^92 := by
  rw [exact_joint,div_eq_mul_inv,← lintegral_mul_const' _ _ (by finiteness)]
  apply lintegral_mono_ae
  filter_upwards [cover] with w hw
  refine iSup_le fun q => ?_
  obtain ⟨pool,ok,le⟩ := hw q
  exact (covered choose init q w pool ok).trans (ENNReal.div_le_div_right le _)

theorem guarded
    (cover : ∀ᵐ w ∂law, ∀ q, ∃ pool : Finset Case,
      (∀ r ∈ active choose init joint q w, ∃ c ∈ pool, r ∈ joint c) ∧
      WhirCompactSelection.fits pool) :
    law (uncertified choose init) ≤ 1 / 2^80 := by
  refine (measure_mono (failure choose init)).trans
    ((expected choose init (fun _ => 4096) ?_).trans ?_)
  · filter_upwards [cover] with w hw
    intro q
    obtain ⟨pool,ok,le⟩ := hw q
    exact ⟨pool,ok,by exact_mod_cast (show (∑ c ∈ pool, charge c) ≤ 4096 from le)⟩
  · rw [lintegral_const,measure_univ,mul_one,
      ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num

end

end
end FormalProof4FHE.HasteBoots.WhirForcedLifetime
