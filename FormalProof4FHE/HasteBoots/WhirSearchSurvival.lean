module
public import FormalProof4FHE.HasteBoots.WhirAdaptiveInputs
public import FormalProof4FHE.HasteBoots.OraclePosterior

@[expose] public section
/-! Exact survival identity for adaptive selection among tests on
disjoint coordinates. A path may stop after seeing a successful test. -/
namespace FormalProof4FHE.HasteBoots.WhirSearchSurvival
open InputIndexedOracle NativeTranscript MeasureTheory
open OraclePosterior (override override_unseen old_independent_override)
open WhirLogSelection (Trace seen chosen record fixed)
open WhirPreludeCases (logs tape)
open WhirAuxFinish (cell)
open WhirSharedMachine (shared)
open OracleProgram (Program run)
open WhirAdaptiveSearch (Test charged relevant reachable success partition)
open scoped Classical
noncomputable section

def values (t : Test) : Set (t.coords → Byte) :=
  {f | ∀ i : t.coords, f i ∈ t.allowed i.val}

theorem preimage (t : Test) :
    (fun w : World => fun i : t.coords => w i) ⁻¹' values t = t.hit := by
  ext w
  exact ⟨fun h c m => h ⟨c,m⟩,fun h i => h i i.property⟩

theorem measurable (t : Test) : MeasurableSet t.hit := by
  rw [← preimage]
  have m : Measurable (fun w : World => fun i : t.coords => w i) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  exact m (Set.Finite.measurableSet (Set.toFinite _))

def reset (t : Test) := override t.coords (fun _ => 0)

theorem untouched (t u : Test) (dis : Disjoint t.coords u.coords) :
    reset t ⁻¹' u.hit = u.hit := by
  ext w
  have eq (i) (m : i ∈ u.coords) : reset t w i = w i :=
    override_unseen _ _ _ _ (Finset.disjoint_right.mp dis m)
  exact ⟨fun h i m => eq i m ▸ h i m,fun h i m => (eq i m).symm ▸ h i m⟩

theorem independent (t : Test) (e : Set World) (me : MeasurableSet e)
    (same : reset t ⁻¹' e = e) :
    law (t.hitᶜ ∩ e) = law t.hitᶜ * law e := by
  have h := (old_independent_override t.coords (fun _ => 0)).measure_inter_preimage_eq_mul
    (values t)ᶜ e (Set.Finite.measurableSet (Set.toFinite _)) me
  rw [Set.preimage_compl,preimage,show override t.coords (fun _ => 0) ⁻¹' e = e from same] at h
  exact h

variable {K A : Type} (test : K → Test)

def avoid (s : Finset K) : Set World := ⋂ k ∈ s, (test k).hitᶜ

theorem avoid_measurable (s : Finset K) : MeasurableSet (avoid test s) :=
  MeasurableSet.biInter (Finset.countable_toSet _) fun k _ => (measurable (test k)).compl

theorem stable (t : Test) (s : Finset K)
    (dis : ∀ k ∈ s, Disjoint t.coords (test k).coords) :
    reset t ⁻¹' avoid test s = avoid test s := by
  ext w
  simp only [avoid,Set.mem_preimage,Set.mem_iInter,Set.mem_compl_iff]
  exact forall_congr' fun k => forall_congr' fun m =>
    not_congr (Set.ext_iff.mp (untouched _ _ (dis k m)) w)

def Separate := ∀ i j, i ≠ j → Disjoint (test i).coords (test j).coords

theorem factor (sep : Separate test) (d : ENNReal) (miss : ∀ k, law (test k).hitᶜ = d)
    (s : Finset K) (e : Set World) (me : MeasurableSet e)
    (same : ∀ k ∈ s, reset (test k) ⁻¹' e = e) :
    law (avoid test s ∩ e) = d ^ s.card * law e := by
  induction s using Finset.induction_on with
  | empty => simp [avoid]
  | @insert k s hk ih =>
    have eq : avoid test (insert k s) = (test k).hitᶜ ∩ avoid test s := by
      ext w
      simp [avoid]
    have fix : reset (test k) ⁻¹' (avoid test s ∩ e) = avoid test s ∩ e := by
      rw [Set.preimage_inter,stable _ _ _ (fun j hj => sep k j (by rintro rfl; contradiction)),
        same k (Finset.mem_insert_self _ _)]
    rw [eq,Set.inter_assoc,independent _ _ ((avoid_measurable _ _).inter me) fix,
      miss,ih (fun j hj => same j (Finset.mem_insert_of_mem hj)),
      Finset.card_insert_of_notMem hk,pow_succ',mul_assoc]

variable (p : Program A) (targets : A → Finset K)

def lost (l : Trace) := avoid test (charged p targets test l) ∩ cell l

theorem split (sep : Separate test) (d : ENNReal) (miss : ∀ k, law (test k).hitᶜ = d)
    (l : Trace) :
    law (cell l ∩ avoid test (reachable p targets)) =
      d ^ (reachable p targets \ charged p targets test l).card * law (lost test p targets l) := by
  let s := charged p targets test l
  let u := reachable p targets
  have sub : s ⊆ u := Finset.filter_subset _ _
  have eq : cell l ∩ avoid test u = avoid test (u \ s) ∩ lost test p targets l := by
    have a : avoid test (u \ s) ∩ avoid test s = avoid test u := by
      conv_rhs => rw [← Finset.sdiff_union_of_subset sub]
      ext w
      simp [avoid,or_imp,forall_and]
      exact fun hs => ⟨fun h i m => by
        by_cases a : i ∈ s
        · exact hs i a
        exact h i m a,fun h i m _ => h i m⟩
    rw [lost,← Set.inter_assoc,a,Set.inter_comm]
  rw [eq]
  apply factor test sep d miss
  · exact (avoid_measurable _ _).inter (assignment_measurable _ _)
  intro k hk
  obtain ⟨m,nm⟩ := Finset.mem_sdiff.mp hk
  have dis : Disjoint (seen l) (test k).coords :=
    Classical.byContradiction fun nd => nm (Finset.mem_filter.mpr ⟨m,.inr nd⟩)
  have fix : reset (test k) ⁻¹' cell l = cell l := by
    rw [← WhirAdaptiveSearch.residual_hit]
    exact untouched _ _ dis.symm
  rw [lost,Set.preimage_inter,fix,stable _ _ _ (fun j hj =>
    sep k j (by rintro rfl; exact nm hj))]

/-- Weight a path on which all charged tests fail by the reciprocal
of the probability of that many fixed tests failing. -/
theorem identity (sep : Separate test) (d : ENNReal) (pos : d ≠ 0) (fin : d ≠ ⊤)
    (miss : ∀ k, law (test k).hitᶜ = d) :
    ∑ l ∈ logs (record p), law (lost test p targets l) /
      d ^ (charged p targets test l).card = 1 := by
  let u := reachable p targets
  have total : law (avoid test u) = d ^ u.card := by
    simpa using factor test sep d miss u Set.univ MeasurableSet.univ (by simp)
  apply (ENNReal.mul_right_inj (pow_ne_zero u.card pos) (ENNReal.pow_ne_top fin)).mp
  conv_rhs => rw [mul_one,← total,partition p]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [split test p targets sep d miss]
  have sub : charged p targets test l ⊆ u := Finset.filter_subset _ _
  rw [← Finset.card_sdiff_add_card_eq_card sub,pow_add,mul_assoc,
    ENNReal.mul_div_cancel (pow_ne_zero _ pos) (ENNReal.pow_ne_top fin)]

theorem lower (sep : Separate test) (d : ENNReal) (pos : d ≠ 0) (le : d ≤ 1)
    (miss : ∀ k, law (test k).hitᶜ = d)
    (q : ℕ) (cap : ∀ l ∈ logs (record p), (charged p targets test l).card ≤ q) :
    d^q ≤ ∑ l ∈ logs (record p), law (lost test p targets l) := by
  have fin := ne_top_of_le_ne_top ENNReal.one_ne_top le
  conv_lhs => rw [← mul_one (d^q),← identity test p targets sep d pos fin miss,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l hl
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one zero_le le (cap l hl)) zero_le).trans ?_
  rw [ENNReal.mul_div_cancel (pow_ne_zero _ pos) (ENNReal.pow_ne_top fin)]

theorem bound (sep : Separate test) (d : ENNReal) (pos : d ≠ 0) (le : d ≤ 1)
    (miss : ∀ k, law (test k).hitᶜ = d)
    (q : ℕ) (cap : ∀ l ∈ logs (record p), (charged p targets test l).card ≤ q) :
    law (success p targets test) ≤ 1 - d^q := by
  have m (l) : MeasurableSet (lost test p targets l) :=
    (avoid_measurable _ _).inter (assignment_measurable _ _)
  have dis : Set.PairwiseDisjoint ↑(logs (record p)) (lost test p targets) := by
    intro l hl j hj ne
    refine Set.disjoint_left.mpr fun w a b => ne ?_
    have a' := a.2
    have b' := b.2
    rw [WhirAuxFinish.cell_eq _ _ hl] at a'
    rw [WhirAuxFinish.cell_eq _ _ hj] at b'
    exact Eq.trans (Eq.symm a') b'
  have sub : success p targets test ⊆ (⋃ l ∈ logs (record p), lost test p targets l)ᶜ := by
    rintro w ⟨k,mk,hit⟩ h
    obtain ⟨l,hl,none,hw⟩ := Set.mem_iUnion₂.mp h
    rw [fixed p l hl w hw] at mk
    have ch : k ∈ charged p targets test l :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨l,hl,mk⟩,.inl mk⟩
    exact (Set.mem_iInter₂.mp none k ch) hit
  refine (measure_mono sub).trans ?_
  have unionMeas : MeasurableSet (⋃ l ∈ logs (record p), lost test p targets l) :=
    MeasurableSet.biUnion (Finset.countable_toSet _) (fun l _ => m l)
  rw [prob_compl_eq_one_sub unionMeas,
    measure_biUnion_finset dis (fun l _ => m l)]
  exact tsub_le_tsub_left (lower test p targets sep d pos le miss q cap) _

def trials (l : Trace) := (charged p targets test l).card

def maximum := (logs (record p)).sup (trials test p targets)

def average := ∑ l ∈ logs (record p), law (cell l) * trials test p targets l

theorem expected (r : ENNReal) (rate : ∀ k, law (test k).hit ≤ r) :
    law (success p targets test) ≤ average test p targets * r := by
  refine (WhirAdaptiveSearch.risk p targets test).trans ?_
  rw [average,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro l _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le
  refine (Finset.sum_le_sum (s := charged p targets test l) (fun k _ => rate k)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact le_rfl

theorem automatic (sep : Separate test) (r : ENNReal) (small : r < 1)
    (rate : ∀ k, law (test k).hit = r) :
    law (success p targets test) ≤ min (average test p targets * r)
      (1 - (1 - r) ^ maximum test p targets) := by
  refine le_min (expected _ _ _ r (fun k => (rate k).le)) ?_
  apply bound test p targets sep _ (ne_of_gt (tsub_pos_of_lt small)) tsub_le_self
  · intro k
    rw [prob_compl_eq_one_sub (measurable _),rate]
  · exact fun l hl => Finset.le_sup (f := trials test p targets) hl

end
end FormalProof4FHE.HasteBoots.WhirSearchSurvival
