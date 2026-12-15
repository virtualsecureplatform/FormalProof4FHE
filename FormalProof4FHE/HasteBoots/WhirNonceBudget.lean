module
public import FormalProof4FHE.HasteBoots.WhirNonceGrouping

@[expose] public section
/-! Minimize the accepting-log upper bound by a finite search.
Between consecutive scores the total weight above threshold stays
constant, so one endpoint is always at least as good. -/
namespace FormalProof4FHE.HasteBoots.WhirNonceBudget
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case)
open WhirJointQueries (Seed)
open WhirPowRetries (cycle)
open WhirNonceSelector (step)
open WhirCompactSelection (charge)
open WhirForcedLifetime (uncertified)
open WhirNonceGrouping (choices probability mass cost)
open WhirPreludeCases (logs)
open scoped Classical
noncomputable section

section
variable {A : Type} (u : Finset A) (p m : A → ENNReal) (cap : ENNReal)

def curve (t : ENNReal) :=
  t * cap + ∑ x ∈ u, (p x - t) * m x

def knots := insert 0 (u.image p)

private theorem diff {a b x : ENNReal} (ab : a ≤ b) (bx : b ≤ x) :
    x - a = x - b + (b - a) := by
  by_cases inf : a = ⊤
  · simp [inf,top_unique (inf ▸ ab : ⊤ ≤ b)]
  apply (ENNReal.add_left_inj inf).mp
  rw [tsub_add_cancel_of_le (ab.trans bx),add_assoc,tsub_add_cancel_of_le ab,
    tsub_add_cancel_of_le bx]

private theorem segment (v : Finset A) (sub : v ⊆ u) {a b : ENNReal} (ab : a ≤ b)
    (high : ∀ x ∈ v, b ≤ p x) (low : ∀ x ∈ u, x ∉ v → p x ≤ a) :
    curve u p m cap a = a * cap + (∑ x ∈ u, (p x - b) * m x) +
      (b - a) * ∑ x ∈ v, m x := by
  have cut (t : ENNReal) (at' : a ≤ t) :
      ∑ x ∈ v, (p x - t) * m x = ∑ x ∈ u, (p x - t) * m x := by
    apply Finset.sum_subset sub
    intro x hx no
    rw [tsub_eq_zero_of_le ((low x hx no).trans at'),zero_mul]
  rw [curve,← cut a le_rfl,← cut b ab,add_assoc,Finset.mul_sum,← Finset.sum_add_distrib]
  exact congrArg (a * cap + ·) (Finset.sum_congr rfl fun x hx => by
    rw [diff ab (high x hx),add_mul])

theorem endpoint (t : ENNReal) :
    ∃ z ∈ knots u p, curve u p m cap z ≤ curve u p m cap t := by
  let v := u.filter fun x => t < p x
  have sub : v ⊆ u := Finset.filter_subset _ _
  have low (x) (hx : x ∈ u) (no : x ∉ v) : p x ≤ t :=
    le_of_not_gt fun lt => no (Finset.mem_filter.mpr ⟨hx,lt⟩)
  by_cases le : ∑ x ∈ v, m x ≤ cap
  · let below := (knots u p).filter (· ≤ t)
    have mem : below.Nonempty :=
      ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,zero_le⟩⟩
    let z := below.max' mem
    obtain ⟨hz,zt⟩ := Finset.mem_filter.mp (show z ∈ below from Finset.max'_mem _ _)
    have lo (x) (hx : x ∈ u) (no : x ∉ v) : p x ≤ z :=
      Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem p hx),low x hx no⟩)
    refine ⟨z,hz,?_⟩
    rw [segment u p m cap v sub zt (fun _ h => (Finset.mem_filter.mp h).2.le) lo]
    refine (add_le_add le_rfl (mul_le_mul_right le (t-z))).trans ?_
    rw [add_right_comm,← add_mul,add_tsub_cancel_of_le zt,curve]
  · have ne : v.Nonempty := by
      by_contra h
      simp [Finset.not_nonempty_iff_eq_empty.mp h] at le
    obtain ⟨y,hy,min⟩ := Finset.exists_min_image v p ne
    have ty : t ≤ p y := (Finset.mem_filter.mp hy).2.le
    refine ⟨p y,Finset.mem_insert_of_mem (Finset.mem_image_of_mem p (sub hy)),?_⟩
    rw [segment u p m cap v sub ty min low]
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right (le_of_not_ge le) (p y - t)))
    rw [add_right_comm,← add_mul,add_tsub_cancel_of_le ty,curve]

end

variable (b : ℕ) (s : Seed) (pick : ℕ → Case) (q : ℕ)

def candidates (c : Case) :=
  knots (logs (c.withMode true).verifier) (probability b s pick q c)

def best (c : Case) :=
  (candidates b s pick q c).inf' ⟨0,Finset.mem_insert_self _ _⟩ (cost b s pick q c)

def budget := ∑ c ∈ choices pick q, best b s pick q c

theorem optimal (c : Case) (t : ENNReal) :
    best b s pick q c ≤ cost b s pick q c t := by
  obtain ⟨z,h,le⟩ := endpoint (logs (c.withMode true).verifier)
    (probability b s pick q c) mass (charge c / (2 : ENNReal)^92) t
  exact (Finset.inf'_le (cost b s pick q c) h).trans le

theorem no_increase (t : Case → ENNReal) :
    budget b s pick q ≤ WhirNonceGrouping.budget b s pick q t :=
  Finset.sum_le_sum fun c _ => optimal b s pick q c (t c)

theorem bound : WhirNonceRisk.total b s pick q ≤ budget b s pick q := by
  rw [WhirNonceGrouping.group]
  apply Finset.sum_le_sum
  intro c _
  exact Finset.le_inf' _ _ fun t _ => WhirNonceGrouping.bound b s pick q c t

theorem risk (grind : b = 17 ∨ b = 18) (fit : q ≤ 2^64)
    (ok : budget b s pick q + WhirPowRetries.miss b ^ q ≤ 1 / 2^80) :
    law (uncertified (step b (cycle s) pick) (.inl 0)) ≤ 1 / 2^80 :=
  (WhirNonceRisk.interval b s pick grind fit).2.trans
    ((add_le_add (bound b s pick q) le_rfl).trans ok)

theorem cycle_risk (grind : b = 17 ∨ b = 18)
    (ok : budget b s pick (2^64) ≤ 1 / 2^80) :
    law (uncertified (step b (cycle s) pick) (.inl 0)) ≤ 1 / 2^80 := by
  rw [WhirNonceRisk.exact b s pick grind]
  exact (bound b s pick _).trans ok

theorem at_most_one (grind : b = 17 ∨ b = 18) (fit : q ≤ 2^64)
    (c : Case) (r : WhirLogSelection.Trace) :
    probability b s pick q c r ≤ 1 := by
  let u := WhirNonceGrouping.indices pick q c
  let f := fun i => WhirNonceRisk.win b s i ∩ WhirAuxFinish.cell r
  have dis : Set.PairwiseDisjoint (↑u : Set ℕ) f := by
    intro i _ j _ ne
    apply Set.disjoint_left.mpr
    rintro w ⟨⟨hi,a⟩,_⟩ ⟨⟨hj,d⟩,_⟩
    exact ne (le_antisymm (le_of_not_gt fun lt => a j lt hj) (le_of_not_gt fun lt => d i lt hi))
  have pos : law (WhirAuxFinish.cell r) ≠ 0 := by
    rw [WhirAuxFinish.cell,assignment_mass]
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by finiteness))
  rw [← ENNReal.mul_le_mul_iff_left pos (measure_ne_top _ _),one_mul,probability,Finset.sum_mul]
  have sub : (⋃ i ∈ u, f i) ⊆ WhirAuxFinish.cell r := by
    intro w h
    obtain ⟨_,_,_,m⟩ := Set.mem_iUnion₂.mp h
    exact m
  refine le_trans ?_ (measure_mono sub)
  rw [measure_biUnion_finset dis (fun i _ => (WhirNonceRisk.measurable b s i).inter
    (assignment_measurable _ _))]
  refine Finset.sum_le_sum fun i m => ?_
  have hi := (Finset.mem_range.mp (Finset.mem_filter.mp m).1).trans_le fit
  rw [← WhirNonceSparse.exact b s r grind hi,← WhirNoncePosterior.exact b s r hi]
  exact le_rfl

theorem charged (grind : b = 17 ∨ b = 18) (fit : q ≤ 2^64) (c : Case) :
    best b s pick q c ≤ charge c / (2 : ENNReal)^92 := by
  have zero : WhirNonceGrouping.excess b s pick q c 1 = 0 :=
    Finset.sum_eq_zero fun r _ => by rw [tsub_eq_zero_of_le (at_most_one b s pick q grind fit c r),
      zero_mul]
  simpa only [cost,zero,one_mul,add_zero] using optimal b s pick q c 1

theorem total_charge (grind : b = 17 ∨ b = 18) (fit : q ≤ 2^64) :
    budget b s pick q ≤ ∑ c ∈ choices pick q, charge c / (2 : ENNReal)^92 :=
  Finset.sum_le_sum fun c _ => charged b s pick q grind fit c

end
end FormalProof4FHE.HasteBoots.WhirNonceBudget
