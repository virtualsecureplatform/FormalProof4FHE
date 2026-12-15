module
public import FormalProof4FHE.HasteBoots.WhirSelectorView

@[expose] public section
/-! Average over the selector paths visible after a coordinate-wise
mapping. Verification always uses the original shared oracle. -/
namespace FormalProof4FHE.HasteBoots.WhirSelectionProfile
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirLogSelection (Trace Case seen record fixed chosen)
open WhirSelectionBits (Options box weight box_mass split_mass)
open WhirPreludeCases (logs tape)
open WhirAuxFinish (cell cell_eq)
open WhirSharedMachine (shared)
open OracleProgram (Program run)
open scoped Classical
noncomputable section

abbrev View := Coordinate → Byte → Byte

variable (pick : Program Case) (f : View)

def oracle (w : World) : World := fun c => f c (w c)
def branch (l : Trace) := oracle f ⁻¹' cell l
def failure : Set World := {w | w ∈ (run pick (shared (oracle f w))).run.1.missed}

theorem identity : failure pick (fun _ => id) = WhirLogSelection.failure pick := rfl

theorem low (width : Coordinate → ℕ) :
    failure pick (fun c => WhirSelectorView.low (width c)) =
      WhirLogSelection.failure (WhirSelectorView.restrict width pick) := by
  ext w
  change _ ↔ w ∈ (run (WhirSelectorView.restrict width pick) (shared w)).run.1.missed
  rw [WhirSelectorView.result]
  rfl

def fiber (l : Trace) : Options := fun c =>
  Finset.univ.filter fun b => f c b = tape l c

theorem branch_eq (l : Trace) : branch f l = box (seen l) (fiber f l) := by
  ext w
  change (∀ c ∈ seen l, f c (w c) = tape l c) ↔ ∀ c ∈ seen l, w c ∈ fiber f l c
  simp [fiber]

theorem measurable (l : Trace) : MeasurableSet (branch f l) := by
  have eq : branch f l = ⋂ c ∈ seen l, (fun w : World => w c) ⁻¹' (fiber f l c : Set Byte) := by
    rw [branch_eq]
    ext w
    simp [box]
  rw [eq]
  exact MeasurableSet.biInter (Finset.countable_toSet _) fun c _ =>
    (measurable_pi_apply c) (fiber f l c).measurableSet

theorem probability (l : Trace) : law (branch f l) = weight (seen l) (fiber f l) := by
  rw [branch_eq,box_mass]

theorem cover (w : World) : ∃ l ∈ logs (record pick), w ∈ branch f l := by
  have h : (run (record pick) (shared (oracle f w))).run.1 =
      some (run pick (shared (oracle f w))).run.1 := by rw [WhirLogSelection.recorded]
  have m := WhirPreludeCases.success (p := record pick) (w := oracle f w) h
  refine ⟨_,m,?_⟩
  rw [branch,cell_eq _ _ m]
  exact rfl

theorem disjoint : Set.PairwiseDisjoint ↑(logs (record pick)) (branch f) := by
  intro l hl j hj ne
  refine Set.disjoint_left.mpr fun w a b => ne ?_
  change oracle f w ∈ cell l at a
  change oracle f w ∈ cell j at b
  rw [cell_eq (record pick) _ hl] at a
  rw [cell_eq (record pick) _ hj] at b
  exact Eq.trans (Eq.symm a) b

theorem partition (μ : Measure World) (event : Set World) :
    μ event = ∑ l ∈ logs (record pick), μ (branch f l ∩ event) := by
  have eq : Set.univ = ⋃ l ∈ logs (record pick), branch f l := by
    ext w
    obtain ⟨l,m,h⟩ := cover pick f w
    exact iff_of_true (Set.mem_univ _) (Set.mem_iUnion₂.mpr ⟨l,m,h⟩)
  have mass := measure_biUnion_finset (μ := μ.restrict event) (disjoint pick f)
    (fun l _ => measurable f l)
  rw [← eq,Measure.restrict_apply_univ] at mass
  exact mass.trans (Finset.sum_congr rfl fun l _ => Measure.restrict_apply (measurable f l))

theorem local_mass (μ : Measure World) (l : Trace) (hl : l ∈ logs (record pick)) :
    μ (branch f l ∩ failure pick f) =
      ∑ r ∈ (chosen pick l).residual, μ (cell r ∩ branch f l) := by
  have eq : branch f l ∩ failure pick f = (chosen pick l).missed ∩ branch f l := by
    ext w
    rw [Set.mem_inter_iff,Set.mem_inter_iff,and_comm]
    exact and_congr_left fun hw => by
      change w ∈ (run pick (shared (oracle f w))).run.1.missed ↔ _
      rw [fixed pick l hl (oracle f w) hw]
  rw [eq,← Measure.restrict_apply' (measurable f l),WhirLogSelection.Case.mass]
  exact Finset.sum_congr rfl fun _ _ => Measure.restrict_apply' (measurable f l)

/-- A forced verification byte must give the selector's recorded
answer after applying the view. -/
def compatible (l r : Trace) :=
  ∀ c ∈ seen l ∩ seen r, tape r c ∈ fiber f l c

theorem incompatible (l r : Trace) (no : ¬ compatible f l r) : cell r ∩ branch f l = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨w,a,b⟩
  rw [branch_eq] at b
  apply no
  intro c hc
  obtain ⟨i,j⟩ := Finset.mem_inter.mp hc
  rw [← a c j]
  exact b c i

theorem joint (l r : Trace) :
    law (cell r ∩ branch f l) =
      if compatible f l r then law (cell r) * weight (seen l \ seen r) (fiber f l) else 0 := by
  rw [branch_eq]
  split
  next h =>
    have eq : cell r ∩ box (seen l) (fiber f l) =
        cell r ∩ box (seen l \ seen r) (fiber f l) := by
      ext w
      constructor
      · exact fun ⟨a,b⟩ => ⟨a,fun c hc => b c (Finset.mem_sdiff.mp hc).1⟩
      · rintro ⟨a,b⟩
        refine ⟨a,fun c hc => ?_⟩
        by_cases old : c ∈ seen r
        · rw [a c old]
          exact h c (Finset.mem_inter.mpr ⟨hc,old⟩)
        exact b c (Finset.mem_sdiff.mpr ⟨hc,old⟩)
    rw [eq]
    exact split_mass _ _ _ _ Finset.sdiff_disjoint.symm
  next h =>
    rw [← branch_eq,incompatible f l r h,measure_empty]

/-- Largest probability of following this selector path once a
compatible failed log has fixed every shared byte. -/
def remaining (l : Trace) :=
  ((chosen pick l).residual.filter (compatible f l)).sup
    fun r => weight (seen l \ seen r) (fiber f l)

theorem remaining_le (l : Trace) (b : ENNReal)
    (ok : ∀ r ∈ (chosen pick l).residual, compatible f l r →
      weight (seen l \ seen r) (fiber f l) ≤ b) :
    remaining pick f l ≤ b := by
  apply Finset.sup_le
  intro r m
  exact ok r (Finset.mem_filter.mp m).1 (Finset.mem_filter.mp m).2

theorem local_bound (l : Trace) (hl : l ∈ logs (record pick)) :
    law (branch f l ∩ failure pick f) ≤
      min (law (branch f l)) (remaining pick f l * (1 / 2^80)) := by
  apply le_min (measure_mono Set.inter_subset_left)
  rw [local_mass pick f law l hl]
  refine le_trans ?_ (mul_le_mul_right (chosen pick l).risk _)
  rw [WhirLogSelection.Case.mass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r m
  rw [joint]
  split
  next h =>
    rw [mul_comm]
    exact mul_le_mul_left (Finset.le_sup (f := fun t => weight (seen l \ seen t) (fiber f l))
      (Finset.mem_filter.mpr ⟨m,h⟩)) _
  · exact bot_le

/-- Every selector has a bound, including selectors with no a priori
limit on their disclosure. Each term is capped by its own path mass. -/
theorem risk :
    law (failure pick f) ≤ ∑ l ∈ logs (record pick),
      min (law (branch f l)) (remaining pick f l * (1 / 2^80)) := by
  rw [partition pick f law]
  exact Finset.sum_le_sum (local_bound pick f)

/-- The comparison measure only enters through compatible failed
pairs. The multiplier can be chosen separately for each path. -/
def excess (μ : Measure World) (l : Trace) (ρ : ENNReal) :=
  ∑ r ∈ (chosen pick l).residual.filter (compatible f l),
    (μ (cell r ∩ branch f l) - ρ * law (cell r ∩ branch f l))

theorem transfer (μ : Measure World) (ρ : Trace → ENNReal) :
    μ (failure pick f) ≤ ∑ l ∈ logs (record pick),
      min (μ (branch f l))
        (ρ l * (remaining pick f l * (1 / 2^80)) + excess pick f μ l (ρ l)) := by
  rw [partition pick f μ]
  apply Finset.sum_le_sum
  intro l hl
  apply le_min (measure_mono Set.inter_subset_left)
  have cap := (local_bound pick f l hl).trans (min_le_right _ _)
  refine le_trans ?_ (add_le_add_left (mul_le_mul_right cap (ρ l)) _)
  rw [local_mass pick f μ l hl,local_mass pick f law l hl,Finset.mul_sum,excess,
    Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  split
  next => rw [add_comm]; exact le_tsub_add
  next no =>
    rw [incompatible f l r no,measure_empty]
    exact bot_le

/-- A factor is needed only for compatible failed logs. -/
def Fits (l : Trace) (factor : ENNReal) :=
  ∀ r ∈ (chosen pick l).residual, compatible f l r →
    1 ≤ factor * weight (seen l ∩ seen r) (fiber f l)

theorem scaled (l : Trace) (factor : ENNReal) (ok : Fits pick f l factor) :
    remaining pick f l ≤ law (branch f l) * factor := by
  apply remaining_le
  intro r m h
  have eq : weight (seen l) (fiber f l) =
      weight (seen l \ seen r) (fiber f l) * weight (seen l ∩ seen r) (fiber f l) := by
    unfold weight
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter _ _),Finset.sdiff_union_inter]
  rw [probability,eq]
  calc
    _ = weight (seen l \ seen r) (fiber f l) * 1 := (mul_one _).symm
    _ ≤ weight (seen l \ seen r) (fiber f l) * (factor * weight (seen l ∩ seen r) (fiber f l)) :=
      mul_le_mul_right (ok r m h) _
    _ = _ := by ac_rfl

theorem average (factor : Trace → ENNReal)
    (ok : ∀ l ∈ logs (record pick), Fits pick f l (factor l)) :
    law (failure pick f) ≤ ∑ l ∈ logs (record pick),
      min (law (branch f l)) (law (branch f l) * factor l * (1 / 2^80)) := by
  exact (risk pick f).trans (Finset.sum_le_sum fun l hl =>
    min_le_min le_rfl (mul_le_mul_left (scaled pick f l _ (ok l hl)) _))

def expensive (factor : ENNReal) : Set World :=
  {w | ¬ Fits pick f (run (record pick) (shared (oracle f w))).run.2 factor}

/-- The target event may differ from failure of the viewed program
on an arbitrary exception set. Expensive paths need coverage only
where the target event occurs. -/
theorem outside (factor : ENNReal) (event exception : Set World)
    (safe : ∀ w ∈ event, w ∉ exception → w ∈ failure pick f ∧ w ∉ expensive pick f factor) :
    law event ≤ factor * (1 / 2^80) + law exception := by
  have total := partition pick f law Set.univ
  simp only [measure_univ,Set.inter_univ] at total
  have expand : factor * (1 / 2^80) =
      ∑ l ∈ logs (record pick), law (branch f l) * factor * (1 / 2^80) := by
    rw [← Finset.sum_mul,← Finset.sum_mul,← total,one_mul]
  have sub : event ⊆ (event \ exception) ∪ exception := by
    intro w hw
    by_cases h : w ∈ exception
    · exact Or.inr h
    exact Or.inl ⟨hw,h⟩
  refine (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
  rw [expand,partition pick f law (event \ exception)]
  apply Finset.sum_le_sum
  intro l hl
  by_cases hit : (branch f l ∩ (event \ exception)).Nonempty
  · obtain ⟨w,hw,h,no⟩ := hit
    have ok := (safe w h no).2
    change oracle f w ∈ cell l at hw
    rw [cell_eq _ _ hl] at hw
    change ¬ ¬ Fits pick f (run (record pick) (shared (oracle f w))).run.2 factor at ok
    rw [show (run (record pick) (shared (oracle f w))).run.2 = l from hw] at ok
    have small : event \ exception ⊆ failure pick f := fun v hv => (safe v hv.1 hv.2).1
    exact (measure_mono (Set.inter_subset_inter Set.Subset.rfl small)).trans
      ((local_bound pick f l hl).trans (min_le_of_right_le
        (mul_le_mul_left (scaled pick f l _ (not_not.mp ok)) _)))
  · rw [Set.not_nonempty_iff_eq_empty.mp hit,measure_empty]
    exact bot_le

theorem tail (factor : ENNReal) :
    law (failure pick f) ≤ factor * (1 / 2^80) + law (expensive pick f factor) :=
  outside pick f factor _ _ fun _ h no => ⟨h,no⟩

def bits (width : Coordinate → ℕ) (l r : Trace) :=
  ∑ c ∈ seen l ∩ seen r, min (width c) 8

def mask (width : Coordinate → ℕ) : View := fun c => WhirSelectorView.low (width c)

theorem residue (width : Coordinate → ℕ) (l r : Trace)
    (ok : compatible (mask width) l r) (c : Coordinate) (hc : c ∈ seen l ∩ seen r) :
    256 ≤ 2^(min (width c) 8) * (fiber (mask width) l c).card := by
  by_cases few : width c ≤ 8
  · rw [min_eq_left few]
    apply WhirSelectionBits.low_count (tape r c) _ _ few
    intro x same
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have eq : mask width c x = mask width c (tape r c) := Fin.ext same
    exact eq.trans (Finset.mem_filter.mp (ok c hc)).2
  · rw [min_eq_right (le_of_not_ge few)]
    exact Nat.le_mul_of_pos_right 256 (Finset.card_pos.mpr ⟨_,ok c hc⟩)

theorem fits (width : Coordinate → ℕ) (l : Trace) (k : ℕ)
    (small : ∀ r ∈ (chosen pick l).residual, compatible (mask width) l r →
      bits width l r ≤ k) : Fits pick (mask width) l (2^k) := by
  intro r m ok
  have h := Finset.prod_le_prod (residue width l r ok)
  rw [Finset.prod_const,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at h
  have count := h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0 < (2:ℕ)) (small r m ok)))
  have cast : (256 : ENNReal)^(seen l ∩ seen r).card ≤
      2^k * ∏ c ∈ seen l ∩ seen r, ((fiber (mask width) l c).card : ENNReal) := by
    exact_mod_cast count
  rw [weight,Finset.prod_mul_distrib,Finset.prod_const,← mul_assoc,← ENNReal.inv_pow]
  refine le_trans ?_ (mul_le_mul_left cast _)
  rw [ENNReal.mul_inv_cancel (by positivity) (by finiteness)]

def cost (width : Coordinate → ℕ) (l : Trace) :=
  ((chosen pick l).residual.filter (compatible (mask width) l)).sup (bits width l)

theorem automatic (width : Coordinate → ℕ) (l : Trace) :
    Fits pick (mask width) l (2^cost pick width l) :=
  fits pick width l _ fun _ m ok => Finset.le_sup (f := bits width l) (Finset.mem_filter.mpr ⟨m,ok⟩)

theorem bit_average (width : Coordinate → ℕ) :
    law (WhirLogSelection.failure (WhirSelectorView.restrict width pick)) ≤
      ∑ l ∈ logs (record pick), min (law (branch (mask width) l))
        (law (branch (mask width) l) * 2^cost pick width l * (1 / 2^80)) := by
  rw [← low]
  exact average pick (mask width) _ (fun l _ => automatic pick width l)

/-- Only the selector’s observable path enters this event. No witness search is needed for the full read count. -/
def spent (width : Coordinate → ℕ) (l : Trace) :=
  ∑ c ∈ seen l, min (width c) 8

def high (width : Coordinate → ℕ) (k : ℕ) : Set World :=
  {w | k < spent width (run pick (shared (WhirSelectorView.project width w))).run.2}

theorem expensive_high (width : Coordinate → ℕ) (k : ℕ) :
    expensive pick (mask width) (2^k) ⊆ high pick width k := by
  intro w bad
  change ¬ Fits pick (mask width) (run (record pick) (shared (oracle (mask width) w))).run.2 (2^k) at bad
  rw [WhirLogSelection.recorded] at bad
  change k < spent width (run pick (shared (oracle (mask width) w))).run.2
  apply lt_of_not_ge
  intro h
  refine bad (fits pick width _ k ?_)
  intro r _ _
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
    (fun _ _ _ => Nat.zero_le _)).trans h

theorem bit_tail (width : Coordinate → ℕ) (k : ℕ) :
    law (WhirLogSelection.failure (WhirSelectorView.restrict width pick)) ≤
      (2 : ENNReal)^k * (1 / 2^80) + law (high pick width k) := by
  rw [← low]
  refine (tail pick (mask width) (2^k)).trans (add_le_add le_rfl (measure_mono ?_))
  exact expensive_high pick width k

/-- The fallback may be any program, including a projected selector.
Neither run needs to be independent of the exception set. -/
theorem fallback (base : Program Case) (exception : Set World)
    (same : ∀ w ∉ exception, (run pick (shared w)).run.1 = (run base (shared w)).run.1)
    (μ : Measure World) :
    μ (WhirLogSelection.failure pick) ≤ μ (WhirLogSelection.failure base) + μ exception := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro w bad
  by_cases hit : w ∈ exception
  · exact Or.inr hit
  left
  change w ∈ (run base (shared w)).run.1.missed
  rw [← same w hit]
  exact bad

def mismatch (width : Coordinate → ℕ) : Set World :=
  {w | (run pick (shared w)).run.1 ≠ (run pick (shared (WhirSelectorView.project width w))).run.1}

/-- The original program can occasionally use information omitted
by the view. Only a change of selected case incurs the extra cost. -/
theorem original_tail (width : Coordinate → ℕ) (k : ℕ) :
    law (WhirLogSelection.failure pick) ≤
      (2 : ENNReal)^k * (1 / 2^80) + law (high pick width k ∪ mismatch pick width) := by
  apply outside pick (mask width) (2^k)
  intro w bad no
  constructor
  · have keep : (run pick (shared w)).run.1 = (run pick (shared (oracle (mask width) w))).run.1 :=
      not_not.mp (fun h => no (Or.inr h))
    change w ∈ (run pick (shared (oracle (mask width) w))).run.1.missed
    rwa [← keep]
  · exact fun h => no (Or.inl (expensive_high pick width k h))

/-- The loss without any constraint on the original selector. -/
theorem original_average (width : Coordinate → ℕ) :
    law (WhirLogSelection.failure pick) ≤
      (∑ l ∈ logs (record pick), min (law (branch (mask width) l))
        (law (branch (mask width) l) * 2^cost pick width l * (1 / 2^80))) +
        law (mismatch pick width) := by
  refine (fallback pick (WhirSelectorView.restrict width pick) (mismatch pick width) ?_ law).trans
    (add_le_add (bit_average pick width) le_rfl)
  intro w same
  rw [WhirSelectorView.result]
  exact not_not.mp same

variable {n : ℕ}

/-- Even the exceptional branch can read the same stream again. -/
def overrideOn (x : Input) (off : ℕ) (target : Fin n → Byte) (extra : Program Case) :
    Program Case :=
  .read x off n fun reply => if reply = List.ofFn target then extra else pick

theorem block_mass (x : Input) (off : ℕ) (target : Fin n → Byte) :
    law {w | block w x off n = target} = (256 : ENNReal)⁻¹ ^ n := by
  change law ((fun w => block w x off n) ⁻¹' {target}) = _
  rw [← Measure.map_apply (block_measurable x off n) (measurableSet_singleton _),
    block_law,Measure.pi_singleton]
  simp [byte_mass]

theorem override_bound (x : Input) (off : ℕ) (target : Fin n → Byte) (extra : Program Case) :
    law (WhirLogSelection.failure (overrideOn pick x off target extra)) ≤
      law (WhirLogSelection.failure pick) + (256 : ENNReal)⁻¹ ^ n := by
  rw [← block_mass x off target]
  apply fallback
  intro w outside
  have no : bytes (shared w) x off n ≠ List.ofFn target :=
    fun eq => outside (List.ofFn_injective eq)
  change (run (if bytes (shared w) x off n = List.ofFn target then extra else pick)
    (shared w)).run.1 = _
  rw [ite_eq_right no]

end
end FormalProof4FHE.HasteBoots.WhirSelectionProfile
