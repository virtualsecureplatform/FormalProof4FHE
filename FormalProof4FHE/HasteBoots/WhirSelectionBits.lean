module
public import FormalProof4FHE.HasteBoots.WhirSelectionBias

@[expose] public section
/-! Account for selectors that use only part of a shared byte. The
replacement test is one-sided and is local to a candidate failed log. -/
namespace FormalProof4FHE.HasteBoots.WhirSelectionBits
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory
open WhirLogSelection (Trace Case seen)
open WhirSelectionBias (eligible possible paths force)
open WhirAuxFinish (cell)
open WhirPreludeCases (tape)
open scoped Classical
noncomputable section

abbrev Options := Coordinate → Finset Byte

def box (s : Finset Coordinate) (a : Options) : Set World :=
  {w | ∀ c ∈ s, w c ∈ a c}

def weight (s : Finset Coordinate) (a : Options) : ENNReal :=
  ∏ c ∈ s, ((a c).card : ENNReal) * (256 : ENNReal)⁻¹

theorem byte (b : Finset Byte) :
    byteLaw (b : Set Byte) = (b.card : ENNReal) * (256 : ENNReal)⁻¹ := by
  have eq : (b : Set Byte) = ⋃ i ∈ b, ({i} : Set Byte) := by ext x; simp
  have dis : Set.PairwiseDisjoint (b : Set Byte) (fun i => ({i} : Set Byte)) := by
    intro i _ j _ ne
    exact Set.disjoint_singleton.mpr ne
  rw [eq,measure_biUnion_finset dis (fun _ _ => measurableSet_singleton _)]
  simp only [byte_mass,Finset.sum_const,nsmul_eq_mul]

theorem box_mass (s : Finset Coordinate) (a : Options) :
    law (box s a) = weight s a := by
  change Measure.infinitePi (fun _ : Coordinate => byteLaw)
    (Set.pi s (fun c => (a c : Set Byte))) = _
  rw [Measure.infinitePi_pi _ (fun c _ => (a c).measurableSet)]
  simp only [byte,weight]

theorem split_mass (s t : Finset Coordinate) (a : Options) (u : World)
    (dis : Disjoint s t) :
    law (assignment s u ∩ box t a) = law (assignment s u) * weight t a := by
  let b : Options := fun c => if c ∈ s then {u c} else a c
  have eq : assignment s u ∩ box t a = box (s ∪ t) b := by
    ext w
    constructor
    · rintro ⟨h,g⟩ c hc
      rcases Finset.mem_union.mp hc with i|i
      · simpa [b,i] using h c i
      · simpa [b,Finset.disjoint_right.mp dis i] using g c i
    · intro h
      exact ⟨fun c i => by simpa [b,i] using h c (Finset.mem_union_left _ i),
        fun c i => by simpa [b,Finset.disjoint_right.mp dis i] using h c (Finset.mem_union_right _ i)⟩
  rw [eq,box_mass,assignment_mass,weight,Finset.prod_union dis]
  congr 1
  · rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun c hc => by simp [b,hc]
  · exact Finset.prod_congr rfl fun c hc => by simp [b,Finset.disjoint_right.mp dis hc]

theorem forced_box (r l : Trace) (a : Options) :
    law ((force r ⁻¹' cell l) ∩ box (seen r) a) =
      law (force r ⁻¹' cell l) * weight (seen r) a := by
  by_cases hit : (force r ⁻¹' cell l).Nonempty
  · obtain ⟨v,hv⟩ := hit
    have eq : force r ⁻¹' cell l = assignment (seen l \ seen r) (tape l) := by
      ext w
      constructor
      · intro h c hc
        obtain ⟨yes,no⟩ := Finset.mem_sdiff.mp hc
        exact (show force r w c = w c from ite_eq_right no).symm.trans (h c yes)
      · intro h c hc
        by_cases old : c ∈ seen r
        · exact (show force r w c = force r v c by simp [force,old]).trans (hv c hc)
        exact (show force r w c = w c from ite_eq_right old).trans
          (h c (Finset.mem_sdiff.mpr ⟨hc,old⟩))
    rw [eq]
    exact split_mass _ _ _ _ Finset.sdiff_disjoint
  · rw [Set.not_nonempty_iff_eq_empty.mp hit,Set.empty_inter,measure_empty,zero_mul]

variable (pick : OracleProgram.Program Case)

theorem forced_mass (r : Trace) (a : Options) :
    law ((force r ⁻¹' eligible pick r) ∩ box (seen r) a) =
      law (force r ⁻¹' eligible pick r) * weight (seen r) a := by
  have eq (μ : Measure World) : μ (force r ⁻¹' eligible pick r) =
      ∑ l ∈ paths pick r, μ (force r ⁻¹' cell l) := by
    have meas := WhirSelectionBias.force_measurable r
    rw [← Measure.map_apply meas (WhirSelectionBias.measurable pick r),
      WhirSelectionBias.eligible_mass]
    exact Finset.sum_congr rfl fun _ _ => Measure.map_apply meas (assignment_measurable _ _)
  have meas := WhirSelectionBias.force_measurable r
  rw [← Measure.restrict_apply ((WhirSelectionBias.measurable pick r).preimage meas),
    eq,eq law,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  rw [Measure.restrict_apply ((show MeasurableSet (cell l) from assignment_measurable _ _).preimage meas),
    forced_box]

/-- Replacing the recorded byte by b preserves eligibility, for every
choice of all other coordinates. The converse is unnecessary. -/
def alternatives (r : Trace) : Options := fun c =>
  Finset.univ.filter fun b => ∀ w : World,
    Function.update w c (tape r c) ∈ eligible pick r →
    Function.update w c b ∈ eligible pick r

theorem original (r : Trace) (c : Coordinate) : tape r c ∈ alternatives pick r c :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ h => h⟩

theorem preserve (r : Trace) :
    (force r ⁻¹' eligible pick r) ∩ box (seen r) (alternatives pick r) ⊆ eligible pick r := by
  rintro w ⟨hit,ok⟩
  have undo (s : Finset Coordinate) (sub : s ⊆ seen r)
      (h : WhirSelectionBias.impose r s w ∈ eligible pick r) : w ∈ eligible pick r := by
    induction s using Finset.induction_on with
    | empty =>
      rw [show WhirSelectionBias.impose r ∅ w = w by funext c; simp [WhirSelectionBias.impose]] at h
      exact h
    | @insert c s fresh ih =>
      obtain ⟨mem,small⟩ := Finset.insert_subset_iff.mp sub
      let v := WhirSelectionBias.impose r s w
      have set : Function.update v c (tape r c) = WhirSelectionBias.impose r (insert c s) w := by
        funext x
        by_cases same : x = c
        · subst x
          simp [WhirSelectionBias.impose]
        simp [v,WhirSelectionBias.impose,same]
      have clear : Function.update v c (w c) = v := by
        have same : w c = v c := (ite_eq_right fresh).symm
        rw [same,Function.update_eq_self]
      have step := (Finset.mem_filter.mp (ok c mem)).2 v (set.symm ▸ h)
      rw [clear] at step
      exact ih small step
  exact undo _ (Finset.Subset.refl _) hit

def shared (r l : Trace) := seen r ∩ seen l

/-- A path contributes only when its recorded values on the shared
coordinates are among the permitted alternatives. -/
def live (r l : Trace) :=
  ∀ c ∈ shared r l, tape l c ∈ alternatives pick r c

theorem path_mass (r l : Trace) :
    law (cell l ∩ box (seen r) (alternatives pick r)) =
      if live pick r l then
        law (cell l) * weight (seen r \ seen l) (alternatives pick r) else 0 := by
  split
  next ok =>
    have eq : cell l ∩ box (seen r) (alternatives pick r) =
        cell l ∩ box (seen r \ seen l) (alternatives pick r) := by
      ext w
      constructor
      · exact fun ⟨a,b⟩ => ⟨a,fun c hc => b c (Finset.mem_sdiff.mp hc).1⟩
      · rintro ⟨a,b⟩
        refine ⟨a,fun c hc => ?_⟩
        by_cases old : c ∈ seen l
        · rw [a c old]
          exact ok c (Finset.mem_inter.mpr ⟨hc,old⟩)
        exact b c (Finset.mem_sdiff.mpr ⟨hc,old⟩)
    rw [eq]
    exact split_mass _ _ _ _ Finset.sdiff_disjoint.symm
  next no =>
    have empty : cell l ∩ box (seen r) (alternatives pick r) = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨w,a,b⟩
      apply no
      intro c hc
      obtain ⟨i,j⟩ := Finset.mem_inter.mp hc
      rw [← a c j]
      exact b c i
    rw [empty,measure_empty]

theorem cancel (r : Trace) {x y : ENNReal}
    (h : x * weight (seen r) (alternatives pick r) ≤
      y * weight (seen r) (alternatives pick r)) : x ≤ y := by
  let a := weight (seen r) (alternatives pick r)
  have nonzero : a ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro c _
    have pos := Finset.card_pos.mpr (show (alternatives pick r c).Nonempty from ⟨_,original pick r c⟩)
    exact mul_ne_zero (Nat.cast_ne_zero.mpr pos.ne') (ENNReal.inv_ne_zero.mpr (by finiteness))
  have finite : a ≠ ⊤ := by
    rw [show a = _ from (box_mass _ _).symm]
    exact measure_ne_top _ _
  have bound := mul_le_mul_left h a⁻¹
  change x * a * a⁻¹ ≤ y * a * a⁻¹ at bound
  rwa [mul_assoc,mul_assoc,ENNReal.mul_inv_cancel nonzero finite,mul_one,mul_one] at bound

def Enough (r l : Trace) (factor : ENNReal) :=
  1 ≤ factor * weight (shared r l) (alternatives pick r)

theorem path_bound (r l : Trace) (factor : ENNReal)
    (ok : live pick r l → Enough pick r l factor) :
    law (cell l ∩ box (seen r) (alternatives pick r)) ≤
      law (cell l) * factor * weight (seen r) (alternatives pick r) := by
  rw [path_mass]
  split
  next hit =>
    let a := alternatives pick r
    have split : weight (seen r) a = weight (seen r \ seen l) a * weight (shared r l) a := by
      unfold shared weight
      rw [← Finset.prod_union (Finset.disjoint_sdiff_inter _ _),Finset.sdiff_union_inter]
    rw [split]
    calc
      _ = law (cell l) * weight (seen r \ seen l) a * 1 := (mul_one _).symm
      _ ≤ law (cell l) * weight (seen r \ seen l) a * (factor * weight (shared r l) a) :=
        mul_le_mul_right (ok hit) _
      _ = _ := by ac_rfl
  · exact bot_le

theorem local_bound (r : Trace) (factor : ENNReal)
    (ok : ∀ l ∈ paths pick r, live pick r l → Enough pick r l factor) :
    law (force r ⁻¹' eligible pick r) ≤ law (eligible pick r) * factor := by
  apply cancel pick r
  rw [← forced_mass]
  refine (measure_mono (Set.subset_inter (preserve pick r) Set.inter_subset_right)).trans ?_
  · have eq := WhirSelectionBias.eligible_mass pick
      (law.restrict (box (seen r) (alternatives pick r))) r
    rw [Measure.restrict_apply (WhirSelectionBias.measurable pick r)] at eq
    rw [eq,WhirSelectionBias.eligible_mass,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l hl
    rw [Measure.restrict_apply (show MeasurableSet (cell l) from assignment_measurable _ _)]
    exact path_bound pick r l factor (ok l hl)

theorem bound (factor : ENNReal)
    (ok : ∀ r ∈ possible pick, ∀ l ∈ paths pick r, live pick r l → Enough pick r l factor) :
    law (WhirLogSelection.failure pick) ≤ factor * (1 / 2^80) := by
  have b := WhirSelectionBias.baseline pick law factor
  rw [measure_univ,one_mul] at b
  rw [WhirSelectionBias.exact_risk]
  exact (Finset.sum_le_sum fun r hr => mul_le_mul_left (local_bound pick r factor (ok r hr)) _).trans b

/-- The bit test uses one integer comparison for the whole path,
so fractional losses on different coordinates can be combined. -/
def Fits (r l : Trace) (k : ℕ) :=
  256^(shared r l).card ≤ 2^k * ∏ c ∈ shared r l, (alternatives pick r c).card

theorem enough (r l : Trace) (k : ℕ) (h : Fits pick r l k) :
    Enough pick r l (2^k) := by
  have cast : (256 : ENNReal)^(shared r l).card ≤
      2^k * ∏ c ∈ shared r l, ((alternatives pick r c).card : ENNReal) := by
    unfold Fits at h
    exact_mod_cast h
  rw [Enough,weight,Finset.prod_mul_distrib,Finset.prod_const,← mul_assoc,← ENNReal.inv_pow]
  refine le_trans ?_ (mul_le_mul_left cast _)
  rw [ENNReal.mul_inv_cancel (by positivity) (by finiteness)]

theorem risk (k : ℕ)
    (ok : ∀ r ∈ possible pick, ∀ l ∈ paths pick r, live pick r l → Fits pick r l k) :
    law (WhirLogSelection.failure pick) ≤ (2 : ENNReal)^k * (1 / 2^80) :=
  bound pick _ fun r hr l hl hit => enough pick r l k (ok r hr l hl hit)

/-- Local bit allowances suffice for the integer test. -/
theorem bits (r l : Trace) (k : ℕ) (charge : Coordinate → ℕ)
    (total : ∑ c ∈ shared r l, charge c ≤ k)
    (cost : ∀ c ∈ shared r l, 256 ≤ 2^(charge c) * (alternatives pick r c).card) :
    Fits pick r l k := by
  have h := Finset.prod_le_prod cost
  rw [Finset.prod_const,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at h
  exact h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) total))

/-- A byte residue class modulo a power of two fits in any set
containing all the values with those low bits. -/
theorem low_count (v : Byte) (values : Finset Byte) (b : ℕ) (hb : b ≤ 8)
    (contains : ∀ x : Byte, x.val % 2^b = v.val % 2^b → x ∈ values) :
    256 ≤ 2^b * values.card := by
  let u := v.val % 2^b
  have pos : 0 < (2:ℕ)^b := by positivity
  have small : u < 2^b := Nat.mod_lt _ pos
  have eq : 2^(8-b) * 2^b = (256:ℕ) := by
    rw [← pow_add,Nat.sub_add_cancel hb]
    decide
  let byteAt : Fin (2^(8-b)) → Byte := fun i =>
    ⟨i.val * 2^b + u,by
      have h := Nat.mul_le_mul_right (2^b) i.isLt
      rw [Nat.succ_mul,eq] at h
      omega⟩
  have ok (i) : byteAt i ∈ values := by
    apply contains
    change (i.val * 2^b + u) % 2^b = u
    rw [Nat.mul_comm i.val,Nat.mul_add_mod,Nat.mod_eq_of_lt small]
  let f : Fin (2^(8-b)) → ↥(values) := fun i => ⟨byteAt i,ok i⟩
  have inj : Function.Injective f := by
    intro i j same
    have h : i.val * 2^b + u = j.val * 2^b + u := congrArg (fun a => a.val.val) same
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right pos (Nat.add_right_cancel h))
  have count := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_coe] at count
  rw [← eq,mul_comm]
  exact Nat.mul_le_mul_left _ count

/-- For a selector depending only on the low b bits, the remaining
bits can range freely over a full residue class. -/
theorem low (r : Trace) (c : Coordinate) (b : ℕ) (hb : b ≤ 8)
    (depends : ∀ x : Byte, x.val % 2^b = (tape r c).val % 2^b →
      ∀ w : World, Function.update w c (tape r c) ∈ eligible pick r →
        Function.update w c x ∈ eligible pick r) :
    256 ≤ 2^b * (alternatives pick r c).card := by
  exact low_count (tape r c) _ b hb fun x h =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,depends x h⟩

theorem low_bits (k : ℕ) (charge : Trace → Coordinate → ℕ)
    (small : ∀ r ∈ possible pick, ∀ l ∈ paths pick r, live pick r l →
      ∑ c ∈ shared r l, charge r c ≤ k)
    (depends : ∀ r ∈ possible pick, ∀ c ∈ seen r, charge r c < 8 →
      ∀ x : Byte, x.val % 2^(charge r c) = (tape r c).val % 2^(charge r c) →
      ∀ w : World, Function.update w c (tape r c) ∈ eligible pick r →
        Function.update w c x ∈ eligible pick r) :
    law (WhirLogSelection.failure pick) ≤ (2 : ENNReal)^k * (1 / 2^80) := by
  apply risk pick k
  intro r hr l hl hit
  apply bits pick r l k (charge r) (small r hr l hl hit)
  intro c hc
  by_cases few : charge r c < 8
  · exact low pick r c _ few.le (depends r hr c (Finset.mem_inter.mp hc).1 few)
  have pos : 0 < (alternatives pick r c).card := Finset.card_pos.mpr ⟨_,original pick r c⟩
  exact (show 256 ≤ (2:ℕ)^8 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (le_of_not_gt few)).trans (Nat.le_mul_of_pos_right _ pos))

end
end FormalProof4FHE.HasteBoots.WhirSelectionBits
