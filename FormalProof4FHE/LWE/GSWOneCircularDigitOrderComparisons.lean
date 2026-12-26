import FormalProof4FHE.LWE.GSWOneCircularDigitMeanFactor
import FormalProof4FHE.LWE.GSWOneCircularDigitBlockSecurity

/-! # Factorization for adaptive real comparisons -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.DigitOrder

open Security GSWSelfKey Prediction GSWSampling GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open DigitSlice (Noises Observers Secure)

/-! ## Real inner products for adaptive comparisons -/

section

variable {Z X Y V : Type} {G H : Z → X → ℝ} {L M : ℝ}
/-- Separate bounds allow a single disclosure on either side of a
comparison. Its cost in the squared estimate is its range size. -/
def Bounds (G : Z → X → ℝ) (L M : ℝ) :=
  ∃ I : Type, ∃ _ : Fintype I, ∃ (u : Z → I → ℝ) (v : X → I → ℝ),
    (∀ z x, G z x = ∑ i, u z i * v x i) ∧
    (∀ z, ∑ i, (u z i)^2 ≤ L) ∧ (∀ x, ∑ i, (v x i)^2 ≤ M)

abbrev Paired (G : Z → X → ℝ) (L : ℝ) := Bounds G L L

theorem separate (u : Z → ℝ) (v : X → ℝ) (hu : ∀ z, |u z| ≤ 1) (hv : ∀ x, |v x| ≤ 1) :
    Paired (fun z x ↦ u z * v x) 1 := by
  refine ⟨Unit,inferInstance,fun z _ ↦ u z,fun x _ ↦ v x,by simp,?_,?_⟩
  · intro z
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hu z) 2
  intro x
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv x) 2

theorem Paired.pull (h : Paired G L) (f : Y → Z) (g : V → X) :
    Paired (fun y w ↦ G (f y) (g w)) L := by
  obtain ⟨I,inst,u,v,e,hu,hv⟩ := h
  exact ⟨I,inst,u ∘ f,v ∘ g,fun _ _ ↦ e _ _,fun _ ↦ hu _,fun _ ↦ hv _⟩

theorem Paired.mono (h : Paired G L) (hm : L ≤ M) : Paired G M := by
  obtain ⟨I,inst,u,v,e,hu,hv⟩ := h
  exact ⟨I,inst,u,v,e,fun z ↦ (hu z).trans hm,fun x ↦ (hv x).trans hm⟩

theorem Paired.plus (h : Paired G L) (h' : Paired H M) :
    Paired (fun z x ↦ G z x + H z x) (L+M) := by
  obtain ⟨I,iI,u,v,e,hu,hv⟩ := h
  obtain ⟨J,iJ,a,b,r,ha,hb⟩ := h'
  refine ⟨I ⊕ J,inferInstance,fun z ↦ Sum.elim (u z) (a z),fun x ↦ Sum.elim (v x) (b x),
    ?_,?_,?_⟩
  · simp [e,r,Fintype.sum_sum_type]
  · intro z
    simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using add_le_add (hu z) (ha z)
  intro x
  simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using add_le_add (hv x) (hb x)

theorem Paired.times (h : Paired G L) (h' : Paired H M) :
    Paired (fun z x ↦ G z x * H z x) (L*M) := by
  obtain ⟨I,iI,u,v,e,hu,hv⟩ := h
  obtain ⟨J,iJ,a,b,r,ha,hb⟩ := h'
  refine ⟨I × J,inferInstance,fun z p ↦ u z p.1 * a z p.2,fun x p ↦ v x p.1 * b x p.2,
    ?_,?_,?_⟩
  · intro z x
    simp only [e,r,Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · intro z
    simp only [Fintype.sum_prod_type,mul_pow,← Finset.mul_sum,← Finset.sum_mul]
    exact mul_le_mul (hu z) (ha z) (by positivity)
      ((Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (hu z))
  intro x
  simp only [Fintype.sum_prod_type,mul_pow,← Finset.mul_sum,← Finset.sum_mul]
  exact mul_le_mul (hv x) (hb x) (by positivity)
    ((Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (hv x))

theorem combine_nonneg {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (F : I → Z → X → ℝ) (h : ∀ i, Paired (F i) L) :
    Paired (fun z x ↦ ∑ i, p i * F i z x) ((∑ i, p i)*L) := by
  unfold Paired at h
  choose J inst u v e hu hv using h
  let _ : ∀ i, Fintype (J i) := inst
  refine ⟨Σ i, J i,inferInstance,fun z t ↦ Real.sqrt (p t.1) * u t.1 z t.2,
    fun x t ↦ Real.sqrt (p t.1) * v t.1 x t.2,?_,?_,?_⟩
  · intro z x
    simp only [Fintype.sum_sigma,e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (hp i)]
  · intro z
    simp only [Fintype.sum_sigma,mul_pow,Real.sq_sqrt (hp _),← Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hu i z) (hp i)
  intro x
  simp only [Fintype.sum_sigma,mul_pow,Real.sq_sqrt (hp _),← Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv i x) (hp i)

end

/-! ## Factoring an order comparison by its dyadic intervals -/

section

variable {Z X Y V : Type} {G H : Z → X → ℝ} {L M : ℝ}
/-- Equal labels pick the same coordinate vector. -/
theorem coincide {I : Type} [Fintype I] [DecidableEq I] (u : Z → I) (v : X → I) :
    Paired (fun z x ↦ if u z = v x then 1 else 0) 1 := by
  refine ⟨I,inferInstance,fun z i ↦ if u z = i then 1 else 0,
    fun x i ↦ if v x = i then 1 else 0,?_,?_,?_⟩
  · simp [eq_comm]
  · simp [ite_pow]
  simp [ite_pow]

/-- Splitting a triangular matrix into two smaller triangles and a
rectangle only increases the squared norm bound by one. -/
theorem triangle (w : ℕ) (u : Z → ℕ) (v : X → ℕ)
    (hu : ∀ z, u z < 2^w) (hv : ∀ x, v x < 2^w) :
    Paired (fun z x ↦ if u z ≤ v x then 1 else 0) (w+1) := by
  induction w generalizing u v with
  | zero =>
    have hz (z) : u z = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hu z))
    simpa [hz] using separate (fun _ : Z ↦ 1) (fun _ : X ↦ 1)
      (by simp) (by simp)
  | succ w ih =>
    let a := 2^w
    let lo (j : ℕ) := if j < a then j else j - a
    let first (j : ℕ) := decide (j < a)
    have lt (j : ℕ) (h : j < 2^(w+1)) : lo j < 2^w := by
      rw [pow_succ] at h
      unfold lo a
      split <;> omega
    have hh := ih (lo ∘ u) (lo ∘ v) (fun z ↦ lt _ (hu z)) (fun x ↦ lt _ (hv x))
    have ha := hh.times (coincide (first ∘ u) (first ∘ v))
    have hb := separate (fun z ↦ if u z < a then 1 else 0)
      (fun x ↦ if v x < a then 0 else 1) (by intro z; split <;> norm_num)
      (by intro x; split <;> norm_num)
    have he (z : Z) (x : X) :
        (if u z ≤ v x then (1:ℝ) else 0) =
        (if lo (u z) ≤ lo (v x) then (1:ℝ) else 0) *
          (if first (u z) = first (v x) then 1 else 0) +
        (if u z < a then 1 else 0) * (if v x < a then 0 else 1) := by
      by_cases h : u z < a <;> by_cases j : v x < a
      · simp [first,lo,h,j]
      · simp [first,lo,h,j,(h.trans_le (le_of_not_gt j)).le]
      · simp [first,lo,h,j,not_le.mpr (j.trans_le (le_of_not_gt h))]
      have ho : u z - a ≤ v x - a ↔ u z ≤ v x := by omega
      simp [first,lo,h,j,ho]
    simp_rw [he]
    simpa only [Nat.cast_succ,mul_one,Function.comp_apply] using ha.plus hb

section

variable [Fintype X]

/-- Only the number of possible right inputs matters. The two real
functions may be noncomputable and may take values with arbitrary precision. -/
theorem compare_le {n : ℕ} (hc : Fintype.card X ≤ 2^n) (u : Z → ℝ) (v : X → ℝ) :
    Paired (fun z x ↦ if u z ≤ v x then 1 else 0) (n+2) := by
  let below (a : ℝ) := Finset.univ.filter fun x ↦ v x < a
  have inc {a b : ℝ} (h : a ≤ b) : below a ⊆ below b := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hx).2).trans_le h⟩
  have hi (z : Z) (x : X) : u z ≤ v x ↔ (below (u z)).card ≤ (below (v x)).card := by
    refine ⟨fun h ↦ Finset.card_le_card (inc h),fun h ↦ ?_⟩
    by_contra! h'
    have hs : below (v x) ⊂ below (u z) := by
      refine ⟨inc h'.le,fun hn ↦ ?_⟩
      exact (lt_irrefl (v x)) ((Finset.mem_filter.mp (hn
        (Finset.mem_filter.mpr ⟨Finset.mem_univ x,h'⟩))).2)
    exact (Finset.card_lt_card hs).not_ge h
  have hr (a : ℝ) : (below a).card < 2^(n+1) :=
    ((Finset.card_le_univ _).trans hc).trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))
  simp_rw [hi]
  have ht := triangle (n+1) (fun z ↦ (below (u z)).card) (fun x ↦ (below (v x)).card)
    (fun _ ↦ hr _) (fun _ ↦ hr _)
  rwa [Nat.cast_succ,add_assoc,one_add_one_eq_two] at ht

theorem compare_gt {n : ℕ} (hc : Fintype.card X ≤ 2^n) (u : Z → ℝ) (v : X → ℝ) :
    Paired (fun z x ↦ if v x < u z then 1 else 0) (n+3) := by
  have h := compare_le hc u v
  have h1 := separate (fun _ : Z ↦ (1:ℝ)) (fun _ : X ↦ 1) (by simp) (by simp)
  have hn := separate (fun _ : Z ↦ (-1:ℝ)) (fun _ : X ↦ 1) (by simp) (by simp)
  have he (z : Z) (x : X) :
      (if v x < u z then (1:ℝ) else 0) =
      (if u z ≤ v x then (1:ℝ) else 0)*(-1*1) + 1*1 := by
    rcases le_or_gt (u z) (v x) with h|h <;> simp [h,not_lt,not_le]
  simp_rw [he]
  convert (h.times hn).plus h1 using 1
  ring

end

end

/-! ## Adaptive real comparisons and finite randomization -/

section

variable {Z X Y V : Type} {G H : Z → X → ℝ} {L M : ℝ}
/-- On each branch compare an arbitrary real function of the left
input with one of the right input. A leaf may multiply two private scores.
Random mixtures are allowed at every node, with no charge for the tape. -/
inductive Tree (Z X : Type) : ℕ → (Z → X → ℝ) → Prop
  | leaf (u : Z → ℝ) (v : X → ℝ) (hu : ∀ z, |u z| ≤ 1) (hv : ∀ x, |v x| ≤ 1) :
      Tree Z X 0 (fun z x ↦ u z * v x)
  | compare {t F G} (u : Z → ℝ) (v : X → ℝ) (l : Tree Z X t F) (r : Tree Z X t G) :
      Tree Z X (t+1) (fun z x ↦ if u z ≤ v x then F z x else G z x)
  | mix {t} {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
      (F : I → Z → X → ℝ) (h : ∀ i, Tree Z X t (F i)) :
      Tree Z X t (fun z x ↦ ∑ i, p i * F i z x)
  | weaken {a b F} (h : Tree Z X a F) (hb : a ≤ b) : Tree Z X b F

variable {t n : ℕ}

theorem Tree.pull (h : Tree Z X t G) (a : Y → Z) (b : V → X) :
    Tree Y V t (fun y v ↦ G (a y) (b v)) := by
  induction h with
  | leaf u v hu hv => exact .leaf (u ∘ a) (v ∘ b) (fun _ ↦ hu _) (fun _ ↦ hv _)
  | compare u v _ _ il ir => exact .compare (u ∘ a) (v ∘ b) il ir
  | mix p hp hs F _ ih => exact .mix p hp hs _ ih
  | weaken _ h ih => exact .weaken ih h

theorem switch [Fintype X] (hc : Fintype.card X ≤ 2^n)
    (u : Z → ℝ) (v : X → ℝ) (hf : Paired G L) (hg : Paired H L) :
    Paired (fun z x ↦ if u z ≤ v x then G z x else H z x) (((n:ℝ)*2+5)*L) := by
  have he (z : Z) (x : X) :
      (if u z ≤ v x then G z x else H z x) =
      (if u z ≤ v x then (1:ℝ) else 0) * G z x + (if v x < u z then 1 else 0) * H z x := by
    rcases le_or_gt (u z) (v x) with h|h
    · simp [h,not_lt.mpr h]
    simp [h,not_le.mpr h]
  simp_rw [he]
  convert ((compare_le hc u v).times hf).plus ((compare_gt hc u v).times hg) using 1
  ring

theorem Tree.paired [Fintype X] (hc : Fintype.card X ≤ 2^n) (h : Tree Z X t G) :
    Paired G (((n:ℝ)*2+5)^t) := by
  induction h with
  | leaf u v hu hv => rw [pow_zero]; exact separate u v hu hv
  | compare u v _ _ il ir =>
    rw [pow_succ']
    exact switch hc u v il ir
  | mix p hp hs F _ ih =>
    simpa only [hs,one_mul] using combine_nonneg p hp F ih
  | weaken _ h ih => exact ih.mono (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) h)

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitOrder
