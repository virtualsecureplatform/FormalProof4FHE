import FormalProof4FHE.LWE.GSWOneCircularOriented

/-! # The remaining interactions after several choices of endpoints -/

open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Oriented
open Color Interaction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {d : ℕ}

def survives (L : List (Plan d)) (r : ℕ) (S : Groups (d.choose 2)) : Prop :=
  ∀ o ∈ L, r < (S.image (owner o)).card

open Classical in
theorem surviving_sum {q : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
    (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)
    (L : List (Plan d)) (r : ℕ) :
    remainder a χ K r L =
      ∑ S ∈ Finset.univ.filter (survives L r), sweep (coeff (value a χ K)) r (L.map owner) S := by
  unfold remainder sumOn
  simp only [monomialAt, Finset.subset_univ, ite_true, mul_one]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun S hs hn ↦ ?_
  simp only [Finset.mem_filter, hs, true_and, survives] at hn
  push Not at hn
  obtain ⟨o,ho,hc⟩ := hn
  exact sweep_zero _ r _ S ⟨owner o, List.mem_map.mpr ⟨o,ho,rfl⟩,hc⟩

def both (d : ℕ) : List (Plan d) := [fun _ ↦ true,fun _ ↦ false]

theorem survives_both (r : ℕ) (S : Groups (d.choose 2)) :
    survives (both d) r S ↔
      r < (S.image fun i ↦ (Half.pair i).1).card ∧
      r < (S.image fun i ↦ (Half.pair i).2).card := by
  simp [survives, both]
  rfl

/-- Give the vertices in C priority over every vertex outside C. -/
def priority (C : Groups d) : Plan d := fun i ↦ decide ((Half.pair i).1 ∈ C)

theorem eliminates_cover (L : List (Plan d)) (r : ℕ) (S : Groups (d.choose 2))
    (C : Groups d) (hc : C.card ≤ r) (hp : priority C ∈ L)
    (hs : ∀ i ∈ S, (Half.pair i).1 ∈ C ∨ (Half.pair i).2 ∈ C) :
    ¬ survives L r S := by
  intro h
  apply (h _ hp).not_ge
  refine (Finset.card_le_card ?_).trans hc
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  by_cases ht : (Half.pair j).1 ∈ C
  · simp [owner, priority, ht]
  · simpa [owner, priority, ht] using (hs j hj).resolve_left ht

variable (D : ∀ k, ViewObserver k)

abbrev Advice (k : ℕ) := Plan (dimension k) × Groups ((dimension k).choose 2)

noncomputable def binaryCost (k : ℕ) (z : Advice k) :=
  cost z.1 (cutoff k) (narrow k) (High.observer Slot.full D k) z.2

noncomputable def remaining (r : ℕ → ℕ) (L : ∀ k, List (Plan (dimension k))) (k : ℕ) :=
  remainder (cutoff k) (narrow k) (High.observer Slot.full D k) (r k) (L k)

/-- The advice is one orientation bit and one forced-shift bit per row.
Maximization is used only to apply the assumed bound to a sequence of tests. -/
theorem circular_iff_survivors (r : ℕ → ℕ) [∀ k, NeZero (r k)]
    (L : ∀ k, List (Plan (dimension k)))
    (P : Polynomial ℕ) (hp : ∀ k, (1 + 8^(r k))^(L k).length ≤ P.eval k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : ∀ z : ∀ k, Advice k, negligible (fun k ↦ ENNReal.ofReal (binaryCost D k (z k)))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining D r L k|) := by
  have mx (k : ℕ) : ∃ z, ∀ y, binaryCost D k y ≤ binaryCost D k z := by
    obtain ⟨z,_,hz'⟩ := Finset.exists_max_image Finset.univ (binaryCost D k) Finset.univ_nonempty
    exact ⟨z,fun y ↦ hz' y (Finset.mem_univ y)⟩
  choose z hm using mx
  have he : negligible (fun k ↦ ENNReal.ofReal
      |Core.tableGap Slot.full D k - abs (remaining D r L k)|) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul (hc z) P)
    intro k
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hn : 0 ≤ binaryCost D k (z k) := advantage_nonneg _ _
    refine (comparison (cutoff k) (narrow k) (High.observer Slot.full D k)
      (r := r k) (L k) _ hn (fun o _ T ↦ hm k (o,T))).trans ?_
    apply mul_le_mul_of_nonneg_right _ hn
    refine (sub_le_self _ zero_le_one).trans ?_
    exact_mod_cast hp k
  rw [Core.circular_iff_block Slot.full D
    (Filter.Eventually.of_forall fun _ ↦ min_le_left _ _) Slot.same hz]
  constructor
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht he)
    intro k
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_iff_le_add'.mp (by rw [← neg_sub]; exact neg_le_abs _)
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht he)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

theorem circular_iff_both (P : Polynomial ℕ)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : ∀ z : ∀ k, Advice k, negligible (fun k ↦ ENNReal.ofReal (binaryCost D k (z k)))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal
      |remaining D (colors P) (fun j ↦ both (dimension j)) k|) := by
  refine circular_iff_survivors D (colors P) _ ((1 + (2 * (P+1))^3)^2) ?_ hz hc
  intro k
  have h : 2^(colors P k) ≤ 2 * (P.eval k + 1) := by
    rw [colors, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.succ_ne_zero _))
  simp only [both, List.length_cons, List.length_nil, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_ofNat]
  rw [show 8 = 2^3 by decide, ← pow_mul, Nat.mul_comm 3, pow_mul]
  exact Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.pow_le_pow_left h 3) 1) 2

end FormalProof4FHE.LWE.GSWOneCircular.Oriented
