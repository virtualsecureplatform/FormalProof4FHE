import FormalProof4FHE.LWE.GSWOneCircularProject
import FormalProof4FHE.LWE.GSWOneCircularSlotBand

/-! # Keeping all rows incident to the last coordinates of the triangle -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Cover
open GSWSelfKey Recycle Restriction Prediction Half

variable {q d h : ℕ} [NeZero q] (hh : h ≤ d) (a : ℕ)
  (χ : ProbComp (ZMod q)) (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)

local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "Flags" => (Triangle.Index d → Bool)

def exactRows (d h : ℕ) : Finset (Triangle.Index d) :=
  Finset.univ.filter fun c ↦ h ≤ (pair c).2.val

theorem incident (i j : Fin d) (hij : i < j) :
    Triangle.rank i j hij ∈ exactRows d h ↔ h ≤ i.val ∨ h ≤ j.val := by
  simp only [exactRows, Finset.mem_filter, Finset.mem_univ, true_and, pair_rank]
  omega

theorem membership (c : Triangle.Index d) :
    c ∈ exactRows d h ↔ h.choose 2 ≤ c.val := by
  obtain ⟨i,j,hij,rfl⟩ := Triangle.covers c
  simp only [exactRows, Finset.mem_filter, Finset.mem_univ, true_and, pair_rank]
  constructor
  · intro hj
    exact (Nat.choose_le_choose 2 hj).trans (Nat.le_add_right _ _)
  · intro hc
    by_contra! hj
    exact hc.not_gt ((Triangle.rank_lt _ _ hij).trans_le (Nat.choose_le_choose 2 hj))

include hh in
theorem size : (exactRows d h).card = d.choose 2 - h.choose 2 := by
  let E : Triangle.Index h ↪ Triangle.Index d :=
    ⟨Fin.castLE (Nat.choose_le_choose 2 hh), Fin.castLE_injective _⟩
  have he : exactRows d h = Finset.univ \ (Finset.univ.map E) := by
    ext c
    rw [membership, Finset.mem_sdiff, Finset.mem_map]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro hc ⟨i,rfl⟩
      exact i.isLt.not_ge hc
    · intro hc
      by_contra! hl
      exact hc ⟨⟨c.val,hl⟩, Fin.ext rfl⟩
  rw [he, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_map]
  simp [Triangle.Index]

def guess (h : ℕ) (s : Bits d) (g : Flags) : Flags :=
  fun c ↦ if h ≤ (pair c).2.val then s (pair c).2 else g c

theorem misses_eq (h : ℕ) (s : Bits d) (g : Flags) :
    misses s (guess h s g) = flags (exactRows d h) ∅ (misses s g) := by
  funext c
  by_cases hc : h ≤ (pair c).2.val <;> simp [misses, guess, flags, exactRows, hc]

def translate (h : ℕ) (s : Bits d) (X : Raw) : ProbComp Bool := do
  let g ← $ᵗ Flags
  let r ← $ᵗ Vec q N
  let u := guess h s g
  K (X.1 + delta a u r, X.2 + correction a u r)

def padded := Prefix.pad hh (translate a K h)

def partialBlur (h : ℕ) (X : Raw) : ProbComp Bool := do
  let w ← $ᵗ Flags
  fixed a K (flags (exactRows d h) ∅ w) X

theorem real_law :
    evalDist (LearningWithErrors.realExperiment (binary h N χ) (padded hh a K)) =
      evalDist (Triangle.source a χ d >>= partialBlur a K h) := by
  refine Eq.trans (Prefix.real_law hh χ (translate a K h) ?_) ?_
  · intro x b
    have he (g : Flags) : guess h (join (Prefix.splitAt hh) Bool (x,b)) g =
        guess h (join (Prefix.splitAt hh) Bool (fun _ ↦ false,b)) g := by
      funext c
      simp only [guess]
      split
      · exact High.known_bit hh x b _ ‹_›
      · rfl
    funext X
    simp only [translate, he]
  simp only [Pair.instanceDraw, Triangle.source, bind_assoc, pure_bind, translate,
    partialBlur, fixed]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun f ↦ ?_
  rw [evalDist_bind_bind_swap]
  conv_rhs =>
    rw [evalDist_bind_bind_swap, ← evalDist_bind_bijective_uniform_cross (misses s)
      (misses s).bijective]
  refine evalDist_bind_congr' _ fun g ↦ ?_
  rw [evalDist_bind_bind_swap]
  conv_rhs =>
    rw [evalDist_bind_bind_swap, ← evalDist_bind_bijective_uniform_cross
      (residues (q := q) s) (residues s).bijective]
  refine evalDist_bind_congr' _ fun r ↦ ?_
  let E := (Equiv.addRight (delta a (guess h s g) r)).trans rows.symm
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  have ha : rows (E A) = A + delta a (guess h s g) r := rows.apply_symm_apply _
  simp only [encode, batch, ha, vecMul_add, ← phase a s (guess h s g) r, misses_eq]
  congr 3
  abel

theorem uniform_law :
    evalDist (LearningWithErrors.randomExperiment (binary h N χ) (padded hh a K)) =
      evalDist (($ᵗ Raw) >>= K) := by
  unfold padded
  rw [Prefix.uniform_law]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Bits (d-h)) (by simp)]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  unfold translate
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Flags) (by simp)]
  refine evalDist_bind_congr' _ fun g ↦ ?_
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Vec q N) (by simp)]
  refine evalDist_bind_congr' _ fun r ↦ ?_
  let u := guess h (join (Prefix.splitAt hh) Bool (fun _ ↦ false,b)) g
  let E := Equiv.addRight ((delta a u r, correction a u r) : Raw)
  exact evalDist_bind_bijective_uniform_cross E E.bijective K

def test := Project.test (Prefix.splitAt hh) (padded hh a K)

theorem cost :
    (Triangle.source a χ d >>= partialBlur a K h).boolDistAdvantage (($ᵗ Raw) >>= K) =
      2^(d-h) * LearningWithErrors.realAdvantage (binary d N χ) (test hh a K) := by
  unfold test
  rw [← Project.cost, advantage_eq_boolDistAdvantage]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (real_law hh a χ K), probOutput_congr rfl (uniform_law hh a χ K)]

theorem comparison :
    |(Triangle.source a χ d >>= K).boolDistAdvantage (($ᵗ Raw) >>= K) -
      restoredGap a χ K (exactRows d h)| ≤
      2^(d-h) * LearningWithErrors.realAdvantage (binary d N χ) (test hh a K) := by
  rw [← cost]
  unfold restoredGap ProbComp.boolDistAdvantage partialBlur
  rw [probOutput_congr rfl (evalDist_bind_bind_swap (Triangle.source a χ d) ($ᵗ Flags)
    (fun X w ↦ fixed a K (flags (exactRows d h) ∅ w) X))]
  exact (abs_abs_sub_abs_le _ _).trans (by rw [sub_sub_sub_cancel_left])

section Family

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {r b : ℕ → ℕ}
  (e : ∀ k, Fin (r k) ⊕ Fin (dimension k - r k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k) (hb : ∀ k, b k ≤ r k)

noncomputable def binaryCost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (r k) ((r k).choose 2) (narrow k))
    (test (hb k) (cutoff k) (High.observer e D k))

theorem circular_iff_cover
    (lo : ∀ᶠ k in Filter.atTop, Core.width k ≤ r k) (hi : ∀ k, r k ≤ dimension k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (P : Polynomial ℕ) (hp : ∀ᶠ k in Filter.atTop, 2^(r k - b k) ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (binaryCost e D hb k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (residual e D (fun j ↦ exactRows (r j) (b j)) k)) := by
  rw [Core.circular_iff_block e D lo hi hz]
  let S := fun j ↦ exactRows (r j) (b j)
  have ht : negligible (fun k ↦ ENNReal.ofReal |Core.tableGap e D k - residual e D S k|) := by
    refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul hc P)
    filter_upwards [hp] with k hk
    refine (ENNReal.ofReal_le_ofReal (comparison (hb k) (cutoff k) (narrow k)
      (High.observer e D k))).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ← Nat.cast_ofNat (n := 2) (R := ℝ),
      ← Nat.cast_pow, ENNReal.ofReal_natCast]
    exact mul_le_mul_left (Nat.cast_le.mpr hk) _
  constructor
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg ht)
    intro k
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_iff_le_add'.mp (by rw [← neg_sub]; exact neg_le_abs _)
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg ht)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

/-- Both computational bounds now use the full binary secret dimension.
The number of exact rows is given by `size`, with h = Slot.width c k. -/
theorem circular_iff_full (c : ℕ)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal
      (binaryCost Slot.full D (Slot.width_le c) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (residual Slot.full D
      (fun j ↦ exactRows (dimension j) (Slot.width c j)) k)) :=
  circular_iff_cover Slot.full D (Slot.width_le c)
    (Filter.Eventually.of_forall fun _ ↦ min_le_left _ _) Slot.same hz
    ((Polynomial.X + 1)^c) (Filter.Eventually.of_forall (Slot.polynomial c)) hc

end Family

end FormalProof4FHE.LWE.GSWOneCircular.Cover
