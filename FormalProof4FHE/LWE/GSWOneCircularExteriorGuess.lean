import FormalProof4FHE.LWE.GSWOneCircularExteriorFamily
import FormalProof4FHE.Probability.SquaredBias

/-! # Random completions and adaptive restrictions of the missing bits -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Exterior
open Prediction Restriction BoundedMoment

variable {q d m : ℕ} [NeZero q] (hm : m ≤ d) (a : ℕ)
  (K : Table q d → ProbComp Bool) (h L : ℕ) [NeZero L]
local notation "C" => Query.correlation a K h L
local notation "Draw" => Bits d × Table q d

def complete (b : Bits (d-m)) (X : Table q d) (g : Bits m) : Table q d :=
  (X.1, X.2 + inside a m (join (Prefix.splitAt hm) Bool (g,b)))

def random (b : Bits (d-m)) (X : Table q d) :=
  complete hm a b X <$> ($ᵗ Bits m)

def replace (x : Draw) (g : Bits m) : Draw :=
  (x.1, complete hm a (PartialSearch.known (Prefix.splitAt hm) x.1) (remove a m x).2 g)

omit [NeZero q] in
theorem actual (x : Draw) :
    replace hm a x ((join (Prefix.splitAt hm) Bool).symm x.1).1 = x := by
  simp [replace, complete, PartialSearch.known, remove]

noncomputable def amplitude (x : Draw) (g : Bits m) := |C (replace hm a x g)|

theorem square_eq (x : Draw) :
    square hm a K h L (random hm a) (remove a m x) =
      expectation ($ᵗ Bits m) (fun g ↦ (amplitude hm a K h L x g)^2) := by
  simp only [square, process, random, expectation_map, amplitude, sq_abs, replace, remove]

variable {r l : ℕ} (E : Fin r ⊕ Fin l ≃ Fin m) (t : Bits r)

noncomputable def restricted (x : Draw) :=
  expectation ($ᵗ Bits l) (fun y ↦ amplitude hm a K h L x (join E Bool (t,y)))

theorem restriction_bound (x : Draw) :
    (restricted hm a K h L E t x)^2 ≤ (2 : ℝ)^r *
      square hm a K h L (random hm a) (remove a m x) := by
  let f := fun y : Bits l ↦ join E Bool (t,y)
  have hi : Function.Injective f := fun _ _ he ↦ congrArg Prod.snd ((join E Bool).injective he)
  rw [square_eq]
  have hs := SquaredBias.sq_expectation_uniform_comp_le_card_ratio_secondMoment f hi
    (amplitude hm a K h L x)
  rw [Parity.bits_card E, mul_div_cancel_right₀ _ (by positivity)] at hs
  simpa only [restricted, f, Bits, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat] using hs

theorem exceptional_small (B : ℕ) (x : Draw)
    (hx : exceptional hm a K h L (random hm a) B x ≠ 0) (hr : 4 * 2^r ≤ B) :
    restricted hm a K h L E t x < |C x| / 2 := by
  unfold exceptional at hx
  split at hx
  next hbig =>
    have hs := restriction_bound hm a K h L E t x
    have hp : 0 ≤ square hm a K h L (random hm a) (remove a m x) := by
      rw [square_eq]
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right (show 4 * (2:ℝ)^r ≤ B by exact_mod_cast hr) hp
    nlinarith [sq_abs (C x), abs_nonneg (C x)]
  · exact (hx rfl).elim

def Stable (B : ℕ) (x : Draw) : Prop :=
  ∃ r l : ℕ, ∃ E : Fin r ⊕ Fin l ≃ Fin m, ∃ t : Bits r,
    4 * 2^r ≤ B ∧ |C x| / 2 ≤ restricted hm a K h L E t x

theorem signed_le (B : ℕ) (χ : ProbComp (ZMod q)) (err : Draw → ℝ)
    (hp : ∀ x, 0 ≤ err x)
    (hs : ∀ x ∈ support (Query.joint a χ d), err x < |C x| → Stable hm a K h L B x) :
    |signed hm a χ K h L (random hm a) B| ≤ expectation (Query.joint a χ d) err := by
  unfold signed expectation
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  by_cases hx : x ∈ support (Query.joint a χ d)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    by_cases he : exceptional hm a K h L (random hm a) B x = 0
    · simpa only [he, abs_zero] using hp x
    have ht : |C x| ≤ err x := by
      by_contra! hh
      obtain ⟨r,l,E,t,hb,ht⟩ := hs x hx hh
      exact (exceptional_small hm a K h L E t B x he hb).not_ge ht
    unfold exceptional
    split
    · exact ht
    · simpa using hp x
  · simp [probOutput_eq_zero_of_not_mem_support hx]

section Family
open High Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
variable {d h m : ℕ → ℕ}
  (e : ∀ k, Fin (d k) ⊕ Fin (dimension k - d k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k) (hm : ∀ k, m k ≤ d k)

def fill (k : ℕ) := random (q := modulus k) (hm k) (cutoff k)

theorem circular_of_restrictions (hh : ∀ k, h k ≤ d k)
    (lo : ∀ᶠ k in Filter.atTop, Core.width k ≤ d k) (hi : ∀ k, d k ≤ dimension k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hb : negligible (fun k ↦ ENNReal.ofReal (suffixCost e D hh k)))
    (hv : ∀ p, negligible (fun k ↦ ENNReal.ofReal (cost e D hm (fill hm) h p k)))
    (P : Polynomial ℕ)
    (err : ∀ k, Bits (d k) × Table (modulus k) (d k) → ℝ)
    (hp : ∀ k x, 0 ≤ err k x)
    (he : negligible (fun k ↦ ENNReal.ofReal
      (expectation (Query.joint (cutoff k) (narrow k) (d k)) (err k))))
    (hs : ∀ᶠ k in Filter.atTop, ∀ x ∈ support (Query.joint (cutoff k) (narrow k) (d k)),
      err k x < |Query.correlation (cutoff k) (High.observer e D k) (h k) (digits k) x| →
      Stable (hm k) (cutoff k) (High.observer e D k) (h k) (digits k) (P.eval k) x) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  apply (circular_iff_exceptional e D hm (fill hm) hi hv P hh lo hz hb).mpr
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [hs] with k hk
  apply ENNReal.ofReal_le_ofReal
  exact (half_le_self (abs_nonneg _)).trans (signed_le (hm k) (cutoff k)
    (High.observer e D k) (h k) (digits k) (P.eval k) (narrow k) (err k) (hp k) hk)

end Family
end FormalProof4FHE.LWE.GSWOneCircular.Exterior
