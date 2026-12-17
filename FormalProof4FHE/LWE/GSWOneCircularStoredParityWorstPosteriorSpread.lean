import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPosterior
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountSideGap
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixWires

/-! # Recovery on arbitrary subsets of the uniform SIS challenge -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts.PosteriorSpread
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "L" => GSWOneCircular.cutoff k

variable (B : Batch k)


open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows (index)
open Correction.Affine.Rigidity.Public.Rows.Projection (HSeed Columns Lift.Image Lift.project pack)
local notation "J" => Option (Fin N) × Fin M

open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash
local notation "Yspace" => Lift.Image k

def restore (v : Observation k) : Batch k :=
  (Matrix.of fun i j ↦ v (some i,j),fun j ↦ v (none,j))

theorem visible_guess {b : ℕ} (hf : TopFits k f b) (X : Batch k) :
    f (save (restore k (visible k X))) = f (save X) := by
  funext i
  refine builds_agree (hf i) _ _ ?_ _ (Set.mem_singleton _)
  rintro _ ⟨⟨_|l,c,d⟩,hd,rfl⟩ <;>
    simp only [unpack,readView_storeTranscript,bit,restore,Matrix.of_apply,visible,entry] <;>
    split <;> first | rfl | rw [splice_word,ite_eq_right (Nat.not_lt.mpr hd)]

variable (U : Columns k → Prop)

def inSet (C : Columns k) (v : Observation k) :=
  U C ∧ f (save (restore k v)) = s

noncomputable def density :=
  expectation ($ᵗ Columns k) fun C ↦ if U C then (1:ℝ) else 0

theorem separate_product {b : ℕ} (hf : TopFits k f b) :
    separate k s (inSet k f s U) = density k U * score k f s := by
  unfold separate density score chance
  rw [← RandomCheck.indicator,expectation_map]
  unfold expectation
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro C _
  by_cases h : U C <;> simp [inSet,h,visible_guess k f hf]

def setEvent (C : Columns k) (v : View k) :=
  U C ∧ Solves k C (candidate k v (f v))

theorem linked_lower {b : ℕ} (hf : TopFits k f b) :
    (expectation ($ᵗ Secret k) fun a ↦ linked k a (inSet k f a U)) ≤
      expectation (Posterior.draw k) (fun x ↦
        if setEvent k f U (Posterior.key k x) x.2 then (1:ℝ) else 0) := by
  simp only [linked,Posterior.draw,Span.bind_E,expectation_pure,Posterior.key]
  rw [swap]
  apply Span.mono_E
  intro H
  rw [expectation_congr_evalDist (real_normalized _ _ _ _)]
  simp only [Span.bind_E,expectation_pure]
  apply Span.mono_E
  intro a
  unfold expectation
  apply Finset.sum_le_sum
  intro X _
  by_cases hx : X ∈ support (key a)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    simp only [inSet,visible_guess k f hf,setEvent,solves_iff]
    have hp : Correction.Affine.Rigidity.Public.Rows.accepts k (raw k (save X)) a := by
      simpa only [raw,readView_storeTranscript] using passes_prefix k a X (valid k a X hx)
    by_cases h : f (save X) = a
    · simp [h,hp]
    rw [ite_eq_right (fun h' ↦ h h'.2)]
    split <;> norm_num
  simp [probOutput_eq_zero_of_not_mem_support hx]

theorem set_lower {b : ℕ} (hf : TopFits k f b) (hk : 3 ≤ k) :
    density k U * wins k f ≤ Posterior.uniformRate k (setEvent k f U) +
      ((1/2:ℝ)^k / 2 + (1/2:ℝ)^k) + separation k := by
  have ht := (abs_sub_le_iff.mp (Posterior.transfer k (setEvent k f U) hk)).1
  have he := linked_lower k f U hf
  refine le_trans ?_ (add_le_add (he.trans (sub_le_iff_le_add'.mp ht)) le_rfl)
  rw [mean_score,← expectation_const_mul]
  conv_rhs => rhs; rw [← expectation_const ($ᵗ Secret k) (separation k)]
  rw [← expectation_add]
  apply Span.mono_E
  intro a
  have h := (abs_sub_le_iff.mp (separation_bound k a (inSet k f a U) hk)).2
  rw [separate_product k f a U hf] at h
  exact sub_le_iff_le_add'.mp h

theorem restricted_eq (C : Columns k) :
    Posterior.conditional k (setEvent k f U) C =
      if U C then Posterior.chanceOn k f C else 0 := by
  by_cases h : U C
  · simp [Posterior.conditional,Posterior.chanceOn,Posterior.mass,setEvent,h]
  simp [Posterior.conditional,Posterior.mass,setEvent,h,expectation]

theorem set_upper :
    Posterior.uniformRate k (setEvent k f U) ≤ Posterior.success k f := by
  apply Span.mono_E
  intro C
  rw [restricted_eq]
  split
  · exact le_rfl
  exact (Posterior.conditional_bounds k _ C).1

noncomputable def spreadLoss := (1/2:ℝ)^k + (1/2:ℝ)^k + separation k

theorem spread_small : negligible (fun j ↦ ENNReal.ofReal (spreadLoss j)) :=
  negligible_ofReal_add (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
    DiscreteGaussianTail.half_pow_negligible) separation_small

/-- The exceptional set may be chosen after the circuit. -/
theorem posterior_tail {b : ℕ} (hf : TopFits k f b) (hk : 3 ≤ k) (r : ℝ) :
    density k (fun C ↦ Posterior.chanceOn k f C ≤ r) * (wins k f - r) ≤ spreadLoss k := by
  let A := fun C ↦ Posterior.chanceOn k f C ≤ r
  have hu : Posterior.uniformRate k (setEvent k f A) ≤ density k A * r := by
    unfold Posterior.uniformRate density
    rw [mul_comm,← expectation_const_mul]
    apply Span.mono_E
    intro C
    rw [restricted_eq]
    by_cases h : A C
    · rw [ite_eq_left h,ite_eq_left h,mul_one]
      exact h
    simp [h]
  have hl := set_lower k f A hf hk
  change density k A * _ ≤ _
  unfold spreadLoss
  rw [mul_sub]
  linarith only [hl,hu,show 0 ≤ (1/2:ℝ)^k by positivity]

/-- A single inverse-polynomial fraction of the challenges suffices.
The set can depend on the recovery circuit and need not be decidable efficiently. -/
theorem circular_iff_subset (hl : Hard dimension) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, TopFits j (F j) (B.eval j)) →
      ∃ (Q : Polynomial ℕ) (A : ∀ j, Columns j → Prop),
        (∀ᶠ j in Filter.atTop, 1 ≤ ((Q.eval j : ℕ) : ℝ) * density j (A j)) ∧
        negligible (fun j ↦ ENNReal.ofReal
          (Posterior.uniformRate j (setEvent j (F j) (A j)))) := by
  constructor
  · intro hc P F hf
    refine ⟨1,fun _ _ ↦ True,?_,?_⟩
    · filter_upwards with j
      simp [density,expectation_const]
    refine negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (set_upper j _ _)) ?_
    exact (Posterior.circular_iff hl).mp hc P F fun j i ↦
      ((include_top j).series (hf j i)).budget (by omega)
  intro h
  apply (circular_iff_high hl).mpr
  intro P F hf
  obtain ⟨Q,A,hd,hn⟩ := h P F hf
  refine negligible_of_eventuallyLE ?_ (scaled Q (negligible_ofReal_add hn spread_small))
  filter_upwards [hd,Filter.eventually_ge_atTop 3] with j hj hk
  apply ENNReal.ofReal_le_ofReal
  have hw : 0 ≤ wins j (F j) := by
    rw [mean_score]
    unfold expectation
    exact Finset.sum_nonneg fun t _ ↦ mul_nonneg ENNReal.toReal_nonneg (Worst.bounds j _ t).1
  have hh := mul_le_mul_of_nonneg_right hj hw
  rw [one_mul,mul_assoc] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb := set_lower j (F j) (A j) (hf j) hk
  unfold spreadLoss
  linarith only [hb,show 0 ≤ (1/2:ℝ)^j by positivity]

/-- It suffices to cover posterior success on a chosen subset by any ordinary
SIS circuit. There is no condition on the complementary challenges. -/
theorem circular_of_subset_solver (hl : Hard dimension) (hs : UniformSIS)
    (h : ∀ (B : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j, TopFits j (F j) (B.eval j)) →
      ∃ (Q R₀ : Polynomial ℕ) (A : ∀ j, Columns j → Prop)
        (T : SolverFamily) (δ : ℕ → ℝ), MatrixCircuit T ∧
        negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
        ∀ᶠ j in Filter.atTop, 1 ≤ ((Q.eval j : ℕ) : ℝ) * density j (A j) ∧ 0 ≤ δ j ∧
          ∀ C, A j C → Posterior.chanceOn j (F j) C ≤
            ((R₀.eval j : ℕ) : ℝ) * Pr[= true | checkSolution j (T j) C].toReal + δ j) :
    Circular := by
  apply (circular_iff_subset hl).mpr
  intro P F hf
  obtain ⟨Q,R₀,A,T,δ,ht,hd,he⟩ := h P F hf
  refine ⟨Q,A,he.mono (fun _ hj ↦ hj.1),?_⟩
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (scaled R₀ (hs T ht))
    hd)
  filter_upwards [he] with j hj
  apply ENNReal.ofReal_le_ofReal
  unfold Posterior.uniformRate successOn
  rw [PartialSearch.event,← expectation_const_mul]
  conv_rhs => rhs; rw [← expectation_const ($ᵗ Columns j) (δ j)]
  rw [← expectation_add]
  apply Span.mono_E
  intro C
  rw [restricted_eq]
  split
  next hC => exact hj.2.2 C hC
  exact add_nonneg (mul_nonneg (by positivity) ENNReal.toReal_nonneg) hj.2.1

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts.PosteriorSpread
