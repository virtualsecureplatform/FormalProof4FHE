import FormalProof4FHE.LWE.GSWOneCircularDigitBlockChoice

/-! # Signed combinations of tests on different blocks -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitBlock
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open NativeSparse (Tree Random)
open DigitSlice (Observers Noises Secure maskAt)
open IntervalBits (out)
open NativeFixedBody (patch)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open GSWQuadraticPreimageGSW
open NativeHints (address address_pair address_public address_body)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open DigitSlice (Flat face Relevant Needed ActiveBudget coefficient residual)
open DigitOwner (AtRow table)

/-! ## Combining observers that use different blocks -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "S" => StoredParity.Circuit.wires k

local notation "Rows" => Bits (dimension k) → Bits (dimension k) → ℝ

open Extrapolate (score)
open Sketch (accept)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-- Coefficients may have either sign. The sum of their absolute values
is charged, regardless of the number of summands. -/
def Expansion (d n m : ℕ) (f : ViewObserver k) (ε : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (G : I → ViewObserver k),
    (∑ i, |p i|) ≤ m ∧
    (∀ i, Mixture S (G i) n ∧ Eligible k d (G i)) ∧
    ∀ X, |accept (f X) - ∑ i, p i * accept (G i X)| ≤ ε

theorem linear {X I : Type} [Fintype X] [Fintype I] (P : ProbComp X)
    (f : X → ProbComp Bool) (p : I → ℝ) (G : I → X → ProbComp Bool) {ε : ℝ}
    (h : ∀ x, |accept (f x) - ∑ i, p i * accept (G i x)| ≤ ε) :
    |score P f - ∑ i, p i * score P (G i)| ≤ ε := by
  simp only [Fixed.expand,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := I)),← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, Pr[= x | P].toReal * ε := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      simp only [mul_left_comm (p _) (Pr[= x | P].toReal),← Finset.mul_sum,
        ← mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg
    _ = ε := by rw [← Finset.sum_mul,Fixed.total,one_mul]

theorem combine {I : Type} [Fintype I] (p r z : I → ℝ) {m a ε x y : ℝ}
    (hp : (∑ i, |p i|) ≤ m) (ha : 0 ≤ a) (h : ∀ i, |r i - z i| ≤ a)
    (hx : |x - ∑ i, p i * r i| ≤ ε) (hy : |y - ∑ i, p i * z i| ≤ ε) :
    |x - y| ≤ m*a + ε + ε := by
  have hu : |(∑ i, p i * r i) - ∑ i, p i * z i| ≤ m*a := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hp ha)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
  rw [add_comm (m*a) ε]
  rw [abs_sub_comm] at hy
  exact (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans (add_le_add hx hu)) hy)

theorem expand_bound (χ : ProbComp R) (P : Polynomial ℕ) {d m : ℕ} {δ ε : ℝ}
    (hp : Price k χ d ((queryPoly P).eval k) 1 δ) (hδ : 0 ≤ δ)
    (f : ViewObserver k) (h : Expansion k d (P.eval k) m f ε) :
    advantage g N pub χ f ≤ m * (residual k + δ + δ) + ε + ε := by
  obtain ⟨I,hI,p,G,hu,ht,he⟩ := h
  have ha : 0 ≤ residual k + δ + δ := by unfold DigitSlice.residual; positivity
  exact combine p (fun i ↦ score (GSWOneCircular.real g N pub χ) (G i))
    (fun i ↦ score (GSWOneCircular.zero g N pub χ) (G i)) hu ha
    (fun i ↦ bound k χ P hp hδ _ (ht i).1 (ht i).2)
    (linear _ f p G he) (linear _ f p G he)

theorem include_one (d n : ℕ) (f : ViewObserver k) (hf : Mixture S f n)
    (ht : Eligible k d f) : Expansion k d n 1 f 0 := by
  refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ f,by simp,fun _ ↦ ⟨hf,ht⟩,?_⟩
  intro X
  simp

end

/-! ## Security for signed sums and input-dependent choices of block -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

def Parts (D : ℕ → ℕ) (f : Observers) :=
  ∃ (P M : Polynomial ℕ) (ε : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
    ∀ᶠ i in atTop, Expansion i (D i) (P.eval i) (M.eval i) (f i) (ε i)

def Priced (χ : Noises) (D : ℕ → ℕ) :=
  ∀ P : Polynomial ℕ, ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧
      Price i (χ i) (D i) ((queryPoly P).eval i) (Polynomial.eval i 1) (δ i)

theorem family (χ : Noises) (D : ℕ → ℕ) (hp : Priced χ D)
    (f : Observers) (h : Parts D f) : Secure χ f := by
  obtain ⟨P,M,ε,hε,he⟩ := h
  obtain ⟨δ,hδ,ht⟩ := hp P
  have ha := scaled M (negligible_ofReal_add (negligible_ofReal_add DigitSlice.small hδ) hδ)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (negligible_ofReal_add ha hε) hε)
  filter_upwards [he,ht] with i hi hu
  rw [Polynomial.eval_one] at hu
  exact ENNReal.ofReal_le_ofReal (expand_bound i (χ i) P hu.2 hu.1 _ hi)

theorem one (D : ℕ → ℕ) (P : Polynomial ℕ) (f : Observers) (hf : Small f P)
    (h : ∀ᶠ i in atTop, Eligible i (D i) (f i)) : Parts D f := by
  refine ⟨P,1,fun _ ↦ 0,?_,?_⟩
  · simp only [ENNReal.ofReal_zero]
    intro d
    simp only [mul_zero]
    exact tendsto_const_nhds
  filter_upwards [h] with i hi
  rw [Polynomial.eval_one]
  exact include_one i _ _ _ (hf i) hi

theorem available (D : ℕ → ℕ) (P : Polynomial ℕ) (f : Observers) (hf : Small f P)
    (h : ∀ᶠ i in atTop, ∃ (T : Finset (Fin (dimension i))) (w v : ℕ),
      D i ≤ T.card ∧ DigitStream.cost i w v + 2*i ≤ dimension i ∧
        Access i T (out i (f i)) w v) : Parts D f := by
  apply one D P f hf
  filter_upwards [h] with i hi
  obtain ⟨T,w,v,ht,hw,ha⟩ := hi
  exact eligible i T ht hw ha

theorem original (hl : Hard dimension) (f : Observers)
    (h : Parts (fun i ↦ dimension (atRoot i)) f) : Secure fresh f :=
  family fresh _ (fun P ↦ NativeResize.pricing hl (queryPoly P) 1) f h

theorem interval (hl : Hard dimension) :
    ∃ D : ℕ → ℕ, IntervalDepth.Valid D ∧
      ∀ f : Observers, Parts D f → Secure IntervalCover.noise f := by
  obtain ⟨D,h⟩ := IntervalDepth.growing hl
  exact ⟨D,h,family _ D (fun P ↦ h.priced (queryPoly P) 1)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitBlock
