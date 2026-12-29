import FormalProof4FHE.LWE.GSWOneCircularPhaseTrialsFinite

/-! # Separating the numerical terms and the computational error -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseTrials
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size)

open CleanTrials (depth)

/-! ## Separating the polynomial and exponentially decaying factors -/

section
variable (k : ℕ)
local notation "M" => count k
local notation "W" => width k
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))
local notation "β" => (1/2:ℝ)^width (FreeSet.index k)

noncomputable def error (ε : ℝ) :=
  5*toll + (M:ℝ)*(W*(toll + 4*(ε + 3*β)))

noncomputable def factor (k : ℕ) : ℝ := 4*(count k:ℝ)*width k*(k+1:ℝ)

noncomputable def budget : Polynomial ℕ :=
  4 * rowPolynomial * ((Polynomial.X+1)^2) * (Polynomial.X+1) + 1

theorem eval_budget : ((budget.eval k : ℕ) : ℝ) = factor k + 1 := by
  simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_pow,
    Polynomial.eval_one,Polynomial.eval_ofNat,rowPolynomial_eval]
  unfold factor
  rw [show W = (k+1)^2 by rfl]
  push_cast
  rfl

theorem positive : 0 ≤ factor k := by unfold factor; positivity

theorem error_nonneg {ε : ℝ} (h : 0 ≤ ε) : 0 ≤ error k ε := by
  unfold error IntervalBits.loss Reduction.loss
  positivity

theorem split (n : ℕ) (a ε : ℝ) :
    PhaseTangent.price k n a ε = error k ε + factor k * (2/a + PhaseClipping.radius)^n := by
  unfold PhaseTangent.price FourProbe.cost FourProbe.one PhaseBudget.bill error factor
  push_cast
  ring

end

theorem error_small {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal (error i (ε i))) := by
  have hl := ActiveProducts.loss_small
  have h₁ := scaled (Polynomial.C 3) FreeSet.decay
  have h₂ := scaled (Polynomial.C 4) (negligible_ofReal_add he h₁)
  have h₃ := scaled rowPolynomial (scaled ((Polynomial.X+1)^2) (negligible_ofReal_add hl h₂))
  simpa only [error,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_C,rowPolynomial_eval,Nat.cast_ofNat]
    using! negligible_ofReal_add (scaled (Polynomial.C 5) hl) h₃

theorem recover {f : ℕ → ℝ}
    (h : negligible (fun i ↦ ENNReal.ofReal (f i / (factor i + 1)))) :
    negligible (fun i ↦ ENNReal.ofReal (f i)) := by
  have he (i : ℕ) : ((budget.eval i : ℕ) : ℝ) * (f i / (factor i+1)) = f i := by
    rw [eval_budget,mul_div_cancel₀ _ (by have := positive i; positivity)]
  simpa only [he] using scaled budget h

/-! ## Restoring the score under a uniform size condition -/

section

theorem scaled_price {d t T C r e z A : ℝ} (hd : 0 < d) (ht : 0 ≤ t) (hT : t ≤ T)
    (hc : 0 ≤ C) (h : t*r ≤ 2/d) (he : 0 ≤ e) (hz : 0 ≤ z)
    (ha : A ≤ 2 * (t * (e + C*r)) + (1/d + z)) :
    A/(C+1) ≤ 5/d + (2*T*e + z) := by
  have hu : 0 ≤ T := ht.trans hT
  rw [div_le_iff₀ (by positivity)]
  refine ha.trans ?_
  calc
    _ = (2*t*e + z) + (1/d + 2*C*(t*r)) := by ring
    _ ≤ (2*T*e + z)*(C+1) + (1/d + 2*C*(2/d)) := by
      refine add_le_add ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity)))
      exact (show 2*t*e + z ≤ 2*T*e + z by gcongr).trans
        (le_mul_of_one_le_right (by positivity) (by linarith))
    _ ≤ _ := by
      rw [add_mul (5/d),add_comm _ ((2*T*e+z)*_)]
      refine add_le_add le_rfl ?_
      field_simp
      linarith

section
variable (k : ℕ) {n : ℕ}
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) (noise k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)

theorem priced {b c t : ℕ} {ε a : ℝ} (hu : PhaseGroups.Bound k c ε) (hε : 0 ≤ ε)
    (hk : PhaseBudget.Ready k a) (hn : PhaseBudget.Fits k n)
    {p q d T ρ : ℝ} {F : offer} (hf : Mixture wire F b)
    (hb : StableVertices.BySize k b p ρ F) (hr : depth n b t ≤ c)
    (hq : 0 ≤ q) (hd' : 0 < d) (hh : (n:ℝ) ≤ (1 - q - p)*N) (ht : d ≤ t * q^n)
    (hl : t * (2/a + PhaseClipping.radius)^n ≤ 2/d) (hT : t ≤ T) :
    adv F / (factor k + 1) ≤
      5/d + (2*T * error k ε + (max ρ 0 + IntervalTriangle.baseline k F)) := by
  obtain ⟨B,D,hg,hd,hs,he⟩ := hb
  have hy := finite k hu hk hn hg hd hf (StableVertices.applicable k hs) hr hq hd' hh ht
  rw [split] at hy
  refine scaled_price hd' (Nat.cast_nonneg _) hT (positive k) hl
    (error_nonneg k hε) (by unfold IntervalTriangle.baseline; positivity) ?_
  change |score realView F -
    score (GSWOneCircular.zero (native k) N (publicSamples k) (noise k)) F| ≤ _
  rw [← add_assoc (1/d),← add_assoc]
  exact (abs_sub_le _ (score fair F) _).trans (add_le_add
    (hy.trans (add_le_add le_rfl (add_le_add le_rfl (he.trans (le_max_left _ _)))))
    (abs_sub_comm _ _).le)

end

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseTrials
