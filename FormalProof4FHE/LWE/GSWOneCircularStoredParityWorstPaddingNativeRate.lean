import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingNativeProjection

/-! # Adaptive approximate equations on an ordinary binary LWE input -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

open IntervalCover.Circuit.Gates.Decode (unpack)
local notation "draw" => Pair.instanceDraw N M (narrow k)

abbrev Builder := Batch k → System k

def supply (F : Builder k) (X : Batch k) : ShortInput k :=
  (initialBatch k X,topBatch k (F X))

noncomputable def hitRate (F : Builder k) (b : ℕ) :=
  expectation draw (fun x ↦ if consistent k x.1 (F x.2) b then (1:ℝ) else 0)

noncomputable def chargeMask (g : ShortSolver k) (b : ℕ) (X : Batch k) :=
  if succeeds k g b (initial k X.1) then (0:ℝ) else 1

theorem charge_mean (g : ShortSolver k) (b : ℕ) :
    expectation draw (fun x ↦ chargeMask k g b x.2) = shortRisk k g b := by
  simp only [Pair.instanceDraw,Span.bind_E,expectation_pure,chargeMask]
  have ht (A : Pad k) := expectation_const (ProbComp.sampleIID M (narrow k))
    (if succeeds k g b (initial k A) then (0:ℝ) else 1)
  simp_rw [ht]
  rw [expectation_const]
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact initial_uniform k (fun A ↦ if succeeds k g b A then (0:ℝ) else 1)

theorem hit_bound (g : ShortSolver k) (F : Builder k) (b t : ℕ)
    (hb : b+N+1 ≤ t) (he : narrowPrecision k ≤ t) :
    hitRate k F b ≤ ordinary k (g ∘ supply k F) + shortRisk k g t := by
  rw [← charge_mean,ordinary,Plain.score,hitRate,← expectation_add]
  unfold expectation
  apply Finset.sum_le_sum
  rintro ⟨s,X⟩ _
  by_cases h : (s,X) ∈ support draw
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    simp only [Pair.instanceDraw,mem_support_bind_iff,support_pure,
      Set.mem_singleton_iff,Prod.mk.injEq] at h
    obtain ⟨s₁,_,A,_,e,hx,rfl,rfl⟩ := h
    simp only [chargeMask,unpack,readView_storeTranscript,Function.comp_apply]
    by_cases hg : succeeds k g t (initial k A)
    · rw [ite_eq_left hg,add_zero]
      split
      · next hy =>
          have hz : g (supply k F (A,binaryEmbed s ᵥ* A + e)) = s := by
            rw [supply,initial_real]
            apply hg s
            · intro j
              exact (initial_noise k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply
                _ _ e hx (prefixIndex k j))).trans he
            intro j
            exact (top_valid k s _ b hy j).trans hb
          rw [hz]
          simp
      exact ENNReal.toReal_nonneg
    rw [ite_eq_right hg]
    split
    · exact le_add_of_nonneg_left ENNReal.toReal_nonneg
    positivity
  simp [probOutput_eq_zero_of_not_mem_support h]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
