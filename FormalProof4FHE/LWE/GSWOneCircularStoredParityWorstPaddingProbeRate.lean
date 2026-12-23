import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingProbeRows

/-! # Agreement of public queries with and without product labels -/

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

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

open IntervalCover.Circuit.Gates.Decode (unpack)
local notation "draw" => Pair.instanceDraw N M (narrow k)
variable (hk : 3 ≤ k) (slot : Slots k) (F : System k → Bool) (j : Edge k)

noncomputable def probeCharge (h₃ : 3 ≤ k) (r : Slots k) (G : System k → Bool)
    (p : Picks k) (b : ℕ) (X : Batch k) :=
  if recognizes k G p b (restrictMasks k p (selected k h₃ r X.1)) then (0:ℝ) else 1

theorem probe_mean (p : Picks k) (b : ℕ) :
    expectation draw (fun x ↦ probeCharge k hk slot F p b x.2) = recognitionRisk k F p b := by
  simp only [Pair.instanceDraw,Span.bind_E,expectation_pure,probeCharge]
  have ht (A : Pad k) := expectation_const (ProbComp.sampleIID M (narrow k))
    (if recognizes k F p b (restrictMasks k p (selected k hk slot A)) then (0:ℝ) else 1)
  simp_rw [ht]
  rw [expectation_const,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact (selected_uniform k hk slot (fun C ↦ if recognizes k F p b (restrictMasks k p C)
    then (0:ℝ) else 1)).trans (restrict_uniform k p (fun A ↦ if recognizes k F p b A
      then (0:ℝ) else 1))

noncomputable def predicted (h₃ : 3 ≤ k) (r : Slots k) (G : System k → Bool)
    (t : Edge k) (H : Batch k → Secret k) :=
  expectation draw (fun x ↦ if H x.2 =
      readBits k G t (translated k h₃ r x.2 (trueShift k x.1)) then (1:ℝ) else 0)

theorem prediction_bound (H : Batch k → Secret k) (p : Picks k) (b : ℕ) (hb : narrowPrecision k ≤ b) :
    predicted k hk slot F j H ≤
      ordinary k H + recognitionRisk k F p b := by
  rw [← probe_mean k hk slot F,ordinary,Plain.score,predicted,← expectation_add]
  unfold expectation
  apply Finset.sum_le_sum
  rintro ⟨s,X⟩ _
  by_cases h : (s,X) ∈ support draw
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    simp only [Pair.instanceDraw,mem_support_bind_iff,support_pure,
      Set.mem_singleton_iff,Prod.mk.injEq] at h
    obtain ⟨s₁,_,A,_,e,hx,rfl,rfl⟩ := h
    simp only [probeCharge,unpack,readView_storeTranscript]
    by_cases hg : recognizes k F p b (restrictMasks k p (selected k hk slot A))
    · have he : ∀ t : Edge k, (mag (trim k hk (e (slot t)))).natAbs ≤ b := by
        intro t
        exact (trim_norm k hk _).trans ((narrow_support_bound k _
          (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e hx (slot t))).trans hb)
      rw [ite_eq_left hg,add_zero,translated_form,read_correct k (by omega) F p _ b hg s _ he j]
      split
      · next hy => rw [hy]; simp
      exact ENNReal.toReal_nonneg
    rw [ite_eq_right hg]
    split
    · exact le_add_of_nonneg_left ENNReal.toReal_nonneg
    positivity
  simp [probOutput_eq_zero_of_not_mem_support h]

noncomputable def queryAgreement (h₃ : 3 ≤ k) (r : Slots k) (G : System k → Bool) (t : Edge k) :=
  predicted k h₃ r G t (readBits k G t ∘ unlabelled k h₃ r)

theorem agreement_bound (p : Picks k) (b : ℕ) (hb : narrowPrecision k ≤ b) :
    queryAgreement k hk slot F j ≤
      ordinary k (readBits k F j ∘ unlabelled k hk slot) + recognitionRisk k F p b :=
  prediction_bound k hk slot F j (readBits k F j ∘ unlabelled k hk slot) p b hb

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
