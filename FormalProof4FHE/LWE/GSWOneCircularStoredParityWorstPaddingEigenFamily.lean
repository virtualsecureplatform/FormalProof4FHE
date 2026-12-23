import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingEigenOracle

/-! # Binary LWE bounds adaptive parity and completion queries -/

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

local notation "draw" => Pair.instanceDraw N M (narrow k)

theorem public_rate (hk : 3 ≤ k) (r : Slots k) (A : QueryPlan k) (m : ℕ)
    (F : System k → Bool) (p : Picks k) :
    transcriptRate k A m (fun x ↦ publicOracle k hk r F x.2) ≤
      listRate k (by omega) (fun j ↦ asProposal k hk r (deniedPath k A m j)) +
        recognitionRisk k F p (narrowPrecision k) := by
  rw [← probe_mean k hk r F,transcriptRate,listRate,← expectation_add]
  unfold expectation
  apply Finset.sum_le_sum
  rintro ⟨s,X⟩ _
  by_cases h : (s,X) ∈ support draw
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    simp only [Pair.instanceDraw,mem_support_bind_iff,support_pure,
      Set.mem_singleton_iff,Prod.mk.injEq] at h
    obtain ⟨s₁,_,B,_,e,hx,rfl,rfl⟩ := h
    have he : ∀ t, (mag (e t)).natAbs ≤ narrowPrecision k :=
      fun t ↦ narrow_support_bound k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply
        _ _ e hx t)
    simp only [probeCharge]
    by_cases hg : recognizes k F p (narrowPrecision k) (restrictMasks k p (selected k hk r B))
    · rw [ite_eq_left hg,add_zero]
      let X₀ := (B,binaryEmbed s ᵥ* B + e)
      by_cases hp : ∃ j, matchesParity k (by omega) (asProposal k hk r (deniedPath k A m j)) (s,X₀)
      · rw [ite_eq_left hp]
        split <;> norm_num
      have ht : ∀ i, ¬publicOracle k hk r F X₀ (deniedPath k A m i X₀) :=
        fun i hi' ↦ hp ⟨i,public_implies_parity k hk r F p s B e he hg _ hi'⟩
      rw [ite_eq_left (denied_transcript k A X₀ _ ht),ite_eq_right hp]
    rw [ite_eq_right hg]
    split <;> split <;> norm_num
  simp [probOutput_eq_zero_of_not_mem_support h]

theorem oracle_secure (hl : Hard dimension) (P L : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i (hk : 3 ≤ i) (r : Slots i) (A : QueryPlan i),
        (∀ j, built i (deniedPath i A (L.eval i) j) (P.eval i)) →
        transcriptRate i A (L.eval i) (parityOracle i hk r) ≤ δ i ∧
        ∀ (F : System i → Bool) (p : Picks i),
          transcriptRate i A (L.eval i) (fun x ↦ publicOracle i hk r F x.2) ≤
            δ i + recognitionRisk i F p (narrowPrecision i) := by
  obtain ⟨δ,hδ,hu⟩ := parity_list_secure hl (changeCost P) L
  refine ⟨δ,hδ,?_⟩
  intro i hk r A hA
  have hs := hu i (by omega) (fun j ↦ asProposal i hk r (deniedPath i A (L.eval i) j))
    (fun j ↦ changes_ready i hk r _ P (hA j))
  exact ⟨(oracle_bound i hk r A _).trans hs,fun F p ↦
    (public_rate i hk r A _ F p).trans (add_le_add hs le_rfl)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
