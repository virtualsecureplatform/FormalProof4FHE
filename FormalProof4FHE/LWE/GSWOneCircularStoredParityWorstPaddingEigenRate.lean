import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingEigenCandidate

/-! # Adaptive affine parity matches are rare under ordinary binary LWE alone -/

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
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
local notation "Ix" => Option (Fin N)
local notation "draw" => Pair.instanceDraw N M (narrow k)

def matchesParity (hk : 1 ≤ k) (H : Proposal k) (x : Secret k × Batch k) :=
  parityMatch k hk x.1 (H x.2).1 (H x.2).2

noncomputable def parityRate (hk : 1 ≤ k) (H : Proposal k) :=
  expectation draw (fun x ↦ if matchesParity k hk H x then (1:ℝ) else 0)

theorem parity_rate (hk : 1 ≤ k) (H : Proposal k) :
    parityRate k hk H ≤ ∑ j : Ix, ordinary k (candidate k hk H j) := by
  simp only [ordinary,Plain.score,unpack,readView_storeTranscript]
  rw [← Span.sum_E]
  apply Span.mono_E
  intro x
  split
  · next h =>
      obtain ⟨j,hj⟩ := parity_list k hk (H x.2).1 (H x.2).2 x.1 h
      apply le_trans _ (Finset.single_le_sum (f := fun j : Ix ↦
        (Pr[= x.1 | (pure (candidate k hk H j x.2) : ProbComp (Secret k))]).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ j))
      simp [candidate,hj]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

theorem parity_secure (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i (hk : 1 ≤ i) (H : Proposal i), parityReady i hk H (P.eval i) →
        parityRate i hk H ≤ δ i := by
  choose G hg hm using fun i ↦ best_ordinary i ((eigenCost P).eval i)
  refine ⟨_,scaled (size+1) (ordinary_secure hl (eigenCost P) G hg),?_⟩
  intro i hk H hH
  refine (parity_rate i hk H).trans ?_
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ ↦ hm i _ (candidate_gates i hk H P hH j))).trans ?_
  simp [size_eq]

noncomputable def listRate (hk : 1 ≤ k) (H : Fin m → Proposal k) :=
  expectation draw (fun x ↦ if ∃ j, matchesParity k hk (H j) x then (1:ℝ) else 0)

theorem list_rate (hk : 1 ≤ k) (H : Fin m → Proposal k) :
    listRate k hk H ≤ ∑ j, parityRate k hk (H j) := by
  unfold parityRate
  rw [← Span.sum_E]
  apply Span.mono_E
  intro x
  have hn (j : Fin m) (_ : j ∈ Finset.univ) :
      0 ≤ if matchesParity k hk (H j) x then (1:ℝ) else 0 := by split <;> norm_num
  split
  · next h =>
      obtain ⟨j,hj⟩ := h
      simpa only [ite_eq_left hj] using Finset.single_le_sum hn (Finset.mem_univ j)
  exact Finset.sum_nonneg hn

theorem parity_list_secure (hl : Hard dimension) (P L : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ i (hk : 1 ≤ i) (H : Fin (L.eval i) → Proposal i),
        (∀ j, parityReady i hk (H j) (P.eval i)) → listRate i hk H ≤ δ i := by
  obtain ⟨δ,hδ,hu⟩ := parity_secure hl P
  refine ⟨_,scaled L hδ,?_⟩
  intro i hk H hH
  exact (list_rate i hk H).trans ((Finset.sum_le_sum (s := Finset.univ)
    (fun j _ ↦ hu i hk _ (hH j))).trans (by simp))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
