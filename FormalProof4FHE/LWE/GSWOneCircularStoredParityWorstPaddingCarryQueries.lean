import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCarryFamily

/-! # Adaptive noisy corrections with unrestricted reuse of ordinary rows -/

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

local notation "draw" => Pair.instanceDraw N M (narrow k)

def shiftOracle (hk : 3 ≤ k) (b : ℕ) (x : Secret k × Batch k) (Y₀ : System k) :=
  ∃ slot : Edge k → Fin M, consistent k x.1 (translated k hk slot x.2 Y₀) b

theorem shift_consistent (hk : 3 ≤ k) (b : ℕ) (x : Secret k × Batch k) (hx : x ∈ support draw)
    (Y₀ : System k) (h : shiftOracle k hk b x Y₀) :
    consistent k x.1 Y₀ (b + narrowPrecision k) := by
  rcases x with ⟨s,X⟩
  simp only [Pair.instanceDraw,mem_support_bind_iff,support_pure,
    Set.mem_singleton_iff,Prod.mk.injEq] at hx
  obtain ⟨s₁,_,A,_,e,he,rfl,rfl⟩ := hx
  obtain ⟨slot,hs⟩ := h
  intro j
  have hj := hs j
  simp only [translated,sample_shift] at hj
  have ht := (trim_norm k hk (e (slot j))).trans (narrow_support_bound k _
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he (slot j)))
  have hh := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add hj ht)
  rwa [add_sub_cancel_left] at hh

def outsideRelations (hk : 3 ≤ k) (b m : ℕ) (A : QueryPlan k) {t : ℕ} (C : Fin t → Mixer k)
    (x : Secret k × Batch k) :=
  ∃ j, shiftOracle k hk b x (deniedPath k A t j x.2) ∧
    ¬explained k (by omega) (deniedPath k A t j) (C j) (b+narrowPrecision k) m x.2

noncomputable def outsideRate (hk : 3 ≤ k) (b m : ℕ) (A : QueryPlan k) {t : ℕ}
    (C : Fin t → Mixer k) :=
  expectation draw (fun x ↦ if outsideRelations k hk b m A C x then (1:ℝ) else 0)

theorem shift_rate (hk : 3 ≤ k) (b m : ℕ) (A : QueryPlan k) {t : ℕ} (C : Fin t → Mixer k) :
    transcriptRate k A t (shiftOracle k hk b) ≤ outsideRate k hk b m A C +
      ∑ j, explainedRate k (by omega) (deniedPath k A t j) (C j) (b+narrowPrecision k) m := by
  unfold transcriptRate outsideRate explainedRate
  rw [← Span.sum_E,← expectation_add]
  unfold expectation
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ support draw
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    let q := fun j : Fin t ↦ consistent k x.1 (deniedPath k A t j x.2) (b+narrowPrecision k) ∧
      explained k (by omega) (deniedPath k A t j) (C j) (b+narrowPrecision k) m x.2
    have hn (j : Fin t) (_ : j ∈ Finset.univ) : 0 ≤ if q j then (1:ℝ) else 0 := by
      split <;> norm_num
    by_cases ho : outsideRelations k hk b m A C x
    · rw [ite_eq_left ho]
      refine le_trans (b := (1:ℝ)) ?_ (le_add_of_nonneg_right (Finset.sum_nonneg hn))
      split <;> norm_num
    rw [ite_eq_right ho,zero_add]
    by_cases hh : ∃ j, shiftOracle k hk b x (deniedPath k A t j x.2)
    · obtain ⟨j,hj⟩ := hh
      have hq : q j := ⟨shift_consistent k hk b x hx _ hj,
        Classical.byContradiction fun h ↦ ho ⟨j,hj,h⟩⟩
      refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ j))
      rw [ite_eq_left hq]
      split <;> norm_num
    rw [ite_eq_left (denied_transcript k A x.2 _ (not_exists.mp hh))]
    exact Finset.sum_nonneg hn
  simp [probOutput_eq_zero_of_not_mem_support hx]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
