import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCarryRate

/-! # The noisy relation bound under the native binary LWE assumption -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem explained_secure (hl : Hard dimension) (P J L : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 1 ≤ i) (H : Builder i) (C : Mixer i) (b : ℕ),
        built i H (P.eval i) → readyMix i C (J.eval i) →
        explainedRate i hk H C b (L.eval i) ≤ ε i := by
  obtain ⟨δ,hδ,hu⟩ := parity_secure hl (relationCost P J)
  refine ⟨_,scaled L hδ,?_⟩
  intro i hk H C b hH hc
  exact explained_bound i hk H C b _ (δ i) (fun d ↦ hu i hk _ (mix_ready i hk H C P J hH hc d))

theorem rangeSize_factor {I J U : Type} [AddCommGroup I] [AddCommGroup J]
    [Fintype I] [Fintype J] [Fintype U] (u : I →+ J) (f : I → U)
    (h : ∀ a b, f a = f b → u a = u b) :
    rangeSize u ≤ Fintype.card U := by
  choose g hg using fun y : u.range ↦ y.property
  refine Fintype.card_le_of_injective (fun y ↦ f (g y)) ?_
  intro y z he
  exact Subtype.ext ((hg y).symm.trans ((h _ _ he).trans (hg z)))

theorem anchor_bound (hk : 1 ≤ k) (C : Relations k) (A : Finset (Edge k))
    (h : ∀ j l, l ∉ A → parityHom k hk (lower k (C j l)) = 0) :
    imageCount k hk C ≤ 2^A.card := by
  let f := fun v : Labels k ↦ fun l : A ↦ parityHom k hk (v l)
  have he : Fintype.card (A → ZMod 2) = 2^A.card := by
    simp [ZMod.card]
  rw [← he]
  apply rangeSize_factor (parityImage k hk C) f
  intro a b hab
  funext j
  simp only [parityImage,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,map_mul]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : l ∈ A
  · exact congrArg (fun z ↦ parityHom k hk (lower k (C j l)) * z) (congrFun hab ⟨l,hl⟩)
  rw [h j l hl,zero_mul,zero_mul]

theorem zero_margin (X : System k) (b : ℕ) :
    marginFits k X 0 b ↔ ∀ j, 2 * (b + spread k (X j).1) < D := by
  have hm (j : Edge k) : mixMasks k X 0 j = (X j).1 := by
    funext i
    simp [mixMasks,mixRow]
  simp [marginFits,hm,loadRow,LatticeCrypto.centeredRepr_eq_valMinAbs]

theorem zero_image (hk : 1 ≤ k) : imageCount k hk 0 ≤ 1 := by
  simpa using anchor_bound k hk 0 ∅ (by simp)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
