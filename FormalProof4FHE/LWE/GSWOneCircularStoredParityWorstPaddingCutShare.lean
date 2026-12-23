import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMass

/-! # Pointwise agreement of represented rules with the genuine cut -/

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

variable {ι : Type} [Fintype ι]

noncomputable def cutShare (R₁ : Rule k) (X : System k) : ℝ :=
  𝔼 s : Secret k, if R₁ s X = cutBits k s then (1:ℝ) else 0

theorem cut_share_bound (R₁ : Rule k) (X : System k) (a : ι → CutBranch k) (c : ι → ℝ)
    (h : expands k R₁ a c) :
    cutShare k R₁ X ≤ (((N:ℝ)+1) * ∑ i, |c i|) / 2^N := by
  rw [cutShare,Fintype.expect_eq_sum_div_card]
  have hc : (Fintype.card (Secret k) : ℝ) = 2^N := by simp [Secret]
  rw [hc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (agreement_mass k a c X)
  apply Finset.sum_le_sum
  intro s _
  have he := h s X (fun v ↦ if v = cutBits k s then 1 else 0)
  rw [← he]
  apply Finset.sum_le_sum
  intro i _
  unfold agreesOn
  split <;> split <;> simp [le_abs_self]

theorem represented_cut_share (P L Q : Polynomial ℕ) :
    ∀ᶠ i in atTop, ∀ (R₁ : Rule i) (X : System i),
      represented i R₁ (P.eval i) (L.eval i) →
      ((Q.eval i : ℕ) : ℝ) * cutShare i R₁ X < 1 := by
  filter_upwards [eventually_polynomial_lt (Q*((size+1)*L))] with i h
  rintro R₁ X ⟨ι,inst,a,c,ha,_,hc⟩
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (cut_share_bound i R₁ X a c ha)
    (Nat.cast_nonneg _)) ?_
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc (by positivity)) (Nat.cast_nonneg _)) ?_
  have hd : i ≤ dimension i := by
    change i ≤ 2*(i+1)^5*1
    have := Nat.le_self_pow (by decide : 5 ≠ 0) (i+1)
    omega
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,size_eq] at h
  exact_mod_cast h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hd)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
