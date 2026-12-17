import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAgreement

/-! # Absolute weight required for an exact signed representation of the full cut -/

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

def wholeCut : Rule k := fun s _ ↦ cutBits k s

theorem agreement_mass (a : ι → CutBranch k) (c : ι → ℝ) (X : System k) :
    (∑ s : Secret k, ∑ i, if agreesOn k (a i) X s then |c i| else 0) ≤
      ((N:ℝ)+1) * ∑ i, |c i| := by
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact_mod_cast (show (Finset.univ.filter (agreesOn k (a i) X)).card ≤ N+1 by
    rw [← Fintype.card_subtype]
    exact agreement_count k (a i) X)

theorem exact_cut_mass (a : ι → CutBranch k) (c : ι → ℝ)
    (h : expands k (wholeCut k) a c) :
    (2:ℝ)^N ≤ ((N:ℝ)+1) * ∑ i, |c i| := by
  refine le_trans ?_ (agreement_mass k a c 0)
  have hc : (2:ℝ)^N = ∑ _ : Secret k, (1:ℝ) := by simp [Secret]
  rw [hc]
  apply Finset.sum_le_sum
  intro s _
  have he := h s 0 (fun v ↦ if v = cutBits k s then 1 else 0)
  simp only [wholeCut,ite_true] at he
  rw [← he]
  apply Finset.sum_le_sum
  intro i _
  unfold agreesOn
  split <;> split <;> simp [le_abs_self]

theorem exact_cut_impossible (P L : Polynomial ℕ) :
    ∀ᶠ i in atTop, ¬ represented i (wholeCut i) (P.eval i) (L.eval i) := by
  filter_upwards [eventually_polynomial_lt ((size+1)*L)] with i h
  rintro ⟨ι,inst,a,c,ha,_,hc⟩
  have hu := (exact_cut_mass i a c ha).trans
    (mul_le_mul_of_nonneg_left hc (by positivity))
  have hm : 2^dimension i ≤ (dimension i + 1) * L.eval i := by exact_mod_cast hu
  have hd : i ≤ dimension i := by
    change i ≤ 2*(i+1)^5*1
    have := Nat.le_self_pow (by decide : 5 ≠ 0) (i+1)
    omega
  rw [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,size_eq] at h
  exact h.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans hm)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
