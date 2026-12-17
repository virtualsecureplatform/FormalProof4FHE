import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingMasks

/-! # Simultaneous padding for all secrets and arbitrary hint masks -/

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

def maskBits := N + W*M*N

noncomputable def poolSize (P : Polynomial ℕ) :=
  P * (size + (Polynomial.X+1)^2*rowPolynomial*size + Polynomial.X)

theorem pool_eval (P : Polynomial ℕ) : (poolSize P).eval k = P.eval k * (maskBits k + k) := by
  simp only [poolSize,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,rowPolynomial_eval,size_eq]
  rfl

theorem mask_count :
    Fintype.card (Secret k × Pad k) = 2^(maskBits k) := by
  unfold Pad Secret Bits maskBits
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    ← Nat.card_eq_fintype_card,Matrix.card_matrix,Nat.card_fin,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card,
    show modulus k = 2^W by unfold modulus; rfl,pow_add]
  simp only [← pow_mul]
  ring_nf

variable (p B : ℕ) {m : ℕ}

def covers (U : Fin m → Pad k) :=
  ∀ (s : Secret k) (C : Pad k), ∃ i, ∀ e : Body k, Small k B e →
    1 ≤ (p:ℝ) * localScore k f s (U i + C) e

noncomputable def failure (m : ℕ) :=
  𝔼 U : Fin m → Pad k, if covers k f p B U then (0:ℝ) else 1

theorem outside (ht : (p:ℝ) * tax k B ≤ 1) (U : Fin m → Pad k) :
    (if covers k f p B U then (0:ℝ) else 1) ≤
      ∑ z : Secret k × Pad k, missed k f p z.1 z.2 U := by
  have hn (z : Secret k × Pad k) (_ : z ∈ Finset.univ) :
      0 ≤ missed k f p z.1 z.2 U :=
    Finset.prod_nonneg fun _ _ ↦ by unfold good; split <;> norm_num
  split
  · exact Finset.sum_nonneg hn
  next h =>
    unfold covers at h
    push Not at h
    obtain ⟨s,C,hc⟩ := h
    apply le_trans _ (Finset.single_le_sum hn (Finset.mem_univ (s,C)))
    have he (i) : good k f p s C (U i) = 0 := by
      obtain ⟨e,he,hl⟩ := hc i
      unfold good
      apply ite_eq_right
      have hv := mul_le_mul_of_nonneg_left (local_shift k f s (U i+C) B e he)
        (Nat.cast_nonneg p)
      rw [mul_add] at hv
      linarith
    simp [missed,he]

theorem simultaneous (hs : ∀ s, 3 ≤ (p:ℝ) * score k f s) (ht : (p:ℝ) * tax k B ≤ 1) :
    failure k f p B (p*(maskBits k+k)) ≤ (1/2:ℝ)^k := by
  apply le_trans (Finset.expect_le_expect (s := Finset.univ)
    (fun U _ ↦ outside k f p B ht (m := p*(maskBits k+k)) U))
  rw [Finset.expect_sum_comm]
  refine le_trans (b := ∑ _ : Secret k × Pad k, (1/2:ℝ)^(maskBits k+k)) ?_ ?_
  · apply Finset.sum_le_sum
    intro z _
    exact missed_bound k f p z.1 z.2 (hs z.1) (maskBits k+k)
  rw [Finset.sum_const,Finset.card_univ,mask_count,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    pow_add,← mul_assoc,← mul_pow]
  norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
