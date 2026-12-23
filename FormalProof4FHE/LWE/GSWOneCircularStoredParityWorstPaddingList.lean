import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingTickets

/-! # A decoder list on shifted ordinary LWE batches -/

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

noncomputable def noiseSize (P : Polynomial ℕ) :=
  P * (size + (Polynomial.X+1)^2*rowPolynomial*size + (Polynomial.X+1)^2*rowPolynomial + 1)

theorem noise_eval (P : Polynomial ℕ) :
    (noiseSize P).eval k = P.eval k * (ticketBits k + 1) := by
  simp only [noiseSize,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,rowPolynomial_eval,size_eq]
  rfl

theorem noise_list (p : ℕ) (hp : 0 < p) :
    ∃ v : Fin (p*(ticketBits k+1)) → Body k, ∀ z : Ticket k, ∃ i, admits k f p z (v i) := by
  obtain ⟨v,hv⟩ := shrink_noise k f p hp (p*(ticketBits k+1))
  have hd : (2:ℝ)^ticketBits k * (1 - (p:ℝ)⁻¹)^(p*(ticketBits k+1)) < 1 := by
    have hq : 0 < (p:ℝ) := by exact_mod_cast hp
    have hu : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp)
    have hh := ProbeSpan.miss_decay (inv_nonneg.mpr hq.le) hu p
      (mul_inv_cancel₀ hq.ne').ge
    rw [pow_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hu) _) hh _) (by positivity)) ?_
    rw [pow_succ,← mul_assoc,← mul_pow]
    norm_num
  refine ⟨v,fun z ↦ ?_⟩
  by_contra! h
  have hn := Finset.single_le_sum (f := fun u ↦ ∏ i, lacks k f p u (v i))
    (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by unfold lacks; split <;> norm_num)
    (Finset.mem_univ z)
  have he (i) : lacks k f p z (v i) = 1 := ite_eq_right (h i)
  simp only [he,Finset.prod_const_one] at hn
  exact hd.not_ge (hn.trans hv)

variable {m l : ℕ} (U : Fin m → Pad k) (v : Fin l → Body k)

def runList (b : Fin m → Body k) (H : Batch k) (i : Fin m) (j : Fin l) :=
  f (save (U i + H.1,b i + H.2 + v j))

def robust (B : ℕ) :=
  ∀ (s : Secret k) (H : Batch k), ∃ i, ∀ b : Fin m → Body k,
    Small k B ((b i - binaryEmbed s ᵥ* U i) + (H.2 - (binaryEmbed s ᵥ* H.1 + signal s))) →
      ∃ j, runList k f U v b H i j = s

theorem robust_of_covers (p B : ℕ) (hu : covers k f p B U)
    (hv : ∀ z : Ticket k, ∃ i, admits k f p z (v i)) : robust k f U v B := by
  intro s H
  obtain ⟨i,hi⟩ := hu s H.1
  refine ⟨i,fun b hb ↦ ?_⟩
  let e := (b i - binaryEmbed s ᵥ* U i) + (H.2 - (binaryEmbed s ᵥ* H.1 + signal s))
  obtain ⟨j,hj⟩ := hv (s,U i + H.1,e)
  refine ⟨j,?_⟩
  have he : binaryEmbed s ᵥ* (U i + H.1) + signal s + (e + v j) = b i + H.2 + v j := by
    unfold e
    rw [vecMul_add]
    abel
  unfold runList
  rw [← he]
  exact hj (hi e hb)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
