import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingPool

/-! # A fixed noise list for every productive mask and residual -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (sum_expect)

variable (p : ℕ)

abbrev Ticket := Secret k × Pad k × Body k

def admits (z : Ticket k) (d : Body k) :=
  1 ≤ (p:ℝ) * localScore k f z.1 z.2.1 z.2.2 → correct k f z.1 z.2.1 (z.2.2 + d)

noncomputable def lacks (z : Ticket k) (d : Body k) : ℝ :=
  if admits k f p z d then 0 else 1

local notation "coins" => ProbComp.sampleIID M (fresh k)

theorem average_lacks (hp : 0 < p) (z : Ticket k) :
    expectation coins (lacks k f p z) ≤ 1 - (p:ℝ)⁻¹ := by
  by_cases hz : 1 ≤ (p:ℝ) * localScore k f z.1 z.2.1 z.2.2
  · have h : expectation coins (lacks k f p z) + localScore k f z.1 z.2.1 z.2.2 = 1 := by
      rw [localScore,← expectation_add]
      conv_rhs => rw [← expectation_const coins (1:ℝ)]
      apply congrArg (expectation _)
      funext d
      simp only [lacks,admits,hz,true_implies]
      split <;> norm_num
    have hl : (p:ℝ)⁻¹ ≤ localScore k f z.1 z.2.1 z.2.2 := by
      rw [← one_div,div_le_iff₀ (by positivity),mul_comm]
      exact hz
    linarith
  have he : lacks k f p z = fun _ ↦ 0 := by funext d; simp [lacks,admits,hz]
  rw [he,expectation_const]
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hp))

def ticketBits := maskBits k + W*M

theorem ticket_count : Fintype.card (Ticket k) = 2^ticketBits k := by
  unfold Ticket ticketBits
  rw [pow_add,← mask_count,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,mul_assoc]
  congr 2
  unfold Body
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,show modulus k = 2^W by unfold modulus; rfl,pow_mul]

theorem shrink_noise (hp : 0 < p) (m : ℕ) :
    ∃ v : Fin m → Body k, (∑ z, ∏ i, lacks k f p z (v i)) ≤
      (2:ℝ)^ticketBits k * (1 - (p:ℝ)⁻¹)^m := by
  induction m with
  | zero =>
    refine ⟨fun i ↦ i.elim0,?_⟩
    simp only [Finset.univ_eq_empty,Finset.prod_empty,Finset.sum_const,
      Finset.card_univ,ticket_count,nsmul_eq_mul,mul_one,pow_zero,Nat.cast_pow,Nat.cast_ofNat,
      le_refl]
  | succ m ih =>
    obtain ⟨v,hv⟩ := ih
    let a := fun z ↦ ∏ i, lacks k f p z (v i)
    let g := fun t ↦ ∑ z, lacks k f p z t * a z
    obtain ⟨t,_,ht⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
    refine ⟨Fin.cons t v,?_⟩
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,pow_succ,← mul_assoc]
    have hr : 0 ≤ 1 - (p:ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hp))
    refine le_trans (b := expectation coins g) ?_ ?_
    · change g t ≤ _
      conv_lhs => rw [← expectation_const coins (g t)]
      exact Span.mono_E _ fun u ↦ ht u (Finset.mem_univ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hv hr)
    unfold g
    rw [sum_expect,Finset.sum_mul]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    simp_rw [mul_comm (lacks k f p u _) (a u),expectation_const_mul]
    apply mul_le_mul_of_nonneg_left (average_lacks k f p hp u)
    exact Finset.prod_nonneg fun _ _ ↦ by unfold lacks; split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
