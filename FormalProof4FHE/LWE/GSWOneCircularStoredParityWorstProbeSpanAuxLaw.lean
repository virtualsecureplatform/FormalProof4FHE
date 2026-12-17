import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanAuxiliary

/-! # The ideal and fresh laws for auxiliary columns -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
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

open Restriction
open Tangent.Clique.Direct.MaskCell.Block
variable {r : ℕ}
local notation "D" => r
local notation "H" => Prediction.Bits (D)
local notation "L" => Prediction.Bits (N-D)
local notation "Z" => batch (modulus k) D M W
local notation "T" => BatchTranscript R D M
local notation "J" => Masks (modulus k) (N-D) M
variable (e : Fin r ⊕ Fin (dimension k - r) ≃ Fin (dimension k))
variable (O : Prediction.Bits (dimension k - r) → View k → Bool)

variable (p : Plan k) (f : Guess k)
local notation "Obs" => PublicTest r k

local notation "target" x:arg => known k e (disclose k e (Prod.fst x))
open Filter

variable {s : ℕ} (g : Fin s → Guess k)

noncomputable def auxCols (x : Sample k) := fun i ↦ row k e p (g i) x (origin r)

noncomputable def auxRate := expectation (source k) fun x ↦
  if member (columns k (fun i ↦ row k e p (g i) x (origin r)) (row k e p f x)) (target x) then (1:ℝ) else 0

open Correction.Affine.Digits.Feedback (delta)

theorem aux_eq : auxRate k e p f g = observed k e (auxTest k e p f g) := by
  simp only [auxRate,observed,source,Pair.instanceDraw,Span.bind_E,expectation_pure]
  apply congrArg (expectation _)
  funext t
  rw [SquaredBias.expectation_uniform_eq_sum_div,SquaredBias.expectation_uniform_eq_sum_div]
  refine congrArg (fun z : ℝ ↦ z / _) ?_
  symm
  refine Fintype.sum_equiv (Equiv.addRight (delta k p t)) _ _ fun A ↦ ?_
  apply congrArg (expectation _)
  funext b
  have he (G : Guess k) : row k e p G (t,(A + delta k p t,binaryEmbed t ᵥ* (A + delta k p t) + b)) =
      response k e p G (save (A,binaryEmbed t ᵥ* A + b)) (disclose k e t) := by
    funext z
    simp only [row,response,Basin.translated]
  simp only [auxTest,Equiv.coe_addRight,he]
  rfl

theorem aux_small (hm : length r s + k ≤ N-D) :
    idealRate k (auxTest k e p f g) ≤ (1/2:ℝ)^k := by
  let A := fun Y : Batch k ↦ columns k
    (fun i ↦ response k e p (g i) (save Y) (origin (N-D)) (origin r))
    (response k e p f (save Y) (origin (N-D)))
  have he : idealRate k (auxTest k e p f g) =
      𝔼 Y : Batch k, 𝔼 b : L, if member (A Y) (known k e b) then (1:ℝ) else 0 := by
    unfold idealRate
    conv_rhs => rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro b _
    let τ : Equiv.Perm (Batch k) :=
      Equiv.prodCongr (Equiv.addRight (offset k e p b)) (Equiv.refl _)
    refine Fintype.expect_equiv τ _ _ ?_
    intro Y
    simp only [auxTest,same_list k e p _ Y b]
    rfl
  rw [he,← Finset.expect_const (Finset.univ_nonempty (α := Batch k)) ((1/2:ℝ)^k)]
  refine Finset.expect_le_expect fun Y _ ↦ (count_packed k e (A Y)).trans ?_
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]
  exact pow_le_pow_right₀ (by norm_num) hm

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
