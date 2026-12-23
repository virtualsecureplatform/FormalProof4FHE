import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanArrange

/-! # Sparse third differences cannot accompany genuine recovery -/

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

open Restriction Extrapolate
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
variable (d : ℕ)
local notation "I" => Subtype (fun i ↦ i ∈ probes r d)

noncomputable def onBlock (A : Finset (Fin N)) (x : Sample k) : ℝ :=
  if successful k p f x ∧ clean (Basin.update k p f x) A then 1 else 0

noncomputable def thin (m : ℕ) (x : Sample k) : ℝ :=
  if successful k p f x ∧ sparse (Basin.update k p f x) m then 1 else 0

theorem thin_bound (m : ℕ) (x : Sample k) :
    ((blocks N m).card:ℝ) * thin k p f m x ≤
      2 * ∑ A ∈ blocks N m, onBlock k p f A x := by
  unfold thin
  split
  next h =>
    simp only [onBlock,h.1,true_and,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast many_clean _ m h.2
  rw [mul_zero]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by unfold onBlock; split <;> norm_num)

theorem best (m : ℕ) (hm : m ≤ N) :
    ∃ a : Order m k, expectation (source k) (thin k p f m) ≤ 2 * lowWins k a p f 2 := by
  have hb : 0 < (blocks N m).card := (block_count N m).symm ▸ Nat.choose_pos hm
  obtain ⟨A,hA,ha⟩ := Finset.exists_max_image (blocks N m)
    (fun A ↦ expectation (source k) (onBlock k p f A)) (Finset.card_pos.mp hb)
  obtain ⟨a,hi,ho⟩ := arrange k A (Finset.mem_powersetCard.mp hA).2
  refine ⟨a,?_⟩
  have hc : expectation (source k) (onBlock k p f A) ≤ lowWins k a p f 2 := by
    apply Span.mono_E
    intro x
    unfold onBlock
    split
    next h => rw [ite_eq_left (And.intro h.1 (quadratic_on k a p f A hi ho x h.2))]
    split <;> norm_num
  have hx := Span.mono_E (source k) (thin_bound k p f m)
  rw [expectation_const_mul,expectation_const_mul] at hx
  have he : (expectation (source k) fun x ↦ ∑ U ∈ blocks N m, onBlock k p f U x) =
      ∑ U ∈ blocks N m, expectation (source k) (onBlock k p f U) := by
    simp only [expectation,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he] at hx
  have hs := Finset.sum_le_sum (fun U hU ↦ (ha U hU).trans hc)
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hb)
  rw [mul_left_comm _ (2:ℝ)]
  exact hx.trans (mul_le_mul_of_nonneg_left hs (by norm_num))

noncomputable def sparseWins := expectation (source k) (thin k p f (quadraticDim k))

theorem sparse_secure (hl : Hard quadraticDim)
    (F : ∀ i, Guess i) (plan : ∀ i, Plan i) (P : Polynomial ℕ)
    (hf : ∀ i j, Builds (StoredParity.Circuit.wires i) {fun v ↦ F i v j} (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (sparseWins i (plan i) (F i))) := by
  choose E he using fun i ↦ best i (plan i) (F i) (quadraticDim i) (quadratic_fits i)
  have h := quadratic_secure F plan P hf hl E
  refine negligible_of_le ?_ (negligible_ofReal_add h h)
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [← two_mul]
  exact he i

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
