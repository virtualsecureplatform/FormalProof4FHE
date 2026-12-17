import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanLayouts

/-! # Recovery with few covered layouts -/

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

variable {ι : Type} [Fintype ι] (layouts : ι → Order r k) (plans : ι → Plan k)

theorem rare_excludes (a b : ℕ) (x : Sample k)
    (hx : (b:ℝ) * fraction k f layouts plans a x < 1)
    (hb : Fintype.card ι ≤ b) (j : ι) :
    ¬ covered k (layouts j) (plans j) f a x := by
  intro hc
  let g := fun i ↦ if covered k (layouts i) (plans i) f a x then (1:ℝ) else 0
  have hg (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ g i := by unfold g; split <;> norm_num
  have ht := Finset.single_le_sum hg (Finset.mem_univ j)
  rw [show g j = 1 by simp [g,hc]] at ht
  have : Nonempty ι := ⟨j⟩
  have hh : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  apply hx.not_ge
  change 1 ≤ (b:ℝ) * 𝔼 i, g i
  rw [Fintype.expect_eq_sum_div_card,← mul_div_assoc,le_div_iff₀ hh,one_mul]
  exact (show (Fintype.card ι:ℝ) ≤ b by exact_mod_cast hb).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) ht)

noncomputable def rareWins (a b : ℕ) := expectation (source k) fun x ↦
  if (successful k p f x ∧ ¬sparse (Basin.update k p f x) (quadraticDim k)) ∧
    (b:ℝ) * fraction k f layouts plans a x < 1 then (1:ℝ) else 0

theorem rare_compare (a b : ℕ) :
    rareWins k p f layouts plans a b ≤ denseWins k p f ∧
    denseWins k p f ≤ rareWins k p f layouts plans a b + frequent k f layouts plans a b := by
  unfold rareWins denseWins frequent
  rw [← expectation_add]
  constructor <;> apply Span.mono_E <;> intro x <;>
    by_cases h : (b:ℝ) * fraction k f layouts plans a x < 1 <;>
    simp [h,← not_lt] <;> split <;> norm_num

variable {ιs : ℕ → Type} [∀ i, Fintype (ιs i)] [∀ i, Nonempty (ιs i)]
  (E : ∀ i, ιs i → Order (quadraticDim i) i) (U : ∀ i, ιs i → Plan i)
  (plan : ∀ i, Plan i) (A T₀ : Polynomial ℕ)

theorem circular_iff_rare (hl : Hard quadraticDim) :
    Circular ↔ ∀ (P : Polynomial ℕ) (G : ∀ i, Guess i),
      (∀ i j, Builds (StoredParity.Circuit.wires i) {fun v ↦ G i v j} (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal
        (rareWins i (plan i) (G i) (E i) (U i) (A.eval i) (T₀.eval i))) := by
  rw [circular_iff_dense hl plan]
  constructor
  · intro h Q G hg
    exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal
      (rare_compare i _ _ (E i) (U i) (A.eval i) (T₀.eval i)).1) (h Q G hg)
  intro h Q G hg
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal
    (rare_compare i _ _ (E i) (U i) (A.eval i) (T₀.eval i)).2)
    (negligible_ofReal_add (h Q G hg) (frequent_secure E U hl exterior_room Q A T₀ G hg))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
