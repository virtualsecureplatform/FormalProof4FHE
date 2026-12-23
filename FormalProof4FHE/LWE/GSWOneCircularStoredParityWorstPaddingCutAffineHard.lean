import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAffineBox

/-! # Ordinary binary LWE bounds recovery with wide uniform errors -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {q : ℕ} [NeZero q]

private theorem commute_basic {α β : Type} [Fintype α] [Fintype β]
    (P : ProbComp α) (Q : ProbComp β) (F : α → β → ℝ) :
    expectation P (fun x ↦ expectation Q (F x)) =
      expectation Q (fun y ↦ expectation P (fun x ↦ F x y)) := by
  simp only [expectation,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_left_comm _ _ _

theorem basic_event_transfer (hk : 3 ≤ k) (a : Slots k) (r : ℕ) (G : Secret k → System k → Prop) :
    Disclosure.Selective.Counts.share E₀ r (narrowPrecision k+0) *
      (𝔼 s : Secret k, 𝔼 A, 𝔼 x, flag (G s (basicRows k A s (fun j ↦ (integerBox k r x j : T))))) ≤
    expectation (boxLaw k (r+(narrowPrecision k+0))) (fun x ↦
      rowMean k hk a (fun s e A ↦ flag (G s (basicRows k A s (e + unpackBox k x))))) := by
  have heq : (𝔼 s : Secret k, 𝔼 A, 𝔼 x, flag (G s (basicRows k A s
        (fun j ↦ (integerBox k r x j : T))))) =
      expectation ($ᵗ Secret k) (fun s ↦ 𝔼 A, expectation (boxLaw k r) (fun x ↦
        flag (G s (basicRows k A s (unpackBox k x))))) := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
    apply Finset.expect_congr rfl
    intro s _
    apply Finset.expect_congr rfl
    intro A _
    exact integer_law k r (fun e ↦ flag (G s (basicRows k A s e)))
  rw [heq]
  unfold rowMean
  rw [commute_basic,← expectation_const_mul]
  apply Span.mono_E
  intro s
  rw [commute_basic,Finset.mul_expect]
  refine le_trans (expectation_const (ProbComp.sampleIID (count k) (narrow k)) _).symm.le ?_
  unfold expectation
  apply Finset.sum_le_sum
  intro e _
  by_cases he : e ∈ support (ProbComp.sampleIID (count k) (narrow k))
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    simp only [Finset.mul_expect]
    rw [← Finset.expect_sum_comm]
    apply Finset.expect_le_expect
    intro A _
    have hz : inBox k 0 0 := by
      intro j
      simpa using (centeredRepr_natCast_natAbs_le (q := D*D) 0)
    have hb : inBox k (narrowPrecision k) (rowNoise k hk a e) := by
      intro j
      exact (trim_norm k hk _).trans (narrow_support_bound k _
        (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he (a j)))
    have ht := box_slice k r 0 _ _ hb hz (fun x ↦ flag (G s (basicRows k A s x)))
      (by intro x; unfold flag; split <;> norm_num)
    simpa only [zero_add,expectation] using ht
  simp [probOutput_eq_zero_of_not_mem_support he]

theorem basic_transfer (hk : 3 ≤ k) (a : Slots k) (r : ℕ) (g : System k → Secret k) :
    Disclosure.Selective.Counts.share E₀ r (narrowPrecision k+0) * basicHit k r g ≤
    expectation (boxLaw k (r+(narrowPrecision k+0))) (fun x ↦
      rowMean k hk a (fun s e A ↦ flag (g (basicRows k A s (e + unpackBox k x)) = s))) :=
  basic_event_transfer k hk a r (fun s X ↦ g X = s)

set_option maxHeartbeats 500000 in
theorem basic_hard (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (b : ℕ) (g : System i → Secret i),
        2*Fintype.card (Edge i)*narrowPrecision i ≤ b →
        (∀ o, Builds (systemWires i) {fun X ↦ g X o} (J.eval i)) →
        basicHit i b g ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := plain_list_hard hl (injectCost+J) 1
  refine ⟨_,scaled 2 hε,?_⟩
  filter_upwards [h,eventually_ge_atTop 3] with i hi' hk
  intro b g hb hg
  obtain ⟨a⟩ := slots_exist i
  have hn : 0 ≤ basicHit i b g := by
    unfold basicHit
    apply Finset.expect_nonneg
    intro s _
    apply Finset.expect_nonneg
    intro A _
    apply Finset.expect_nonneg
    intro x _
    unfold flag
    split <;> norm_num
  have hu := mul_le_mul_of_nonneg_right (box_share i b (narrowPrecision i+0) hb) hn
  rw [one_mul,mul_assoc] at hu
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  refine hu.trans (mul_le_mul_of_nonneg_left ((basic_transfer i hk a b g).trans ?_)
    (by norm_num))
  refine le_trans ?_ (expectation_const (boxLaw i (b+(narrowPrecision i+0))) (ε i)).le
  apply Span.mono_E
  intro x
  let Y := rowFix i (unpackBox i x)
  have ht := hi' hk a (fun _ ↦ g ∘ addRows i Y) (by
    intro _ o
    rw [Polynomial.eval_add]
    simpa only [pull,Set.image_singleton] using!
      (add_rows_gates i (by omega) Y).series ((hg o).subst (addRows i Y)))
  have hex (P : Prop) : (∃ _ : Fin ((1 : Polynomial ℕ).eval i), P) ↔ P := by
    rw [Polynomial.eval_one]
    simp
  simp only [labelRecovery,Function.comp_apply,hex] at ht
  simp only [basic_add]
  exact ht

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
