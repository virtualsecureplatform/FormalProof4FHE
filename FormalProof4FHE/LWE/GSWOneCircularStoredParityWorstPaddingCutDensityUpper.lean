import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAffineHard

/-! # One-sided decision comparison with all mask and body words uniform -/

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

noncomputable def density {α : Type} [Fintype α] (F : α → Bool) :=
  𝔼 X, flag (F X = true)

noncomputable def basicAccept (b : ℕ) (F : System k → Bool) :=
  𝔼 s : Secret k, 𝔼 A, 𝔼 x, flag
    (F (basicRows k A s (fun j ↦ (integerBox k b x j : T))) = true)

theorem density_add_rows (Y : System k) (F : System k → Bool) :
    uniformMean k (F ∘ addRows k Y) = density F := by
  have h := add_rows_injective k Y
  unfold uniformMean density
  apply Fintype.expect_equiv (Equiv.ofBijective _ ⟨h,Finite.surjective_of_injective h⟩)
  intro X
  change (probOutput (pure (F (addRows k Y X)) : ProbComp Bool) true).toReal =
    flag (F (addRows k Y X) = true)
  cases hx : F (addRows k Y X) <;> simp [flag]

theorem translated_accept (hk : 3 ≤ k) (a : Slots k) (F : System k → Bool) (x : NoiseT) :
    rowMean k hk a (fun s e A ↦ flag
      (F (basicRows k A s (e+x)) = true)) =
      nativeMean k hk a (F ∘ addRows k (rowFix k x)) := by
  rw [native_rows]
  have he (X : System k) : outputValue k (F ∘ addRows k (rowFix k x)) X =
      flag (F (addRows k (rowFix k x) X) = true) := by
    cases hx : F (addRows k (rowFix k x) X) <;> simp [outputValue,flag,hx]
  simp only [he,basic_add,plainCut]

theorem basic_accept_upper (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i, 3 ≤ i → ∀ (r : ℕ) (F : System i → Bool),
        Builds (systemWires i) {F} (J.eval i) →
        Disclosure.Selective.Counts.share (Fintype.card (Edge i)) r (narrowPrecision i) *
          basicAccept i r F ≤ density F + ε i := by
  obtain ⟨ε,hε,h⟩ := independent_cut_secure hl (injectCost+J)
  refine ⟨ε,hε,?_⟩
  intro i hk r F hf
  obtain ⟨a⟩ := slots_exist i
  refine (basic_event_transfer i hk a r (fun _ X ↦ F X = true)).trans ?_
  refine le_trans ?_ (expectation_const (boxLaw i (r+(narrowPrecision i+0))) _).le
  apply Span.mono_E
  intro x
  rw [translated_accept]
  let Y := rowFix i (unpackBox i x)
  have hg : Builds (systemWires i) {F ∘ addRows i Y} ((injectCost+J).eval i) := by
    rw [Polynomial.eval_add]
    simpa only [pull,Set.image_singleton] using!
      (add_rows_gates i (by omega) Y).series (hf.subst (addRows i Y))
  have ht := h i hk a (fun _ ↦ false) _ hg
  rw [← native_uniform_gap,density_add_rows] at ht
  exact sub_le_iff_le_add'.mp (abs_le.mp ht).2

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
