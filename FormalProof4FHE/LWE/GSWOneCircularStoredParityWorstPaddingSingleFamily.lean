import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingSingleGates

/-! # Simultaneous recovery with the native number of public samples -/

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

noncomputable def budgetLoss (P : Polynomial ℕ) (i : ℕ) :=
  (1/2:ℝ)^i + (1/2:ℝ)^i + (↑((totalCost P).eval i) : ℝ)*(1/2:ℝ)^i

theorem budgetLoss_small (P : Polynomial ℕ) :
    negligible (fun i ↦ ENNReal.ofReal (budgetLoss P i)) :=
  negligible_ofReal_add (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
    DiscreteGaussianTail.half_pow_negligible)
    (Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle.scaled
      (totalCost P) DiscreteGaussianTail.half_pow_negligible)

theorem single_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ (J : Polynomial ℕ) (ε : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ Q : Polynomial ℕ, ∃ᶠ i in atTop, ∃ g : PublicSolver i,
        (∀ o, Builds (publicWires i) {fun x ↦ g x.1 x.2 o} (J.eval i)) ∧
        publicRisk i g (allowance Q i) ≤ ε i := by
  obtain ⟨L,P,F,hf,hh⟩ := simultaneous_of_failure hl hn
  refine ⟨remixCost P + selectCost L P,budgetLoss P,budgetLoss_small P,fun Q ↦ ?_⟩
  apply ((hh (slack Q)).and_eventually (wide_room Q)).mono
  rintro i ⟨⟨v,hv⟩,hw⟩
  obtain ⟨a,ha⟩ := reduce_pool i (F i) v Q hw ((poolSize P).eval i)
  refine ⟨single i (F i) a v,fun o ↦ ?_,ha.trans ?_⟩
  · rw [Polynomial.eval_add]
    have h := (compiled_size i (F i) L P (hf i) v o).subst (expand i a)
    simpa only [pull,Set.image_singleton] using! (expand_size i P a).series h
  unfold budgetLoss
  rw [total_eval]
  exact add_le_add hv (price_bound i _)

theorem single_table (hk : 3 ≤ k) (Q : Polynomial ℕ) (g : PublicSolver k)
    (A : src) (hg : handles k g (allowance Q k) A)
    (s : Secret k) (e : Fin r₀ → R) (T : Table k)
    (he : ∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ allowance Q k)
    (ha : accurate k s T) :
    g (Recycle.encode (binaryEmbed s) A e) (hint k T) = s := by
  apply hg s e _ he
  intro j
  exact (hint_bound k hk s T ha j).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
