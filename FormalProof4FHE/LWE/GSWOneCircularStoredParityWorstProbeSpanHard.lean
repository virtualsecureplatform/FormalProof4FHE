import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanCompile

/-! # Binary LWE with a sampled exterior and a family of public tests -/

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

local notation "chi" => RecursiveQuadraticParameters.narrow k
local notation "narrowLWE" => binary (D) M chi
local notation "flooded" => NoiseFlooding.reduction (fresh k) (trial k e O)
local notation "adv" => LearningWithErrors.realAdvantage

noncomputable def liftCost (P : Polynomial ℕ) :=
  IntervalCover.Circuit.zeroBudget (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.budget P)

theorem narrow_test (P : Polynomial ℕ) (ha : ∀ b, Builds S {O b} (P.eval k)) :
    ∃ f : Input (fun _ ↦ r) k → Bool, Builds (inputs (fun _ ↦ r) k) {f} ((liftCost P).eval k) ∧
      adv narrowLWE flooded ≤ cost (fun _ ↦ r) k f := by
  let coins : ProbComp (Body k × L × J) := do
    let z ← ProbComp.sampleIID M (fresh k)
    let b ← $ᵗ L
    let A ← $ᵗ J
    pure (z,b,A)
  have he : flooded = fun X ↦ coins >>= fun c ↦ pure (compiled k e O c X) := by
    funext X
    simp only [NoiseFlooding.reduction,NoiseFlooding.flood,trial,Prefix.padWith,
      coins,bind_assoc,pure_bind,disclose,Equiv.symm_apply_apply,compiled,noised,Dimension.expand]
  have hm := of_coins coins (compiled k e O) (compile k e O ha)
  rw [← he] at hm
  obtain ⟨f,hf,hle⟩ := fix _ hm (LearningWithErrors.distr narrowLWE)
    (LearningWithErrors.uniformDistr narrowLWE)
  obtain ⟨g,hg,hg'⟩ := extendSamples chi (Nat.le_add_right M M) f hf
  refine ⟨g,hg.budget ?_,?_⟩
  · rw [liftCost,IntervalCover.Circuit.zeroBudget_eval,
      Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.budget_eval]
    omega
  · unfold cost
    rw [← hg',advantage_eq_boolDistAdvantage,advantage_eq_boolDistAdvantage]
    exact hle

abbrev Order (m i : ℕ) := Fin m ⊕ Fin (dimension i - m) ≃ Fin (dimension i)
abbrev PublicTest (m i : ℕ) := Prediction.Bits (dimension i - m) → View i → Bool

theorem hard_trial {dim : ℕ → ℕ} (hl : Hard dim) (P : Polynomial ℕ)
    (E : ∀ i, Order (dim i) i) (F : ∀ i, PublicTest (dim i) i)
    (hf : ∀ i b, Builds (StoredParity.Circuit.wires i) {F i b} (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (adv (binary (dim i) (count i) (fresh i))
      (trial i (E i) (F i)))) := by
  apply Restriction.wide_negligible (r := dim) (fun i ↦ trial i (E i) (F i))
  choose f hb he using fun i ↦ narrow_test i (E i) (F i) P (hf i)
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (he i)) (hl (liftCost P) f hb)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
