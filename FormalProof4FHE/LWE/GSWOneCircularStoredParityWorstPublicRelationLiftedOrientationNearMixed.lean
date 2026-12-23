import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationPadding

/-! # Uniform control up to a logarithmic shortfall in matching size -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine (Secret)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => depth k
local notation "w" => scale k ^ 3
local notation "H" => depth k * scale k ^ 3
local notation "Z" => Bits (H)
local notation "A" => Bits (depth k)
local notation "B" => Bits (H - depth k)

open GSWMixedStoredView Tangent
local notation "pp" => publicSamples k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pp)
local notation "C" => GSWQuadraticPreimageGSW.columns (native k) N
local notation "L" => TFHE.Gadget.Base.Parameters.levels (native k)

open Tangent.Clique.Direct.Reorder (template orbit_bound)
open Tangent.Clique.Direct.Reorder.Swap (path)
open Tangent.Clique.Direct.Complement (mark zero_score real_score)
local notation "Perm" => Equiv.Perm (Fin (dimension k))
variable (D : ViewObserver k)

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Filter

open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem near_mixed {r : ℕ → ℕ} (hl : Hard r) (P Q : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
      ∀ j (O : ViewObserver j), Within P j O → ∀ m, 2 * r j ≤ dimension j →
        2^(r j - m) ≤ Q.eval j → Mixed m [] (centered j O) (δ j) := by
  obtain ⟨ε,he,hu⟩ := linked_slice hl P
  refine ⟨_,scaled Q he,?_⟩
  intro j O hO m hr hq
  rw [as_mean]
  apply Pairs.high_order
  intro q x t
  let f := fun s ↦ difference j O s t
  have hf (s) : 0 ≤ f s := abs_nonneg _
  change (𝔼 a, f (q.fill x a)) ≤ ↑(Q.eval j) * ε j
  rcases le_total (r j) m with h|h
  · apply q.large h
    intro v z
    have hb : (𝔼 a, f (v.fill z a)) ≤ ε j := by
      simp_rw [fill_eq j v]
      exact hu j O hO v.axes (pairLinks j v) (pairLabel j v z) t
    have hn : 0 ≤ ε j := (Finset.expect_nonneg (fun _ _ ↦ hf _)).trans hb
    simp only [Nat.sub_eq_zero_of_le h,pow_zero] at hq
    exact hb.trans (le_mul_of_one_le_left hn (by exact_mod_cast hq))
  have hi : m + r j ≤ dimension j := by omega
  have hb : (𝔼 a, f (q.expand h hi x a)) ≤ ε j :=
    hu j O hO (q.wider h hi) (Pairs.track h hi) (Pairs.constants h hi x) t
  refine (q.padding h hi x f hf).trans ?_
  exact mul_le_mul (by exact_mod_cast hq) hb
    (Finset.expect_nonneg (fun _ _ ↦ hf _)) (Nat.cast_nonneg _)

theorem depth_mixed (hl : Hard depth) (P Q : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
      ∀ j (O : ViewObserver j), Within P j O → ∀ m, 2^(depth j - m) ≤ Q.eval j →
        Mixed m [] (centered j O) (δ j) := by
  obtain ⟨δ,hd,hu⟩ := near_mixed hl P Q
  refine ⟨δ,hd,?_⟩
  intro j O hO m
  have := halves j
  have := space j
  exact hu j O hO m (by omega)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
