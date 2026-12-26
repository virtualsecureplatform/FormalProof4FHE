import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutIndexBound

/-! # Parity prediction and sensitivity for sublinear hidden sets -/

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

variable {ℓ : ℕ}
local notation "ww" => ((width k - cutoff k)+(width k - cutoff k))
local notation "R" => ZMod (modulus ℓ)
local notation "M" => (count ℓ + count ℓ)
local notation "Big" => BatchTranscript R N M
local notation "Pads" => Masks (modulus ℓ) N M
local notation "Err" => Fin M → R
local notation "Places" => Edge k ↪ Fin M


theorem sub_sparse (c : ℕ) : ∀ᶠ i in atTop, c * (subIndex i + 1) ≤ i+1 := by
  filter_upwards [root_tends.eventually (eventually_ge_atTop (64*(c*2))),
    eventually_ge_atTop 1] with i hi hp
  have h : 1 ≤ subIndex i := Nat.one_le_pow _ _ (by have := root_floor i; omega)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 64)
  calc
    _ ≤ 64 * (c * (2 * subIndex i)) := by gcongr; omega
    _ = 64 * (c * 2) * subIndex i := by ring
    _ ≤ blockRoot i * subIndex i := Nat.mul_le_mul_right _ hi
    _ = blockRoot i ^ 6 := by rw [subIndex,← pow_succ']
    _ ≤ _ := (root_upper i hp).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem hidden_sparse (c : ℕ) : ∀ᶠ i in atTop, c * hiddenSize i ≤ dimension i := by
  filter_upwards [sub_sparse c] with i hi
  rw [hiddenSize,dim_formula,dim_formula]
  calc
    _ ≤ c^5 * (2*(subIndex i + 1)^5) :=
      Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    _ = 2 * (c * (subIndex i + 1))^5 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)

theorem sub_graph_parity (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i)))
        (L : Edge i → Bool) (v : Secret i)
        (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        hiddenSize i ≤ U.card → avoidsInside i U L → outerProbe i U v →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        graphParity i U (fun _ ↦ L) v g (coarseUnit i) (rootRadius i) ≤ 1/2 + ε i := by
  obtain ⟨ε,hε,h⟩ := graph_parity_upper_of_bound (sub_outer hl) J
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' U L v g hu hl' hv hg
  obtain ⟨S,hs,hc⟩ := Finset.exists_subset_card_eq hu
  refine hi' S (fun _ ↦ L) v g hc ?_ ⟨hv.1,fun a ha ↦ hv.2 a (hs ha)⟩ hg
  intro t j hj
  exact (hl' j hj).imp (fun hn h ↦ hn (hs h)) (fun hn h ↦ hn (hs h))

attribute [local irreducible] strideHit copyHit

theorem sub_vertex_obstruction (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∃ᶠ i in atTop, ∃ j : Edge i, ∀ v : Secret i,
      ∃ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) ∧
        strideThreshold i < strideHit i j (bitWeights i v) g (coarseUnit i) (rootRadius i) ∧
        ∀ U : Finset (Fin (dimension i)), hiddenSize i ≤ U.card → outerProbe i U v →
          ∃ (S : Finset (Fin (dimension i))) (a : Fin (dimension i)), a ∉ S ∧ insert a S ⊆ U ∧
            vertexMargin i < copyHit i j S v g (coarseUnit i) (rootRadius i) -
              copyHit i j (insert a S) v g (coarseUnit i) (rootRadius i) := by
  obtain ⟨J,hJ⟩ := copy_obstruction_of_bound hl (sub_outer hl) hn
  refine ⟨J,hJ.mono ?_⟩
  rintro i ⟨j,hj⟩
  refine ⟨j,fun v ↦ ?_⟩
  obtain ⟨g,hg,ht,hs⟩ := hj v
  refine ⟨g,hg,ht,?_⟩
  intro U hu hv
  obtain ⟨V,hr,hc⟩ := Finset.exists_subset_card_eq hu
  obtain ⟨S,a,ha,hS,he⟩ := sensitive_vertex i j v g V
    ⟨hv.1,fun o ho ↦ hv.2 o (hr ho)⟩ (by rwa [hc])
  exact ⟨S,a,ha,hS.trans hr,he⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
