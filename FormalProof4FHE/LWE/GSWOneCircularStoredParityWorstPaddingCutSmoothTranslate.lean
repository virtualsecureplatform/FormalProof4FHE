import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountTickets
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointConcentration

/-! # Concentration against the secret under all fixed translations -/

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

noncomputable def mismatch (S : Finset (Fin N)) (g : System k → Secret k)
    (s : Secret k) (e : NoiseT) (A : Coefficients k) :=
  flag (atypical k S.card (hitCount k S s (g (omitInternal k S A s e))))

def bodyMove (z : NoiseT) : System k := fun j ↦ (0,z j)

theorem omit_move (S : Finset (Fin N)) (A : Coefficients k) (s : Secret k)
    (e z : NoiseT) :
    addRows k (bodyMove k z) (omitInternal k S A s e) = omitInternal k S A s (e+z) := by
  funext j
  simp [addRows,bodyMove,omitInternal,labelledRows,add_assoc]

theorem translated_concentration {dim : ℕ → ℕ} (hl : Hard dim) (K : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i) (S : Finset (Fin (dimension i)))
        (g : System i → Secret i) (z : Edge i → ZMod (radixSize i * radixSize i)),
        0 < dim i → 2*dim i ≤ S.card →
        (∀ o, Builds (systemWires i) {fun X ↦ g X o} (K.eval i)) →
        rowMean i hk r (fun s e A ↦ mismatch i S g s (e+z) A) ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := joint_secret_hard hl (hitBudget (injectCost+K))
  have ht := negligible_ofReal_add hε
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Edges.Density.Balance.threshold
  refine ⟨_,scaled 4 ht,?_⟩
  filter_upwards [hit_room] with i hi'
  intro hk r S g z hd hs hg
  let f := g ∘ addRows i (bodyMove i z)
  have hf (o) : Builds (systemWires i) {fun X ↦ f X o} ((injectCost+K).eval i) := by
    rw [Polynomial.eval_add]
    simpa only [f,pull,Set.image_singleton,Function.comp_def] using!
      (add_rows_gates i (by omega) (bodyMove i z)).series ((hg o).subst (addRows i (bodyMove i z)))
  have hh := atypical_against_bound i hk r S (fun s _ ↦ s) f hd hs 0 (ε i) le_rfl
    (fun U P hu hv c t ↦ by
      rw [zero_add]
      exact h i hk r U S _ hu hv (hit_gates i P f c t _ hf hi'))
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  simpa only [zero_add,atypicalAgainst,f,Function.comp_apply,omit_move,mismatch] using hh

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
