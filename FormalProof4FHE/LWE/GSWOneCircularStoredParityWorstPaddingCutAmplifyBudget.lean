import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAmplifyGates

/-! # A polynomial budget for expansion and padding -/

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

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)



namespace Amplify
open Mini.Remix
variable {ℓ : ℕ}
local notation "ww" => ((width k - cutoff k)+(width k - cutoff k))
local notation "R" => ZMod (modulus ℓ)
local notation "M" => (count ℓ + count ℓ)
local notation "Big" => BatchTranscript R N M
local notation "Pads" => Masks (modulus ℓ) N M
local notation "Err" => Fin M → R
local notation "Full" => BatchTranscript R N E₀
local notation "Tape" => Recycle.Coins M E₀
local notation "slot" => Fintype.equivFin (Edge k)
local notation "Vec" => Recycle.Vec (modulus ℓ) N
local notation "Col" => Recycle.Col (modulus ℓ) N
local notation "wide" => width ℓ
local notation "raw" => batch (modulus ℓ) N M (width ℓ)
local notation "Thin" => ProbComp.sampleIID M (narrow ℓ)
local notation "noise" => fun (b : ℕ) (x : Edge k → Fin (2*b+1)) (j : Edge k) ↦ (integerBox k b x j : T)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

noncomputable def work (J : Polynomial ℕ) :=
  let W : Polynomial ℕ := (Polynomial.X+1)^2
  let P := rowPolynomial + rowPolynomial
  (size+1)*P*W*W + ((size+1)*(size*size)*W*(P*(0+W*(4*W+2))) + J)

theorem edge_bound : E₀ ≤ N*N := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using
    (Fintype.card_le_of_injective (Subtype.val : Edge k → Fin N × Fin N) Subtype.val_injective)

theorem work_bound (J : Polynomial ℕ) (h : ℓ ≤ k) (hk : k ≤ ℓ ^ 2) :
    (N+1)*M*width ℓ*width ℓ + (price k ℓ + J.eval k) ≤
      ((work J).comp (Polynomial.X^2)).eval ℓ := by
  have hc := poly_mono rowPolynomial h
  rw [rowPolynomial_eval,rowPolynomial_eval] at hc
  have hw : width ℓ ≤ width k := by unfold width scale; gcongr
  have he := edge_bound k
  rw [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X]
  refine le_trans ?_ (poly_mono (work J) hk)
  simp only [price,work,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_zero,Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_ofNat,
      size_eq,rowPolynomial_eval,adder,width,scale]
  gcongr

local notation "Ccost" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost
theorem best_circuit (dim : ℕ → ℕ) (b : ℕ) :
    ∃ G : Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Input dim k → Bool, Builds (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.inputs dim k) {G} b ∧
      ∀ H, Builds (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.inputs dim k) {H} b → Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost dim k H ≤ Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost dim k G := by
  let U := Finset.univ.filter (fun H ↦ Builds (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.inputs dim k) {H} b)
  have hn : U.Nonempty := by
    exact ⟨fun _ ↦ false,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Builds.constant _ false).budget (Nat.zero_le _)⟩⟩
  obtain ⟨g,hg,hm⟩ := Finset.exists_max_image U (Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.cost dim k) hn
  exact ⟨g,(Finset.mem_filter.mp hg).2,fun f hf ↦ hm f
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩)⟩




end Amplify

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
