import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurPairedMask

/-! # Computing paired mask updates at polynomial gate cost -/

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




namespace Blur.Binary.Paired

local notation "ww" => ((width k - cutoff k) + (width k - cutoff k))
local notation "Row" => Fin N → T
local notation "Rows" => ShortRows k D
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

private theorem allRows {a : ℕ} (U : Edge k → Signals (System k))
    (h : ∀ j, Builds (systemWires k) (U j) a) :
    Builds (systemWires k) (⋃ j, U j) (E₀*a) := by
  let e := (Fintype.equivFin (Edge k)).symm
  have hu : (⋃ i, U (e i)) = ⋃ j, U j := by
    ext z
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i,h⟩ ↦ ⟨e i,h⟩,fun ⟨j,h⟩ ↦ ⟨e.symm j,by simpa using h⟩⟩
  rw [← hu]
  exact gather _ (fun i ↦ h (e i))


noncomputable def price : Polynomial ℕ :=
  let w := 2*(Polynomial.X+1:Polynomial ℕ)+2*(Polynomial.X+1)
  let a := w*(4*w+2)
  size*size*(size*(w*(2*a)+a))

theorem gates (hk : 1 ≤ k) (p : Pairing k) (e : Secret k) :
    Builds (systemWires k) (pull (adjustRows k p e) (systemWires k)) (price.eval k) := by
  have hq : D*D = 2^ww := by rw [pow_add]; rfl
  have hm (j : Edge k) (i : Fin N) :
      Has (systemWires k) ww (fun X ↦ (adjustRows k p e X j).1 i) (ww*(2*adder ww)+adder ww) := by
    simpa only [zero_add,adjustRows,adjust] using!
      plus hq (system_mask k j i) (times hq (system_mask k j (p.next i)) (coeff k p e i))
  have hb (j : Edge k) :
      Has (systemWires k) ww (fun X ↦ (adjustRows k p e X j).2) 0 := system_body k j
  have hg := (allRows k _ (fun j ↦ gather _ (hm j))).parallel (allRows k _ hb)
  refine Builds.budget ?_ (show E₀ * (N * (ww*(2*adder ww)+adder ww)) + E₀ * 0 ≤ _ from ?_)
  · simpa only [systemWires,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,pull,Set.image_union,Set.image_iUnion,← Set.range_comp,
      Function.comp_def] using! hg
  simp only [price,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,adder,Disclosure.Selective.Counts.high_width k hk,
    mul_zero,add_zero]
  exact Nat.mul_le_mul_right _ (Amplify.edge_bound k)

end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
