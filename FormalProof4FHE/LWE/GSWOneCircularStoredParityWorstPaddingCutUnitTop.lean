import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutUnitStep

/-! # The exceptional upper endpoints occupy negligible uniform mass -/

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

noncomputable def edgeFraction (k : ℕ) := (Fintype.card (Edge k) : ℝ)/radixSize k

theorem uniform_top (u : ℕ) [NeZero u] :
    (𝔼 X : PairRows, flag (topEntry k X)) ≤ edgeFraction k := by
  let F := fun X : PairRows ↦ flag (topEntry k X)
  let V := fun z : Z ↦ fun X : PairRows ↦ upperTranslate k X (fun _ ↦ z)
  have hv (z : Z) : Function.Injective (V z) := by
    intro X Y h
    apply Prod.ext
    · have hh := congrArg Prod.fst h
      exact hh
    funext j
    have he := congrFun (congrArg Prod.snd h) j
    simpa only [V,upperTranslate,Prod.mk.injEq,add_left_inj,← Prod.ext_iff] using he
  have he (z : Z) : (𝔼 X, F (V z X)) = 𝔼 X, F X :=
    Fintype.expect_equiv (Equiv.ofBijective (V z) ⟨hv z,Finite.surjective_of_injective (hv z)⟩)
      _ _ (fun _ ↦ rfl)
  have ht (X : PairRows) : (𝔼 z, F (V z X)) ≤ edgeFraction k := by
    let g := fun j : Edge k ↦ ((D-1 : ℕ) : Z) - (X.2 j).2
    have hs : (Finset.univ.filter fun z ↦ topEntry k (V z X)) ⊆ Finset.univ.image g := by
      intro z hz
      obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hz).2
      change ((X.2 j).2 + z).val + 1 = D at hj
      refine Finset.mem_image.mpr ⟨j,Finset.mem_univ _,?_⟩
      apply sub_eq_iff_eq_add.mpr
      rw [show D-1 = ((X.2 j).2 + z).val by omega,ZMod.natCast_zmod_val,add_comm]
    unfold F flag edgeFraction
    rw [Fintype.expect_eq_sum_div_card,← Finset.sum_filter,Finset.sum_const,
      nsmul_eq_mul,mul_one,ZMod.card]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr ((Finset.card_le_card hs).trans
      (Finset.card_image_le.trans_eq Finset.card_univ))
  have ha := Finset.expect_le Finset.univ_nonempty (fun X _ ↦ ht X)
  rw [Finset.expect_comm] at ha
  simpa only [he,Finset.expect_const Finset.univ_nonempty] using! ha

theorem edge_fraction_small : negligible (fun i ↦ ENNReal.ofReal (edgeFraction i)) := by
  refine negligible_of_eventuallyLE ?_ (scaled (size*size) DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [eventually_ge_atTop 1] with i hi'
  have hl : Fintype.card (Edge i) ≤ dimension i * dimension i := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using
      (Fintype.card_le_of_injective (Subtype.val : Edge i → Fin (dimension i) × Fin (dimension i))
        Subtype.val_injective)
  have hd : 2^i ≤ radixSize i := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width i hi']
    unfold scale
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply ENNReal.ofReal_le_ofReal
  rw [edgeFraction,Polynomial.eval_mul,size_eq,div_pow,one_pow,← mul_div_assoc,mul_one]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hd))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
