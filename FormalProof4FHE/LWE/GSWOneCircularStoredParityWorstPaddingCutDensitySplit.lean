import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDensitySlack

/-! # Uniformity after projection and joint digit splitting -/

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

theorem reduce_density (h : q ∣ D*D) (F : ShortRows k q → Bool) :
    density (F ∘ reduceRows k h) = density F := by
  let V := fun X ↦ flag (F X = true)
  have ha (B : ShortRows k q) :
      (𝔼 A, V (Add.add (reduceRows k h A) B)) = 𝔼 A, V (reduceRows k h A) := by
    refine Fintype.expect_equiv (Equiv.addRight (extendRows k B)) _
      (fun A ↦ V (reduceRows k h A)) ?_
    intro A
    apply congrArg V
    funext j
    apply Prod.ext
    · funext i
      change ZMod.castHom h (ZMod q) ((A j).1 i) + (B j).1 i =
        ZMod.castHom h (ZMod q) ((A j).1 i + (((B j).1 i).val : ℕ))
      rw [map_add,map_natCast,ZMod.natCast_zmod_val]
    change ZMod.castHom h (ZMod q) (A j).2 + (B j).2 =
      ZMod.castHom h (ZMod q) ((A j).2 + ((B j).2.val : ℕ))
    rw [map_add,map_natCast,ZMod.natCast_zmod_val]
  have hb (A : System k) : (𝔼 B, V (Add.add (reduceRows k h A) B)) = 𝔼 B, V B :=
    Fintype.expect_equiv (Equiv.addLeft (reduceRows k h A)) _ _ (fun _ ↦ rfl)
  have hm : (𝔼 A, 𝔼 B, V (Add.add (reduceRows k h A) B)) = 𝔼 B, V B := by
    simp only [hb,Finset.expect_const Finset.univ_nonempty]
  rw [Finset.expect_comm] at hm
  simpa only [ha,Finset.expect_const Finset.univ_nonempty] using! hm

theorem split_density (h : q ∣ D*D) (hq : q = u*D) (F : (PairRows) → Bool) :
    density (F ∘ divideRows k u ∘ reduceRows k h) = density F := by
  have hs : Function.Surjective (divideRows k (q := q) u) :=
    fun X ↦ ⟨joinView k q X,divide_join k hq X⟩
  have hb : Function.Bijective (divideRows k (q := q) u) := by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨hs,?_⟩
    simp only [ShortRows,Fintype.card_prod,Fintype.card_fun,ZMod.card,hq,mul_pow]
    ring
  refine (reduce_density k h (F ∘ divideRows k u)).trans ?_
  exact Fintype.expect_equiv (Equiv.ofBijective _ hb) _ _ (fun _ ↦ rfl)

theorem plan_density (P : LowPlan k u) (F : (PairRows) → Bool) :
    density (F ∘ changeUpper k P) = density F := by
  have hs : Function.Surjective (changeUpper k P) := by
    intro X
    refine ⟨(X.1,fun j ↦ ((X.2 j).1 - (P X.1 j).1,(X.2 j).2 - (P X.1 j).2)),?_⟩
    simp [changeUpper]
  exact Fintype.expect_equiv
    (Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hs,rfl⟩))
    _ _ (fun _ ↦ rfl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
