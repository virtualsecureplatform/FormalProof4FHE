import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDensityCriterion

/-! # A unit change in each high body recovers all genuine pair products -/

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

abbrev PublicPart (u : ℕ) := ShortRows k u × ShortMasks k D

def publicPart (X : PairRows) : PublicPart k u :=
  (X.1,fun j ↦ (X.2 j).1)

def upperTranslate (X : PairRows) (a : Edge k → Z) : PairRows :=
  (X.1, fun j ↦ ((X.2 j).1,(X.2 j).2 + a j))

def bumpBody (X : PairRows) (z : Edge k → Bool) :=
  upperTranslate k X (fun j ↦ if z j then 1 else 0)

def topEntry (X : PairRows) := ∃ j, ((X.2 j).2).val + 1 = D

def corner (σ : PublicPart k u → Edge k → Bool) (X : PairRows) :=
  bumpBody k X (σ (publicPart k X))

def opposite (σ : PublicPart k u → Edge k → Bool) (V : PublicPart k u) (j : Edge k) :=
  !(σ V j)

def productPattern (s : Secret k) (j : Edge k) := s j.val.1 && s j.val.2

omit [NeZero u] in
theorem bump_products (X : PairRows) (s : Secret k) :
    bumpBody k (deletePair k s X) (productPattern k s) = X := by
  apply Prod.ext
  · rfl
  funext j
  cases h : s j.val.1 <;> cases ht : s j.val.2 <;>
    simp [bumpBody,upperTranslate,deletePair,productPattern,productBit,binaryEmbed,h,ht]

omit [NeZero u] in
theorem corner_injective (σ : PublicPart k u → Edge k → Bool) :
    Function.Injective (corner k σ) := by
  intro X Y h
  have hp : publicPart k X = publicPart k Y := by
    have he := congrArg (publicPart k) h
    exact he
  apply Prod.ext
  · have ht := congrArg Prod.fst h
    exact ht
  funext j
  have he := congrFun (congrArg Prod.snd h) j
  simpa only [corner,bumpBody,upperTranslate,hp,Prod.mk.injEq,add_left_inj,← Prod.ext_iff] using he

theorem corner_density (σ : PublicPart k u → Edge k → Bool) (f : (PairRows) → Bool) :
    density (f ∘ corner k σ) = density f := by
  have h := corner_injective k σ
  exact Fintype.expect_equiv (Equiv.ofBijective _ ⟨h,Finite.surjective_of_injective h⟩) _ _
    (fun _ ↦ rfl)

omit [NeZero u] in
theorem bump_zero (X : PairRows) : bumpBody k X (fun _ ↦ false) = X := by
  simp [bumpBody,upperTranslate]

omit [NeZero u] in
theorem bump_val (X : PairRows) (h : ¬topEntry k X) (z : Edge k → Bool) (j : Edge k) :
    (((bumpBody k X z).2 j).2).val = ((X.2 j).2).val + (if z j then 1 else 0) := by
  have ht : ((X.2 j).2).val + 1 < D := by
    have := ((X.2 j).2).val_lt
    have hh : ((X.2 j).2).val + 1 ≠ D := fun he ↦ h ⟨j,he⟩
    omega
  cases hz : z j
  · simp [bumpBody,upperTranslate,hz]
  simp only [bumpBody,upperTranslate,hz,ite_true]
  have he : (X.2 j).2 + 1 = ((((X.2 j).2).val+1 : ℕ) : Z) := by
    rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
  rw [he,ZMod.val_natCast,Nat.mod_eq_of_lt ht]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
