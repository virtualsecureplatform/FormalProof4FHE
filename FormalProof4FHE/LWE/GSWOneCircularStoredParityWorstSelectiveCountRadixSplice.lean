import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountRadixDirect

/-! # Binary witnesses on a block of public masks -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

local notation "R" => ZMod (modulus k)
local notation "W" => GSWOneCircular.weight k
local notation "L" => GSWOneCircular.cutoff k


local notation "D" => radixSize k
local notation "S" => ZMod (radixSize k)
local notation "gwt" => GSWMixedStoredView.weight (native k) N (publicSamples k)
local notation "gshape" => shape (native k) N (publicSamples k)
open GSWBinaryRandomization (monomialValue)

local notation "φ" => GSWBinaryRandomization.signal gshape gwt (binaryEmbed s)
local notation "A₀" => Matrix (Fin N) (Fin M) S
local notation "b₀" => Fin M → S

local notation "I" => Option (Fin N)
local notation "E" => ProbComp.sampleIID M (fresh k)

local notation "SmallBatch" => BatchTranscript S N M

local notation "w" => (width k - L)
local notation "read" => unpack (native k) (publicSamples k)

open Correction.Affine.Rigidity.Public.Rows (rows index Coords available)
open Correction.Affine.Rigidity.Public.Rows.Projection
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash
local notation "r" => rows k
local notation "d₀" => depth k


local notation "V₀" => (Fin d₀ → S)
local notation "B₀" => Matrix (Fin N) (Fin d₀) S

open Correction.Affine.Rigidity.Public.Rows (narrowBox collisions count_bound enough Close)
open TFHE.NoiseBounds
local notation "Rad" => radius k

variable (g : RadixGuess k)

local notation "J" => (2 * radius k)
local notation "Z" => ZMod (2 * radius k)
local notation "U" => (Fin M → Z)
local notation "V" => (Fin M → Fin W)
local notation "wide" => wideRadius k
local notation "idealNoise" => ProbComp.sampleIID M (UniformInterval.draw (modulus k) wide)
local notation "cost₀" => GSWOneCircular.overhead M k

attribute [local instance] unit_modulus
open Correction.Affine.Rigidity.Public (swap)


variable (i : Fin (dimension k)) (z : Fin (count k) → ZMod (2 * radius k))

local notation "secrets" => ($ᵗ Secret k)
local notation "masks" => ($ᵗ (A₀))


local notation "blocks" => ($ᵗ (B₀))
variable (A : Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (radixSize k)))
  (B : Matrix (Fin (dimension k)) (Fin (depth k)) (ZMod (radixSize k)))


def splicePublic {X : Type} (u : Fin M → X) (v : Fin d₀ → X) (j : Fin M) :=
  if h : j.val < d₀ then v ⟨j.val,h⟩ else u j

def replaceBlock : A₀ := Matrix.of fun a ↦ splicePublic k (A a) (B a)

def takeBlock (h : d₀ ≤ M) : B₀ := Matrix.of fun a j ↦ A a (Fin.castLE h j)

def exchangeBlock (h : d₀ ≤ M) : (A₀) × (B₀) ≃ (A₀) × (B₀) :=
  by
  let f := fun x : (A₀) × (B₀) ↦ (replaceBlock k x.1 x.2,takeBlock k x.1 h)
  have hf : Function.Involutive f := by
    rintro ⟨X,Y⟩
    apply Prod.ext
    · ext a j
      simp only [f,replaceBlock,Matrix.of_apply,splicePublic,takeBlock]
      split <;> rfl
    ext a j
    simp [f,replaceBlock,takeBlock,splicePublic]
  exact ⟨f,f,hf,hf⟩

theorem prefix_size (hk : 3 ≤ k) : d₀ ≤ r := by
  have h := (entropy k hk).2
  have hp : 1 ≤ scale k ^ 2 := by unfold scale; exact Nat.one_le_pow _ _ (by omega)
  exact le_trans (Nat.le_mul_of_pos_left _ hp) (by omega)

theorem fits_count (hk : 3 ≤ k) : d₀ ≤ M := by
  have h := Fintype.card_le_of_embedding (index k)
  simp only [Fintype.card_fin] at h
  exact (prefix_size k hk).trans h


def supply (v : b₀) (C : LowColumns k) : SmallBatch :=
  (replaceBlock k A (Matrix.of fun a ↦ C (.inr (.inl a))),
    splicePublic k v (C (.inl ())) + dyadicError k z)

theorem supply_true (hk : 3 ≤ k) (H : LowSeed k) :
    supply k z A (phaseLow k s A) (directMatrix k s B H) =
      (replaceBlock k A B, phaseLow k s (replaceBlock k A B) + dyadicError k z) := by
  refine Prod.ext rfl (congrArg (· + dyadicError k z) ?_)
  funext j
  by_cases h : j.val < d₀
  · let a : Fin r := ⟨j.val,h.trans_le (prefix_size k hk)⟩
    have he : reducedSignal k s j = 0 := public_low_zero k s a
    simp only [phaseLow,Pi.add_apply,he,add_zero,directMatrix,packLow,Sum.elim_inl,
      vecMul,dotProduct,replaceBlock,Matrix.of_apply,splicePublic,dite_eq_left h]
  simp only [phaseLow,Pi.add_apply,vecMul,dotProduct,replaceBlock,Matrix.of_apply,
    splicePublic,dite_eq_right h]


theorem exchange_average (hk : 3 ≤ k) (P : (A₀) → ℝ) :
    (expectation masks fun X ↦ expectation blocks fun Y ↦ P (replaceBlock k X Y)) =
    expectation masks P := by
  have he : (∑ X : A₀, ∑ Y : B₀, P (replaceBlock k X Y)) =
      ∑ X : A₀, ∑ _ : B₀, P X := by
    rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (exchangeBlock k (fits_count k hk)) _ _ fun _ ↦ rfl
  conv_rhs => rw [show P = fun X ↦ expectation blocks (fun _ ↦ P X) by
    funext X; rw [expectation_const]]
  simp only [SquaredBias.expectation_uniform_eq_sum_div,← Finset.sum_div,he]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
