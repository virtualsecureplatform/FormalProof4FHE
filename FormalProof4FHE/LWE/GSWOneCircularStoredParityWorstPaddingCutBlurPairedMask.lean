import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurPairedLayout

/-! # A mask permutation preserving the exact inner product -/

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

variable (p : Pairing k)

def coeff (e : Secret k) (i : Fin N) : T :=
  if i ∈ p.left then if e (p.next i) then 1 else -1 else 0

def adjust (e : Secret k) (A : Row) : Row :=
  fun i ↦ A i + coeff k p e i * A (p.next i)

theorem injective (e : Secret k) : Function.Injective (adjust k p e) := by
  intro A B h
  have he (i : Fin N) (hi' : i ∉ p.left) : A i = B i := by
    simpa [adjust,coeff,hi'] using congrFun h i
  funext i
  by_cases hi' : i ∈ p.left
  · have hn := Finset.disjoint_right.mp p.sep ((p.link i).mpr hi')
    simpa only [adjust,he _ hn,add_left_inj] using congrFun h i
  exact he _ hi'

theorem dot (x : Secret k) (A : Row) :
    dotProduct (binaryEmbed (shear k p x)) (adjust k p (maskOff k p.left x) A) =
      dotProduct (binaryEmbed x) A := by
  unfold dotProduct
  rw [fold_pair k p,fold_pair k p (fun i ↦ (binaryEmbed x i : T) * A i)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi'
    have hr := (p.link i).mpr hi'
    have hn := Finset.disjoint_right.mp p.sep hr
    cases hx : x i <;> cases hy : x (p.next i) <;>
      simp [adjust,coeff,shear,maskOff,hi',hr,hn,left_only k p i hi',binaryEmbed,hx,hy]
  apply Finset.sum_congr rfl
  intro i hi'
  simp only [Finset.mem_compl,Finset.mem_union,not_or] at hi'
  simp [adjust,shear,coeff,hi'.1,hi'.2,binaryEmbed]

def adjustRows (e : Secret k) (X : System k) : System k :=
  fun j ↦ (adjust k p e (X j).1,(X j).2)

theorem rows_injective (e : Secret k) : Function.Injective (adjustRows k p e) := by
  intro X Y h
  funext j
  have hy := congrArg Prod.snd (congrFun h j)
  exact Prod.ext (injective k p e (congrArg Prod.fst (congrFun h j))) hy

theorem simulate_rows (x : Secret k) (A : Coefficients k) (e : NoiseT) :
    adjustRows k p (maskOff k p.left x) (basicRows k A x e) =
      basicRows k (fun j ↦ adjust k p (maskOff k p.left x) (A j)) (shear k p x) e := by
  funext j
  simp only [adjustRows,basicRows,dot]

end Blur.Binary.Paired

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
