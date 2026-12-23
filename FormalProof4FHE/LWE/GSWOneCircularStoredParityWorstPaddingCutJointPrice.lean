import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutJointCompile

open Filter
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




namespace Geometric

open Quarter (clique)
local notation "Rows" => ShortRows k D
local notation "w₀" => (width k - cutoff k)
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)

namespace Rectangle

open Blur.Binary.Paired
local notation "Index" => Fin N × Fin N
local notation "Random" => Coin w₀
local notation "Tape" => (Index) → Random
local notation "Offset" => Edge k → Z
local notation "Mask" => Fin N → Z

local notation "Cells" => Finset (Index)
local notation "MatrixZ" => (Index) → Z

namespace Joint

/-! # A uniform polynomial bound over all paired blocks -/

noncomputable def divisorBudget : Polynomial ℕ :=
  let t := 8*(size*size+1)
  3*(2*(Polynomial.X+1)+1)*(2*(t*(2*((t+1)+1)+5)+1))

noncomputable def listBudget : Polynomial ℕ :=
  2*(9*size*divisorBudget^2+1)

noncomputable def price (J : Polynomial ℕ) :=
  let w := 4*listBudget
  (listBudget*size)*(w*(w*((planBudget 0+J+0+1)+0+1)+w*(4*w+2))+w)

theorem divisor_le (n : ℕ) (hn : n ≤ N*N) :
    denominator k n ≤ divisorBudget.eval k := by
  simp only [denominator,upperLength,limit,budget,depth,divisorBudget,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X,size_eq]
  have ht : Nat.log 2 (8*(n+1)+1) ≤ 8*(N*N+1)+1 :=
    (Nat.log_le_self _ _).trans (by omega)
  gcongr

theorem length_le (n : ℕ) (hn : n ≤ N*N) :
    2^(labels k n) ≤ listBudget.eval k := by
  refine (label_bound k n).trans ?_
  simp only [trials,listBudget,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,size_eq]
  have := divisor_le k n hn
  gcongr

theorem price_le (J : Polynomial ℕ) (l : ℕ) (hl : l ≤ listBudget.eval k) :
    (l*N)*countCost l ((planBudget 0+J).eval k) ≤ (price J).eval k := by
  simp only [price,countCost,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.adder,
    Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_zero,
    Polynomial.eval_ofNat,size_eq]
  gcongr


end Joint
end Rectangle
end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
