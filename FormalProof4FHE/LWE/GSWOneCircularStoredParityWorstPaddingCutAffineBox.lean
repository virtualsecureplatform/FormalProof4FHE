import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShortSecurity

/-! # Independent integer errors on ordinary rows -/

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

def basicRows (A : Coefficients k) (s : Secret k) (e : NoiseT) : System k :=
  fun j ↦ (A j, dotProduct (binaryEmbed s) (A j) + e j)

def rowFix (e : NoiseT) : System k := fun j ↦ (incident k j,e j)

theorem basic_add (A : Coefficients k) (s : Secret k) (e x : NoiseT) :
    basicRows k A s (e+x) =
      addRows k (rowFix k x) (cutSystem k A s e (fun _ ↦ false)) := by
  funext j
  simp [basicRows,addRows,rowFix,cutSystem,add_assoc]

theorem integer_law (b : ℕ) (F : (NoiseT) → ℝ) :
    (𝔼 x, F (fun j ↦ (integerBox k b x j : T))) =
      expectation (boxLaw k b) (fun x ↦ F (unpackBox k x)) := by
  unfold boxLaw
  rw [← expectation_congr_evalDist (IntervalCover.law (q := D*D) (m := E₀) b),
    expectation_map,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  let p := Fintype.equivFin (Edge k)
  let v : (Fin E₀ → Fin (2*b+1)) ≃ (Edge k → Fin (2*b+1)) :=
    Equiv.arrowCongr p.symm (Equiv.refl _)
  symm
  apply Fintype.expect_equiv v
  intro x
  apply congrArg F
  funext j
  change UniformInterval.value (D*D) b (x (p j)) = (((((x (p j)).val : ℤ) - b) : ℤ) : T)
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  rfl

noncomputable def basicHit (b : ℕ) (g : System k → Secret k) :=
  𝔼 s : Secret k, 𝔼 A, 𝔼 x,
    flag (g (basicRows k A s (fun j ↦ (integerBox k b x j : T))) = s)

theorem basic_hit_box (b : ℕ) (g : System k → Secret k) :
    basicHit k b g = expectation ($ᵗ Secret k) (fun s ↦ 𝔼 A,
      expectation (boxLaw k b) (fun x ↦ flag (g (basicRows k A s (unpackBox k x)) = s))) := by
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  apply Finset.expect_congr rfl
  intro s _
  apply Finset.expect_congr rfl
  intro A _
  exact integer_law k b (fun e ↦ flag (g (basicRows k A s e) = s))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
