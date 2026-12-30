import FormalProof4FHE.LWE.GSWOneCircularSquarePadTranslation

/-! # Exact distributions for the two hint branches -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SquarePad
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open TriangleCenter (yes)
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open OneSquare (term coefficient)

/-! ## The correlated hint and its exact translated law -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "d" => aux k
local notation "p" => modulus (FreeSet.index k)
local notation "L" => ((aux k)*(aux k))
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)
local notation "S" => WideCenter.radius k
local notation "R" => WideCenter.depth k
local notation "G" => ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)
local notation "View" => ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2) ×
  OneSquare.Input k

abbrev Input := View

def row (s : Ks) (u : G) : ProbComp (OneSquare.Input k) := do
  let a ← $ᵗ (Fin d → G)
  let x ← $ᵗ ZMod Q
  let e ← RadixDrift.coins Q L S R
  pure (a,RadixDrift.sum s a (pad (coefficient k) u) + HighWord.join x (HighWord.bump L S p e))

def linked : ProbComp (Input k) := do
  let s ← $ᵗ Ks
  let u ← $ᵗ G
  let X ← row k s u
  pure (u-OneSquare.linear k s,X)

def separate : ProbComp (Input k) := do
  let h ← $ᵗ G
  let s ← $ᵗ Ks
  let u ← $ᵗ G
  let X ← row k s u
  pure (h,X)

def atHint (F : Input k → ProbComp Bool) (h : G) (X : OneSquare.Input k) :=
  F (h,write k h X)

theorem row_score (s : Ks) (u : G) (F : OneSquare.Input k → ProbComp Bool) :
    score (row k s u) F =
      𝔼 a, 𝔼 x, yes (HighWord.raw p L S R s a (pad (coefficient k) u) x F) := by
  simp only [score,row,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,HighWord.raw,yes,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem fixed (s : Ks) (h : G) (F : Input k → ProbComp Bool) :
    score (row k s (h+OneSquare.linear k s)) (fun X ↦ F (h,X)) =
      𝔼 a, 𝔼 x, yes (HighWord.raw p L S R s a (term k s) x (atHint k F h)) := by
  rw [row_score,← Fintype.expect_equiv (Equiv.subRight (slope k h))
    (fun a ↦ 𝔼 x, yes (HighWord.raw p L S R s (a - slope k h)
      (pad (coefficient k) (h+OneSquare.linear k s)) x (fun X ↦ F (h,X)))) _ (fun _ ↦ rfl)]
  simp only [HighWord.raw,complete,atHint]

theorem linked_score (F : Input k → ProbComp Bool) :
    score (linked k) F = 𝔼 h, score (OneSquare.sample k) (atHint k F h) := by
  have he : score (linked k) F =
      𝔼 s, 𝔼 u, score (row k s u) (fun X ↦ F (u-OneSquare.linear k s,X)) := by
    simp only [linked,score,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
      SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  simp only [he,OneSquare.sample,HighWord.evaluate]
  rw [Finset.expect_comm (s := Finset.univ (α := G))]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.subRight (OneSquare.linear k s)) _ _ fun u ↦ ?_
  simpa only [Equiv.subRight_apply,sub_add_cancel] using
    fixed k s (u-OneSquare.linear k s) F

end

/-! ## Exact uniformity before hint disclosure -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "p" => modulus (FreeSet.index k)
local notation "L" => ((aux k)*(aux k))
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)
local notation "S" => WideCenter.radius k
local notation "R" => WideCenter.depth k
local notation "G" => ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)
local notation "Vec" => Fin (aux k) → ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)

theorem mask (s : Ks) (a : Vec) (x : ZMod Q) (F : OneSquare.Input k → ProbComp Bool) :
    (𝔼 u, yes (HighWord.raw p L S R s a (pad (coefficient k) u) x F)) =
      𝔼 y, yes (F (a,y)) := by
  have he : (𝔼 u, yes (HighWord.raw p L S R s a (pad (coefficient k) u) x F)) =
      yes (do
        let u ← $ᵗ G
        HighWord.raw p L S R s a (pad (coefficient k) u) x F) := by
    rw [yes,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card]
    rfl
  rw [he,yes]
  unfold HighWord.raw
  rw [probOutput_bind_bind_swap,PartialSearch.event]
  refine (congrArg (expectation _) (funext fun e ↦ ?_)).trans (expectation_const _ _)
  rw [PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  let trans : Equiv.Perm G := ((shufflePad k).trans (Equiv.addLeft (binaryEmbed s ⬝ᵥ a))).trans
    (Equiv.addRight (HighWord.join x (HighWord.bump L S p e)))
  exact Fintype.expect_equiv trans _ _ fun _ ↦ rfl

theorem marginal (s : Ks) (F : OneSquare.Input k → ProbComp Bool) :
    (𝔼 u, score (row k s u) F) = score ($ᵗ (OneSquare.Input k)) F := by
  simp only [row_score]
  rw [Finset.expect_comm]
  have he : score ($ᵗ (OneSquare.Input k)) F = 𝔼 a, 𝔼 y, yes (F (a,y)) := by
    rw [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card,NativePad.avg_prod]
    rfl
  rw [he]
  refine Finset.expect_congr rfl fun a _ ↦ ?_
  rw [Finset.expect_comm]
  simp only [mask,Fintype.expect_const]

theorem separate_score (F : Input k → ProbComp Bool) :
    score (separate k) F = 𝔼 h, score ($ᵗ (OneSquare.Input k)) (atHint k F h) := by
  have he : score (separate k) F =
      𝔼 h, 𝔼 s, 𝔼 u, score (row k s u) (fun X ↦ F (h,X)) := by
    simp only [separate,score,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
      SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [he]
  simp only [marginal,Fintype.expect_const]
  refine Finset.expect_congr rfl fun h _ ↦ ?_
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact (Fintype.expect_equiv (translation k h) _ _ fun _ ↦ rfl).symm

end

end FormalProof4FHE.LWE.GSWOneCircular.SquarePad
