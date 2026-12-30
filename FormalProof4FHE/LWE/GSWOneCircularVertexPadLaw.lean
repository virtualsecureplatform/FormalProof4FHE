import FormalProof4FHE.LWE.GSWOneCircularFreePatternAgreement

/-! # An independent binary string for all pairwise offsets -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VertexPad
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FirstParity (given)

open PairSyndrome (hint cut pad)
open SignedError (symmetric)

open SingleHint (answer decode)
open VertexMessage (flip)

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Test" => Table k → ProbComp Bool
local notation "ideal" => ($ᵗ Table k)
local notation "Z" => IntervalOrdinary.correction k
local notation "sym" => symmetric (narrow (FreeSet.index k))
local notation "Joint" => Bits (aux k) → Table k → ProbComp Bool
local notation "quad" => PackedTriangle.source (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k)

noncomputable def real (D : Joint) :=
  𝔼 s, 𝔼 x, answer k s (cut k x) (D (flip k s x))

noncomputable def blind (D : Joint) :=
  𝔼 h, 𝔼 x, 𝔼 s, answer k s (cut k x) (D h)

noncomputable def uniform (D : Joint) := 𝔼 h, score ideal (D h)

def read (F : Test) : Joint := fun h ↦ SingleHint.read k F (cut k h)

def aligned (D : Joint) : Joint := fun h ↦ D h ∘ (decode k (cut k h)).symm

theorem linear (s x : Ks) :
    cut k (flip k s x) = hint k s (cut k x) := by
  funext c
  simp only [cut,VertexMessage.flip,hint,pad,Equiv.coe_fn_mk]
  cases s (Half.pair c).1 <;> cases s (Half.pair c).2 <;>
    cases x (Half.pair c).1 <;> cases x (Half.pair c).2 <;> rfl

theorem actual (F : Test) (s x : Ks) :
    answer k s (cut k x) (read k F (flip k s x)) = score (given sym Z s) F := by
  rw [read,linear,SingleHint.exact]

theorem law (D : Joint) : real k D = 𝔼 h, score quad (aligned k D h) := by
  simp only [real,FirstParity.marginal]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  refine Fintype.expect_equiv (flip k s) _ _ fun x ↦ ?_
  rw [← actual k (aligned k D (flip k s x)) s x]
  have he : read k (aligned k D (flip k s x)) (flip k s x) = D (flip k s x) := by
    funext X
    simp [read,SingleHint.read,aligned]
  rw [he]

theorem exact (F : Test) : real k (read k F) = score quad F := by
  simp only [real,actual,Finset.expect_const Finset.univ_nonempty,FirstParity.marginal]

theorem fresh (F : Test) : uniform k (read k F) = score ideal F := by
  simp only [uniform,read,SingleHint.read,decode,SignedError.uniform,
    Finset.expect_const Finset.univ_nonempty]

theorem reference (D : Joint) : uniform k D = 𝔼 h, score ideal (aligned k D h) := by
  refine Finset.expect_congr rfl fun h _ ↦ ?_
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (decode k (cut k h)) _ _ fun X ↦ by simp [aligned]

end

end FormalProof4FHE.LWE.GSWOneCircular.VertexPad
