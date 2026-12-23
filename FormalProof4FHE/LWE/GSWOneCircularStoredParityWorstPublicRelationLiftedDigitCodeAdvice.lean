import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSimulation

/-! # SIS hardness with arbitrary leakage of the second opening before planting -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Disclosure.Selective.Counts
open Triangle.FreeMask.Extract (size)
open FormalProof4FHE.BlockBinary (matrixErrorSampler)
open Correction.Affine (cross)
open Correction.Affine.Rigidity.Public (swap)
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "HType" => Matrix (Fin (size k)) (Fin M) R
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "err" => ProbComp.sampleIID (count k) (fresh k)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k
local notation "secrets" => ($ᵗ Secret k)
local notation "Z" => matrixErrorSampler N M (RecursiveQuadraticParameters.narrow k)

open Disclosure.Selective
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine.Lossy (noise)
open LeftoverHash
local notation "D" => size k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Y" => Fin D → R
local notation "Key" => CType × (Fin D → R)
local notation "allCols" => (fun _ : Fin M ↦ true)
local notation "L" => Prod.fst (Correction.Affine.genuine k)
attribute [local instance] response_dim



local notation "Q" => (Fintype.card (Y) : ℝ)
local notation "matrices" => ($ᵗ CType)
local notation "Label" => Fin (capacity k)


abbrev AdviceSolver := Secret k → Label → RelationSolver k

noncomputable def sisTest (F : AdviceSolver k) : Tests k :=
  fun s l C ↦ if relationOK k (F s l) C then 1 else 0

theorem fix_advice (leak : LeakFamily k) (F : AdviceSolver k) :
    ∃ s l, simulated k leak (sisTest k F) ≤ relationRate k (F s l) := by
  have : Nonempty (Label) := ⟨⟨0,by unfold capacity; positivity⟩⟩
  obtain ⟨⟨s,l⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun p : Secret k × Label ↦ relationRate k (F p.1 p.2)) Finset.univ_nonempty
  refine ⟨s,l,?_⟩
  conv_rhs => rw [← expectation_const secrets (relationRate k (F s l))]
  apply Span.mono_E
  intro x
  conv_rhs => rw [← expectation_const secrets (relationRate k (F s l))]
  apply Span.mono_E
  intro y
  refine le_trans ?_ (hm (x,leak x y) (Finset.mem_univ _))
  rw [relationRate,Fintype.expect_eq_sum_div_card,← SquaredBias.expectation_uniform_eq_sum_div]
  exact le_rfl

def AdviceFits (F : AdviceSolver k) (a : ℕ) :=
  ∀ s l i, Has (codeWires k) W (fun C ↦ F s l C i) a

theorem leakage_secure (hs : UniformSIS) (B : Polynomial ℕ)
    (leak : ∀ j, LeakFamily j) (F : ∀ j, AdviceSolver j)
    (hf : ∀ j, AdviceFits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (actualDraw j (leak j) (sisTest j (F j)))) := by
  choose s l h using fun j ↦ fix_advice j (leak j) (F j)
  have hh := relation_secure hs B (fun j ↦ F j (s j) (l j)) (fun j ↦ hf j _ _)
  have hu := simulation_small leak (fun j ↦ sisTest j (F j))
    (fun j x y C ↦ by unfold sisTest; split <;> norm_num)
  refine negligible_of_le ?_ (negligible_ofReal_add hu hh)
  intro j
  apply ENNReal.ofReal_le_ofReal
  exact (sub_le_iff_le_add.mp (le_abs_self _)).trans (add_le_add le_rfl (h j))

theorem leakage_binary (hl : Hard depth) (B : Polynomial ℕ)
    (leak : ∀ j, LeakFamily j) (F : ∀ j, AdviceSolver j)
    (hf : ∀ j, AdviceFits j (F j) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (actualDraw j (leak j) (sisTest j (F j)))) :=
  leakage_secure (uniformSIS_of_binary hl) B leak F hf

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode
