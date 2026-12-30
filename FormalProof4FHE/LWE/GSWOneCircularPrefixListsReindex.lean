import FormalProof4FHE.LWE.GSWOneCircularPrefixListsDeviation

/-! # The relabeled hint can select the reader -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PrefixLists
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

open NativeTriangle (test)
open NativeBias (uniform_average)
open FreeSet (aux)

open NativeSpread (SmallCost)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open SquarePad (atHint gap linked separate)

open SquarePad (write)

open HintPrefix (delta mean absorb)

/-! ## Judging the same test at a relabeled hint -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "G" => ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)
local notation "Observe" => SquarePad.Input k → ProbComp Bool

noncomputable def relabel (r : ℕ) (s : Ks) : Equiv.Perm G :=
  absorb k s (delta k r s)

def adjust (F : Observe) (h y : G) (X : OneSquare.Input k) := F (y,write k h X)

theorem point (r : ℕ) (s : Ks) (F : Observe) (h : G) :
    wide k r s (adjust k F h (relabel k r s h)) = mean k s (relabel k r s h) 0 F := by
  let T : Observe := fun X ↦ F (relabel k r s h,X.2)
  change wide k r s (atHint k T h) = _
  rw [wide,← HintPrefix.fixed]
  unfold HintPrefix.mean
  simp only [T,relabel,HintPrefix.absorb_eq,add_zero]

theorem linked (r : ℕ) (F : Observe) :
    score (SquarePad.linked k) F =
    𝔼 h, 𝔼 s, wide k r s (adjust k F h (relabel k r s h)) := by
  have he : HintPrefix.shifted k 0 = OneSquare.sample k := by simp [HintPrefix.shifted,OneSquare.sample]
  rw [SquarePad.linked_score,← SquarePad.mix_score,← he,HintPrefix.shifted_score,
    Finset.expect_comm (s := Finset.univ (α := G))]
  symm
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  exact Fintype.expect_equiv (relabel k r s) _ _ (point k r s F)

theorem uniform (F : Observe) (h y : G) :
    score ($ᵗ (OneSquare.Input k)) (adjust k F h y) =
      score ($ᵗ (OneSquare.Input k)) (fun X ↦ F (y,X)) := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (SquarePad.translation k h) _ _ fun _ ↦ rfl

theorem separate (r : ℕ) (F : Observe) :
    score (SquarePad.separate k) F =
    𝔼 h, 𝔼 s, score ($ᵗ (OneSquare.Input k)) (adjust k F h (relabel k r s h)) := by
  rw [SquarePad.separate_score,Finset.expect_comm (s := Finset.univ (α := G))
    (f := fun h s ↦ score ($ᵗ (OneSquare.Input k)) (adjust k F h (relabel k r s h)))]
  symm
  conv_rhs => rw [← Fintype.expect_const (ι := Ks) (𝔼 h, score ($ᵗ (OneSquare.Input k))
    (atHint k F h))]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  refine Fintype.expect_equiv (relabel k r s) _ _ fun h ↦ ?_
  rw [uniform]
  exact (uniform k F _ _).symm

end

/-! ## A menu of readers for each hidden change of hint -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "d" => aux k
local notation "M" => count k
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "G" => ZMod (((modulus (FreeSet.index k))^(aux k * aux k))^2)
local notation "Observe" => SquarePad.Input k → ProbComp Bool
local notation "chi" => narrow (FreeSet.index k)

variable {u r m : ℕ}

def Covers (hr : r+u=d) (m : ℕ) (F : Observe) :=
  ∀ (h : G) (b : Bits r), ∃ V₀ : Fin m → G, ∀ x, ∃ j, ∀ X : OneSquare.Input k,
    F (relabel k r (key k hr b x) h,X) = F (V₀ j,X)

noncomputable def budget (P : Polynomial ℕ) :=
  PrefixPrivacy.budget (SquarePad.expense+P)

theorem finite (hd : 3 ≤ d) (hr : r+u=d) (P : Polynomial ℕ) (F : Observe)
    (hf : ∀ y, Mixture (OneSquare.signals k) (fun X ↦ F (y,X)) (P.eval k))
    (hg : Covers k hr m F)
    {δ : ℝ} (hc : SmallCost p u M w ((budget P).eval k) chi δ) :
    gap k F ≤ (ProductBaseline.err k + ProductBaseline.err k) + (m:ℝ)*δ := by
  rw [SquarePad.gap,linked k r,separate k r]
  refine uniform_average _ _ fun h ↦ ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  rw [BlockLWE.split (PrefixPrivacy.split hr)]
  refine Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_
  obtain ⟨t,ht⟩ := hg h b
  choose sel he using ht
  have htest (j : Fin m) : Mixture (OneSquare.signals k) (adjust k F h (t j))
      ((SquarePad.expense+P).eval k) := by
    rw [Polynomial.eval_add]
    exact NativeCoupled.compose (D := fun X ↦ F (t j,X)) (write k h) (SquarePad.translate k h)
      (hf (t j))
  have hres := list k hd hr b _ _ htest hc sel
  have heq (x : Bits u) : adjust k F h (t (sel x)) =
      adjust k F h (relabel k r (key k hr b x) h) := funext fun X ↦ (he x _).symm
  simp only [heq,Fintype.card_fin] at hres
  exact hres

end

end FormalProof4FHE.LWE.GSWOneCircular.PrefixLists
