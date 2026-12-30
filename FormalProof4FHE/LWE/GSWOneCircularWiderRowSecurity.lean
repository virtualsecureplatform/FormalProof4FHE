import FormalProof4FHE.LWE.GSWOneCircularWiderRowScores

/-! # A finite hint comparison at a smaller LWE index -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WiderRow
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open RecycleVariance (error)
open NativeBias (uniform_average)
open FreeSet (aux)

open NativeSpread (SmallCost)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open SquarePad (write)

open HintPrefix (keep)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage

/-! ## The finite list bound at the smaller index -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "d" => aux k
local notation "M" => count k
local notation "w" => width (FreeSet.index k)
local notation "L" => ((aux k)*(aux k))
local notation "H" => (2:ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k) -
    width (FreeSet.index k)/3)

open PrefixLists (wide packed key)
variable (j : ℕ)
local notation "q₀" => modulus (FreeSet.index j)
local notation "w₀" => width (FreeSet.index j)
local notation "chi₀" => narrow (FreeSet.index j)
local notation "T" => count j
local notation "u" => aux j

variable {r : ℕ} {J : Type} [Fintype J]

theorem list (hw : w₀ ≤ w) (hm : L ≤ T) (hj : T ≤ M) (hd : 3 ≤ d)
    (hr : r+u=d) (b : Bits r) (P : Polynomial ℕ)
    (F : J → OneSquare.Input k → ProbComp Bool)
    (hf : ∀ i, Mixture (OneSquare.signals k) (F i) (P.eval k))
    {δ : ℝ} (hc : SmallCost q₀ u T w₀ ((budget P).eval k) chi₀ δ)
    (pick : Bits u → J) :
    (𝔼 x, PrefixLists.discrepancy k r (key k hr b x) (F (pick x))) ≤
      (ProductBaseline.err k + error k j) + (Fintype.card J:ℝ)*δ := by
  let U := PrefixPrivacy.patch (-H) (keep r (key k hr b (fun _ ↦ false)))
  have he (x : Bits u) : PrefixLists.discrepancy k r (key k hr b x) (F (pick x)) ≤
      (ProductBaseline.err k + error k j) +
        ∑ i, bias k j U (key k hr b x) (F i) := by
    have hh := deviation k j hw hd r (key k hr b x) U (PrefixPrivacy.rows_eq hr (-H) b x)
      (F (pick x))
    exact hh.trans (add_le_add le_rfl
      (Finset.single_le_sum (f := fun i ↦ bias k j U (key k hr b x) (F i))
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)))
  refine (Finset.expect_le_expect fun x _ ↦ he x).trans ?_
  rw [Finset.expect_add_distrib,Fintype.expect_const,Finset.expect_sum_comm]
  refine add_le_add le_rfl ?_
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ ↦ block k j hw hm hj hr b U P (hf i) hc)

end

/-! ## A change of index in the hint comparison -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "d" => aux k
local notation "M" => count k
local notation "w" => width (FreeSet.index k)
local notation "L" => ((aux k)*(aux k))
local notation "Observe" => SquarePad.Input k → ProbComp Bool

open PrefixLists (wide packed key)
variable (j : ℕ)
local notation "q₀" => modulus (FreeSet.index j)
local notation "w₀" => width (FreeSet.index j)
local notation "chi₀" => narrow (FreeSet.index j)
local notation "T" => count j
local notation "u" => aux j

variable {r m : ℕ}

theorem finite (hw : w₀ ≤ w) (hm : L ≤ T) (hj : T ≤ M) (hd : 3 ≤ d)
    (hr : r+u=d) (P : Polynomial ℕ) (F : Observe)
    (hf : ∀ y, Mixture (OneSquare.signals k) (fun X ↦ F (y,X)) (P.eval k))
    (hg : PrefixLists.Covers k hr m F)
    {δ : ℝ} (hc : SmallCost q₀ u T w₀ ((PrefixLists.budget P).eval k) chi₀ δ) :
    SquarePad.gap k F ≤ (ProductBaseline.err k + error k j) + (m:ℝ)*δ := by
  rw [SquarePad.gap,PrefixLists.linked k r,PrefixLists.separate k r]
  refine uniform_average _ _ fun h ↦ ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  rw [BlockLWE.split (PrefixPrivacy.split hr)]
  refine Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_
  obtain ⟨selHint,ht⟩ := hg h b
  choose sel he using ht
  have htest (i : Fin m) : Mixture (OneSquare.signals k) (PrefixLists.adjust k F h (selHint i))
      ((SquarePad.expense+P).eval k) := by
    rw [Polynomial.eval_add]
    exact NativeCoupled.compose (D := fun X ↦ F (selHint i,X)) (write k h) (SquarePad.translate k h)
      (hf (selHint i))
  have hres := list k j hw hm hj hd hr b _ _ htest hc sel
  have heq (x : Bits u) : PrefixLists.adjust k F h (selHint (sel x)) =
      PrefixLists.adjust k F h (PrefixLists.relabel k r (key k hr b x) h) := funext fun X ↦ (he x _).symm
  simp only [heq,Fintype.card_fin] at hres
  exact hres

end

end FormalProof4FHE.LWE.GSWOneCircular.WiderRow
