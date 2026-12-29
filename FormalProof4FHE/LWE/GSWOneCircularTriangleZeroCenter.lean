import FormalProof4FHE.LWE.GSWOneCircularTriangleWeakSecurity

/-! # Reconstructing the zero baseline from the low digits of the genuine table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TriangleZero
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open NativeTriangle (low move test)
open Tangent.Clique.Direct.Complement (zero_score)
open Restriction (Masks)
open TriangleCenter (yes)
open Recycle (encode)
open FormalProof4FHE.BlockBinary

/-! ## Adding ordinary rows for a complementary binary secret -/

section

variable {q d l n m : ℕ} [NeZero q] (e : Fin d ⊕ Fin l ≃ Fin n)
local notation "Mid" => BatchTranscript (ZMod q) d m
local notation "Raw" => BatchTranscript (ZMod q) n m

def extend (F : Raw → ProbComp Bool) (X : Mid) : ProbComp Bool := do
  let c ← $ᵗ Bits l
  let A ← $ᵗ Masks q l m
  F (PartialSearch.extend e X c A)

theorem mean (χ : ProbComp (ZMod q)) (F : Raw → ProbComp Bool) :
    (𝔼 s, score (Tangent.Twin.fixed χ m s) F) =
      score (Pair.instanceDraw n m χ) (fun X ↦ F X.2) := by
  have h : Pair.instanceDraw n m χ >>= (fun X ↦ F X.2) =
      (($ᵗ Bits n) >>= fun s ↦ Tangent.Twin.fixed χ m s >>= F) := by
    simp only [Pair.instanceDraw,Tangent.Twin.fixed,bind_assoc,LawfulMonad.pure_bind]
  unfold score
  rw [h,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]

theorem honest (χ : ProbComp (ZMod q)) (F : Raw → ProbComp Bool) :
    (𝔼 s, score (Tangent.Twin.fixed χ m s) (extend e F)) =
    𝔼 s, score (Tangent.Twin.fixed χ m s) F := by
  rw [mean,mean]
  exact congrArg ENNReal.toReal (probOutput_congr (rfl : true = true)
    (PartialSearch.full_law e χ (fun _ ↦ F)))

theorem uniform (F : Raw → ProbComp Bool) :
    evalDist (($ᵗ Mid) >>= extend e F) = evalDist (($ᵗ Raw) >>= F) := by
  unfold extend
  rw [← Restriction.split_draw (Equiv.refl Mid)]
  rw [Restriction.rotate]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Bits l) (by simp)]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  conv_rhs => rw [← Restriction.split_draw (Equiv.refl Raw)]
  conv_rhs => rw [← Restriction.split_draw (Restriction.masks (q := q) (m := m) e)]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  let V := Equiv.addRight (vecMul (binaryEmbed b) B)
  exact evalDist_bind_bijective_uniform_cross V V.bijective
    (fun y ↦ F (Restriction.masks e (A,B),y))

end

/-! ## The low digits encode the stored zero branch -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "rad" => radiusAt k
local notation "retry" => retries k
local notation "offer" => ViewObserver k
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "u" => 2^(width k-width (FreeSet.index k)/3)
local notation "E" => IntervalTriangle.split k
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "cost" => IntervalTriangle.cost k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "zeroView" => GSWOneCircular.zero (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "M" => count k
local notation "µ" => noise k
local notation "Batch" => BatchTranscript (ZMod (modulus k)) (aux k) (count k)

def project (F : offer) : Batch → ProbComp Bool :=
  extend E (liftObserver g N pub F)

def read (F : offer) : Test :=
  test u v µ (fun _ ↦ 0) (project k F)

noncomputable def center (F : offer) (s : Ks) :=
  score (Tangent.Twin.fixed µ M s) (project k F)

theorem average (F : offer) : (𝔼 s, center k F s) = score zeroView F := by
  rw [zero_score]
  exact honest E µ (liftObserver g N pub F)

theorem fair_score (F : offer) : score ($ᵗ Batch) (project k F) = score fair F := by
  unfold score project
  rw [probOutput_congr rfl (uniform E (liftObserver g N pub F))]
  simp only [GSWOneCircular.ideal,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,LawfulMonad.pure_bind]
  rfl

theorem fair_bound (F : offer) : (𝔼 X : Tr, |yes (read k F X) - score fair F|) ≤ cost := by
  rw [← fair_score k F]
  refine le_trans (TriangleCenter.uniform (IntervalTriangle.small_split k)
    (IntervalTriangle.large_split k) µ (fun _ ↦ 0) (project k F)) ?_
  unfold IntervalTriangle.cost
  apply le_add_of_nonneg_left
  unfold NativeTriangle.realCost Reduction.loss Recycle.cost
  positivity

def Bounded (f : Ys) :=
  ∀ i, (LatticeCrypto.centeredRepr (low (IntervalTriangle.small_split k) (f i))).natAbs ≤ B

theorem signal (s : Ks) (f : Ys)
    (hf : ∀ i, (LatticeCrypto.centeredRepr (f i)).natAbs ≤ B) :
    Bounded k (f + Triangle.signal b s) := by
  intro i
  rw [Pi.add_apply,map_add,NativeTriangle.low_signal _ s
    (pow_dvd_pow 2 (IntervalTriangle.widths k).1), add_zero]
  exact (NativeTriangle.low_small _ (f i)).trans (hf i)

theorem zero_bound (F : offer) (s : Ks) (f : Ys) (hf : Bounded k f) :
    (𝔼 A : As, |yes (read k F (FirstMask.draw s f A)) - center k F s|) ≤ cost := by
  have hh := TriangleCenter.real (IntervalTriangle.small_split k)
    (IntervalTriangle.large_split k) rad retry (fun _ ↦ 0) (project k F) s
    f B hf
  have hm : move (project k F) 0 = project k F := by funext X; simp [move]
  simp only [hm] at hh
  refine le_trans (le_of_eq ?_) (hh.trans ?_)
  · exact (Fintype.expect_equiv Recycle.rows _ _ fun _ ↦ rfl).symm
  unfold IntervalTriangle.cost NativeTriangle.realCost
  exact le_trans (le_add_of_nonneg_right (by unfold Reduction.loss; positivity))
    (le_add_of_nonneg_right (by unfold Recycle.cost; positivity))

end

end FormalProof4FHE.LWE.GSWOneCircular.TriangleZero
