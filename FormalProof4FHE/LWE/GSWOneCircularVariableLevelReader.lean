import FormalProof4FHE.LWE.GSWOneCircularVariableLevelBounds

/-! # The stored observer at a variable product level -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VariableLevel
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open Extrapolate (score)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open IntervalCover (noise radiusAt)
open FreeSet (aux)
open TriangleCenter (center yes)
open TriangleShuffle (shuffle cut masks)
open SignedError (signs)
open Parity (combine)
open FirstMask (draw)

/-! ## Conditional acceptance after random binary secret complements -/

section
variable (k z : ℕ)
local notation "levels" => (width (FreeSet.index k) / 3)
local notation "a" => (width k - z)
local notation "b" => (width (FreeSet.index k) - z)
local notation "l" => 2^(width k - width (FreeSet.index k))
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "E" => IntervalTriangle.split k
local notation "rad" => radiusAt k
local notation "retry" => retries k
local notation "offer" => ViewObserver k
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)

theorem signed (y : Ks) (f : Ys) (hf : Fits k z f) : Fits k z (signs (cut y) f) := by
  refine ⟨fun i ↦ (TriangleShuffle.error y f i).le.trans (hf.1 i),fun i ↦ ?_⟩
  cases h : cut y i <;>
    simpa [signs,SignedError.act,h,LatticeCrypto.centeredRepr_natAbs_neg] using hf.2 i

theorem fair_bound (F : offer) :
    (𝔼 X : Tr, |yes (observer k z F X) - score fair F|) ≤ IntervalTriangle.cost k := by
  unfold score
  rw [← probOutput_congr rfl (Core.uniform_law E g pub F)]
  refine le_trans (TriangleCenter.uniform (IntervalTriangle.small_split k) (IntervalTriangle.large_split k)
    (UniformInterval.sample (modulus k) rad retry) (NativeTriangle.correction E g pub a l)
      (Restriction.reduce E g pub F)) ?_
  unfold IntervalTriangle.cost
  apply le_add_of_nonneg_left
  unfold NativeTriangle.realCost Reduction.loss Recycle.cost
  positivity

theorem formula (F : offer) (X : Tr) :
    yes (reader k z F X) = 𝔼 r : Ks, yes (observer k z F (shuffle b r X)) := by
  simp only [reader,OrderRank.chooseTest,Function.comp_apply,TriangleCenter.yes,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]

theorem ideal (F : offer) :
    (𝔼 X : Tr, |yes (reader k z F X) - score fair F|) ≤ IntervalTriangle.cost k := by
  have he (X : Tr) :
      |yes (reader k z F X) - score fair F| ≤
        𝔼 r : Ks, |yes (observer k z F (shuffle b r X)) - score fair F| := by
    rw [formula]
    refine le_trans ?_ (Finset.abs_expect_le _ _)
    rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  refine le_trans (Finset.expect_le_expect fun X _ ↦ he X) ?_
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro r _
  refine le_trans (le_of_eq ?_) (fair_bound k z F)
  exact Fintype.expect_equiv (shuffle b r) _ _ fun _ ↦ rfl

theorem honest_average (hz : z ≤ levels) (F : offer) (s : Ks) (f : Ys)
    (hf : Fits k z f) :
    (𝔼 A : As, |yes (reader k z F (draw s (f + Triangle.signal b s) A)) -
      score honest F|) ≤ cost k z := by
  have ht : (𝔼 r : Ks, center k F (combine s r)) = score honest F := by
    rw [← TriangleCenter.mean]
    apply Fintype.expect_equiv (Parity.flipBy s)
    intro r
    rfl
  let X (A : As) := draw s (f + Triangle.signal b s) A
  have hx (A : As) :
      |yes (reader k z F (X A)) - score honest F| ≤
        𝔼 r : Ks, |yes (observer k z F (shuffle b r (X A))) - center k F (combine s r)| := by
    rw [formula,← ht,← Finset.expect_sub_distrib]
    exact Finset.abs_expect_le _ _
  refine le_trans (Finset.expect_le_expect fun A _ ↦ hx A) ?_
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro r _
  refine le_trans (le_of_eq ?_) (point k z hz F (combine s r)
    (signs (cut r) f) (signed k z r f hf))
  refine Fintype.expect_equiv (masks b r) _ _ fun A ↦ ?_
  unfold X
  rw [TriangleShuffle.apply_draw]

end

/-! ## One circuit bound for all choices of the product level -/

section
variable (k z : ℕ)
local notation "W" => width k
local notation "w" => width (FreeSet.index k)
local notation "levels" => (width (FreeSet.index k) / 3)
local notation "a" => (width k - z)
local notation "b" => (width (FreeSet.index k) - z)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "p" => modulus (FreeSet.index k)
local notation "q" => modulus k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "E" => IntervalTriangle.split k
local notation "offer" => ViewObserver k
local notation "S" => IntervalTriangle.signals k

open ShiftSecret (move)
open SignedError (turn)
open TriangleShuffle (offset)
open NativeOrbit (jointly)

theorem compile (P : Polynomial ℕ) (F : offer)
    (hf : Mixture (StoredParity.Circuit.wires k) F (P.eval k)) :
    Mixture S (observer k z F) ((NativeTriangle.budget P).eval k) := by
  obtain ⟨hr,hs,hw⟩ := IntervalTriangle.widths k
  obtain ⟨I,hI,x,f,hx,ht,he,ha⟩ := NativeTriangle.randomized E g pub a
    (show q = 2^W by unfold modulus; rfl) (show p = 2^w by unfold modulus; rfl)
    (show v = 2^levels from rfl) rfl rfl (IntervalTriangle.lift k) (IntervalTriangle.large_split k)
    (hr.trans hs) hw (noise k) (IntervalTriangle.exterior k E P F hf)
  exact ⟨I,hI,x,f,hx,ht,fun i ↦ (he i).budget (IntervalTriangle.gate_bound k P),ha⟩

theorem efficient (P : Polynomial ℕ) (F : offer)
    (hf : Mixture (StoredParity.Circuit.wires k) F (P.eval k)) :
    Mixture S (reader k z F) ((TriangleShuffle.budget P).eval k) := by
  unfold reader TriangleShuffle.budget
  apply OrderRank.choose_size
  intro y
  have h₁ := compile k z P F hf
  have h₂ := SignedError.build k (NativeTriangle.budget P) (cut y) (offset b y) h₁
  have h₃ := ShiftSecret.build k (FirstMask.budget (NativeTriangle.budget P)) y h₂
  have hh : observer k z F ∘ shuffle b y =
      (observer k z F ∘ turn (cut y) (offset b y)) ∘ move y := rfl
  rw [hh]
  exact h₃

theorem jointly_size (P : Polynomial ℕ) (F : offer)
    (hf : Mixture (StoredParity.Circuit.wires k) F (P.eval k)) :
    Mixture S (jointly (reader k z F) (reader k z F)) ((UniversalShuffle.budget P).eval k) := by
  rw [UniversalShuffle.budget,Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one]
  have h := efficient k z P F hf
  exact NativeOrbit.jointly_size h h

end

end FormalProof4FHE.LWE.GSWOneCircular.VariableLevel
