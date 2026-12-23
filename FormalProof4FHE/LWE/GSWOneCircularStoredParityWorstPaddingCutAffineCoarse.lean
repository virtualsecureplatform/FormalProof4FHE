import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAffineSecurity

/-! # The carry truncation error is negligible for affine responses -/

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

open scoped Topology

noncomputable def truncation (i : ℕ) := coarsePenalty i (carryMod i)
  (dimension i*coarseUnit i + rootRadius i)

theorem truncation_negligible :
    negligible (fun i ↦ ENNReal.ofReal (truncation i)) := by
  have hn (i : ℕ) : 0 ≤ truncation i := by
    unfold truncation coarsePenalty
    positivity
  rw [negligible_ofReal_iff hn]
  intro a
  have hv : Tendsto (fun j : ℕ ↦ 1 / ((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ ↦ show (j:ℝ) ≤ j + 1 by linarith) tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun j ↦ mul_nonneg (by positivity) (hn j)) ?_ hv
  filter_upwards [coarse_small ((Polynomial.X+1)*Polynomial.X^a)] with i hi'
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Polynomial.eval_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at hi'
  rw [le_div_iff₀ (by positivity)]
  unfold truncation
  linarith only [hi']

def deletePair (s : Secret k) (X : PairRows) : PairRows :=
  (X.1,fun j ↦ ((X.2 j).1,(X.2 j).2 - productBit k s j))

omit [NeZero u] in
theorem delete_exact (A : PairMasks) (s : Secret k) (e : Edge k → ℤ) :
    deletePair k s (carryView k A s e) = bareView k A s e := by
  apply Prod.ext
  · rfl
  funext j
  apply Prod.ext
  · rfl
  cases hx : s j.val.1 <;> cases hy : s j.val.2 <;>
    simp [deletePair,carryView,bareView,productBit,binaryEmbed,hx,hy]
  ring

noncomputable def planCoarseHit (P : LowPlan k u) (g : (PairRows) → Secret k) (d b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (g (respond k P s (deletePair k s (coarseView k d A s (integerBox k b x)))) = s)

theorem plan_coarse_le (P : LowPlan k u) (g : (PairRows) → Secret k)
    (d b : ℕ) (hd : 0 < d) :
    planCoarseHit k P g d b ≤ planHit k P g b + coarsePenalty k u (N*d+b) := by
  let r := N*d+b
  have hc : (𝔼 A : PairMasks, 𝔼 s : Secret k, flag (carryBorder k r A s)) ≤
      coarsePenalty k u r := by
    rw [Finset.expect_comm]
    refine le_trans (Finset.expect_le_expect (fun s _ ↦ carry_border_rate k (u := u) s r)) ?_
    rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
      Fintype.expect_eq_sum_div_card]
    have hz : (∑ s : Secret k, flag (s = fun _ ↦ false)) = 1 := by
      rw [Finset.sum_eq_single (fun _ ↦ false)]
      · simp [flag]
      · intro s _ hs
        simp [flag,hs]
      simp
    rw [hz]
    simp [Secret,coarsePenalty]
  refine le_trans ?_ (add_le_add le_rfl hc)
  unfold planCoarseHit planHit
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Edge k → Fin (2*b+1)))
    (flag (carryBorder k r A s)),← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro x _
  by_cases h : carryBorder k r A s
  · simp only [flag,ite_eq_left h]
    split <;> split <;> norm_num
  have he (j : Edge k) : (integerBox k b x j).natAbs ≤ b := by
    unfold integerBox
    have := (x j).isLt
    omega
  rw [coarse_exact k d b hd A s _ he h,delete_exact]
  simp [flag,h]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
