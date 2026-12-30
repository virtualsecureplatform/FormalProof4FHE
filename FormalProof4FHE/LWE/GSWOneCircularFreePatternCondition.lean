import FormalProof4FHE.LWE.GSWOneCircularOffColumnRemove

/-! # Uniform control at a selected wrong position -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FreePattern
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FirstParity (given)
open NativeBias (iid_average)

open SampleMix (fixed)
open SignedError (symmetric)
open PairSyndrome (cut hint pad)
open ProjectedTags (phase)

open HintHole (patch sign wrong lifted at_secret)

open HintPattern (tags)

/-! ## A pointwise comparison for all patterns with an incorrect hint -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "n" => Nat.choose (aux k) 2
local notation "S" => WideCenter.radius k
local notation "t" => WideCenter.depth k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "T" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "g" => PairSyndrome.halfStep k
local notation "sym" => symmetric (narrow (FreeSet.index k))

def test (c : Col) (a : Bool) (F : Test) : Test :=
  OffColumn.applyAt c (patch k c a) S t F

theorem efficient (P : Polynomial ℕ) {F : Test} (hf : Mixture T F (P.eval k))
    (c : Col) (a : Bool) : Mixture T (test k c a F) ((FirstMask.budget P).eval k) := by
  apply TableMoment.grow (OffColumn.size_bound c (patch k c a) S t hf)
  have h := FirstMask.bound k P
  unfold FirstMask.gates at h
  omega

theorem selected (c : Col) (a : Bool) (s : Ks) :
    wrong k c s c + phase s (patch k c a) c = g ∨
    wrong k c s c + phase s (patch k c a) c = -g := by
  rw [lifted,wrong,PairSyndrome.linear,← PairSyndrome.twice]
  have hv : hint k s (HintHole.one k c) c = !(s (Half.pair c).1 ^^ s (Half.pair c).2) := by
    simp [hint,pad,cut,HintHole.one]
  simp only [binaryEmbed,hv]
  cases a <;> cases s (Half.pair c).1 <;> cases s (Half.pair c).2 <;>
    simp

theorem other (p : Rows) (c : Col) (s : Ks) (j : Col) (hj : j ≠ c) :
    tags k p s j = 0 ∨ tags k p s j = g ∨ tags k p s j = -g ∨
    tags k p s j = g+g ∨ tags k p s j = -(g+g) := by
  rw [HintPattern.entry]
  split
  · rcases sign k j s with h|h
    · exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr (Or.inl h))
  rw [← HintHole.off k c s j hj,PairSyndrome.twice]
  exact (HintHole.small_list k c s j hj).imp_right fun h ↦ by simp [h]

noncomputable def charge :=
  Reduction.loss n S t 2 + Reduction.loss n S t (2*B)

theorem small : negligible (fun i ↦ ENNReal.ofReal (charge i)) := by
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_)
    (negligible_ofReal_add SampleTest.small SampleTest.small)
  unfold charge SampleTest.charge Reduction.loss
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  ring_nf
  gcongr
  nlinarith [show 0 ≤ (2:ℝ)⁻¹ ^ WideCenter.depth i by positivity]

theorem erase (p : Rows) (c : Col) (hp : p c = true) (a : Bool) (s : Ks) (F : Test) :
    |score (given sym (tags k p) s) (test k c a F) -
      score (given sym (HintHole.residual k c) s) (test k c a F)| ≤ charge k := by
  rw [at_secret,at_secret]
  refine iid_average _ _ _ fun e he ↦ ?_
  have hb := SignedError.supported k _
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he c)
  have hu : tags k p s c = wrong k c s c := by simp [HintPattern.entry,hp]
  have ht := OffColumn.signed c (patch k c a) S t B s e (tags k p s) g hb
    (other k p c s) (by rw [hu]; exact selected k c a s) F
  rw [hu] at ht
  exact ht

end

/-! ## A bound independent of the entire pattern at the fixed secret -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "T" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "coin" => ($ᵗ IntervalTriangle.Table k)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "g" => PairSyndrome.halfStep k
local notation "sym" => symmetric (narrow (FreeSet.index k))
local notation "fee" a:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) (aux k) (count k)
  (width (FreeSet.index k)) a (narrow (FreeSet.index k)) δ

noncomputable def difference (c : Col) (F : Test) (s : Ks) :=
  |score (given sym (HintHole.residual k c) s) F - score coin F|

theorem ordinary (c : Col) (P : Polynomial ℕ) {F : Test} (hf : Mixture T F (P.eval k))
    {δ : ℝ} (hc : fee ((FirstMask.budget P).eval k) δ) :
    (𝔼 s, difference k c F s) ≤ δ + δ := by
  let f (s : Ks) (x : R) := |score (given sym (fun _ ↦ Pi.single c x) s) F - score coin F|
  have h (x : R) : (𝔼 s, f s x) ≤ δ := by
    have hh := SignedError.finite k P hf (HintHole.single k c x) hc
    have hz (s : Ks) : phase s (HintHole.single k c x) = Pi.single c x := by
      simp [ProjectedTags.phase,HintHole.single]
    simpa only [hz,f,TapePrivacy.score_eq] using hh
  unfold difference
  refine le_trans ?_ (add_le_add (h g) (h (-g)))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  have hx : |score (given sym (HintHole.residual k c) s) F - score coin F| = f s (wrong k c s c) := by
    simp only [f,TapePrivacy.score_eq,HintHole.residual]
  rw [hx]
  rcases sign k c s with hs|hs
  · rw [hs]; exact le_add_of_nonneg_right (abs_nonneg _)
  rw [hs]; exact le_add_of_nonneg_left (abs_nonneg _)

noncomputable def price (c : Col) (a : Bool) (F : Test) (s : Ks) :=
  charge k + difference k c (test k c a F) s

theorem nonneg (c : Col) (a : Bool) (F : Test) (s : Ks) : 0 ≤ price k c a F s := by
  unfold price charge difference Reduction.loss
  positivity

theorem point (c : Col) (a : Bool) (F : Test) (s : Ks) (p : Rows) (hp : p c = true) :
    |score (given sym (tags k p) s) (test k c a F) - score coin F| ≤ price k c a F s := by
  have hh : score coin (test k c a F) = score coin F := OffColumn.uniform _ _ _ _ _
  unfold price difference
  rw [hh]
  exact (abs_sub_le _ _ _).trans (add_le_add (erase k p c hp a s F) le_rfl)

theorem average (c : Col) (a : Bool) (P : Polynomial ℕ) {F : Test} (hf : Mixture T F (P.eval k))
    {δ : ℝ} (hc : fee ((FirstMask.budget (FirstMask.budget P)).eval k) δ) :
    (𝔼 s, price k c a F s) ≤ charge k + (δ+δ) := by
  simp only [price,Finset.expect_add_distrib,Finset.expect_const,Finset.univ_nonempty]
  exact add_le_add le_rfl (ordinary k c _ (efficient k P hf c a) hc)
end

end FormalProof4FHE.LWE.GSWOneCircular.FreePattern
