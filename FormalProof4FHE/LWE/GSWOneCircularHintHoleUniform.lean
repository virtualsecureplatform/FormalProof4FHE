import FormalProof4FHE.LWE.GSWOneCircularHintHoleLaw

/-! # The two tests for a single missing linear hint -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintHole
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FirstParity (given)
open TriangleCenter (yes)
open NativeBias (iid_average uniform_average)
open InPlaceTest (allowance)

open SampleMix (fixed)
open SignedError (symmetric)
open PairSyndrome (hint)
open ProjectedTags (phase)
open TriangleWeak (levels)

/-! ## The wrong completion of one missing linear hint is controlled by ordinary LWE after mixing -/

section

/-! ## Only two public shifts remain in the incorrect completion -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "H" => (2 : ZMod (modulus (FreeSet.index k)))^(width (FreeSet.index k) -
  width (FreeSet.index k)/3)
local notation "S" => WideCenter.radius k
local notation "t" => WideCenter.depth k
local notation "Tr" => IntervalTriangle.Table k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "T" => IntervalTriangle.signals k
local notation "Tag" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "coin" => ($ᵗ IntervalTriangle.Table k)
local notation "Ks" => Bits (aux k)
local notation "g" => PairSyndrome.halfStep k
local notation "sym" => symmetric (narrow (FreeSet.index k))
local notation "quad" => PackedTriangle.source (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k)
local notation "fee" a:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) (aux k) (count k)
  (width (FreeSet.index k)) a (narrow (FreeSet.index k)) δ

def test (c : Col) (a : Bool) (F : Test) : Test :=
  HalfMixer.applyAt c (patch k c a) S t F

theorem efficient (P : Polynomial ℕ) {F : Test} (hf : Mixture T F (P.eval k))
    (c : Col) (a : Bool) : Mixture T (test k c a F) ((FirstMask.budget P).eval k) := by
  apply TableMoment.grow (HalfMixer.size_bound c (patch k c a) S t hf)
  have h := FirstMask.bound k P
  unfold FirstMask.gates at h
  omega

def residual (c : Col) (s : Ks) : Tag := Pi.single c (wrong k c s c)

theorem drop (c : Col) (a : Bool) (F : Test) :
    |score quad (test k c a F ∘ swap k c) -
      score (PackedTriangle.source sym (residual k c)) (test k c a F)| ≤
      SampleTest.charge k := by
  rw [changed,SharedColumn.source,SharedColumn.source]
  refine uniform_average _ _ fun s ↦ iid_average _ _ _ fun e he ↦ ?_
  have hb := SignedError.supported k _
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he c)
  exact HalfMixer.erase c (patch k c a) S t B s e _ H hb
    (small_list k c s) (shifted k c a s) F

def single (c : Col) (x : R) : Tr := (0, Pi.single c x)

theorem ordinary (c : Col) (P : Polynomial ℕ) {F : Test} (hf : Mixture T F (P.eval k))
    {δ : ℝ} (hc : fee ((FirstMask.budget P).eval k) δ) :
    |score (PackedTriangle.source sym (residual k c)) F - score coin F| ≤ δ + δ := by
  let f (s : Ks) (x : R) := |score (given sym (fun _ ↦ Pi.single c x) s) F - score coin F|
  have h (x : R) : (𝔼 s, f s x) ≤ δ := by
    have hh := SignedError.finite k P hf (single k c x) hc
    have hz (s : Ks) : phase s (single k c x) = Pi.single c x := by
      simp [ProjectedTags.phase,single]
    simpa only [hz,f,TapePrivacy.score_eq] using hh
  rw [FirstParity.marginal]
  conv_lhs => rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (score coin F),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (le_trans ?_ (add_le_add (h g) (h (-g))))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  have hx : |score (given sym (residual k c) s) F - score coin F| = f s (wrong k c s c) := by
    simp only [f,TapePrivacy.score_eq,residual]
  rw [hx]
  rcases sign k c s with hs|hs
  · rw [hs]; exact le_add_of_nonneg_right (abs_nonneg _)
  rw [hs]; exact le_add_of_nonneg_left (abs_nonneg _)

theorem unmatched (P : Polynomial ℕ) {F : Test} (hf : Mixture T F (P.eval k))
    {δ : ℝ} (hc : fee ((FirstMask.budget (FirstMask.budget P)).eval k) δ)
    (c : Col) (a : Bool) :
    |score quad (test k c a F ∘ swap k c) - score coin F| ≤ SampleTest.charge k + (δ+δ) := by
  have h := ordinary k c _ (efficient k P hf c a) hc
  unfold test at h
  rw [HalfMixer.uniform] at h
  exact (abs_sub_le _ _ _).trans (add_le_add (drop k c a F) h)

end

end

/-! ## The matching linear hint and the original compiled vote -/

section

/-! ## The correct completion matches one of two tests at each fixed secret -/

section

theorem plenty : ∀ᶠ i in atTop, 2*narrowPrecision (FreeSet.index i)+4 ≤ WideCenter.radius i := by
  filter_upwards [FreeSet.growing.eventually (eventually_ge_atTop (18*5)),eventually_ge_atTop 5]
    with i hr hi
  have hx : narrowPrecision (FreeSet.index i) ≤ (i+1)^4 :=
    Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer i)) _
  have hh : 1 ≤ (i+1)^4 := Nat.succ_le_of_lt (by positivity)
  exact (show 2*narrowPrecision (FreeSet.index i)+4 ≤ (i+1)^5 by
    rw [pow_succ]; nlinarith).trans (WideCenter.power i 5 (by omega) hr)

end

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "offer" => ViewObserver k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "honest" => GSWOneCircular.real (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "S" => WideCenter.radius k
local notation "t" => WideCenter.depth k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "src" => IntervalTriangle.source k
local notation "cost" => FirstMask.price (aux k) (Nat.choose (aux k) 2) (width (FreeSet.index k))
local notation "Ks" => Bits (aux k)
local notation "Z" => IntervalOrdinary.correction k
local notation "sym" => symmetric (narrow (FreeSet.index k))
local notation "both" => ProbComp.sampleIID (Nat.choose (aux k) 2)
  (symmetric (narrow (FreeSet.index k)))

noncomputable def allowance (r : ℕ) :=
  2^(levels k r) * WideCenter.cost k + 2^(levels k r) * IntervalTriangle.cost k

theorem limit (he : 2*B+4 ≤ S) : B+2*(S*B+S) ≤ WideCenter.room k := by
  change B+2*(S*B+S) ≤ S^2
  nlinarith only [he,Nat.mul_le_mul_left S he]

theorem matched (he : 2*B+4 ≤ S) (hv : B ≤ v) (c : Col) (s : Ks) (r : ℕ) (F : offer) :
    ∃ a : Bool, |score (given sym Z s) (test k c a (TriangleWeak.reader k r F)) -
      SumVotes.left k r F| ≤ allowance k r := by
  let a := s (Half.pair c).2
  let p := VoteCurve.curve (levels k r) (yes (VoteCurve.toss (honest >>= F) (fair >>= F)))
    (score honest F)
  have h : |SumVotes.left k r F - p| ≤ 2^(levels k r) * IntervalTriangle.cost k :=
    VoteCurve.transport src (TriangleShuffle.reader k F) _ (honest >>= F) (levels k r)
      (TriangleShuffle.source k hv F)
  refine ⟨a,(abs_sub_le _ p _).trans (add_le_add ?_ ((abs_sub_comm _ _).le.trans h))⟩
  rw [at_secret]
  conv_lhs => rhs; rw [← expectation_const both p]
  refine iid_average _ _ _ fun e he' ↦ ?_
  have hb (j : Col) := SignedError.supported k _
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he' j)
  refine HalfMixer.keep c (patch k c a) S t B s e _ hb (genuine k c s)
    (TriangleWeak.reader k r F) p _ fun f hf ↦ ?_
  exact WideCenter.ballot k F s f (fun j ↦ (hf j).trans (limit k he)) r

end

end

/-! ## One negligible bound at every possible missing position -/

section

/-! ## A uniform comparison for the two possible endpoint corrections -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Ks" => Bits (aux k)
local notation "Z" => IntervalOrdinary.correction k
local notation "sym" => symmetric (narrow (FreeSet.index k))
local notation "quad" => PackedTriangle.source (symmetric (narrow (FreeSet.index k)))
  (IntervalOrdinary.correction k)

def Close (r : ℕ) (F : offer) (δ : ℝ) :=
  ∀ c : Col,
    (∀ s : Ks, ∃ a : Bool,
      |score (given sym Z s) (test k c a (TriangleWeak.reader k r F)) -
        SumVotes.left k r F| ≤ δ) ∧
    (∀ a : Bool,
      |score quad (test k c a (TriangleWeak.reader k r F) ∘ swap k c) -
        SumVotes.right k r F| ≤ δ)

end

theorem small (r : ℕ) : negligible (fun i ↦ ENNReal.ofReal (allowance i r)) := by
  have h (i : ℕ) : 2^(levels i r) ≤ (TriangleWeak.cap r).eval i :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 5) _).trans (TriangleWeak.upper i r)
  have hh := TriangleWeak.multiply (TriangleWeak.cap r) h IntervalTriangle.small_cost
  simpa only [allowance,Nat.cast_pow,Nat.cast_ofNat] using!
    negligible_ofReal_add (WideCenter.ballot_small r) hh

theorem uniform (hl : OuterLWE.Secure FreeSet.index aux) (r : ℕ)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∀ᶠ i in atTop, Close i r (F i) (δ i) := by
  obtain ⟨ε,hp,he,hc⟩ := OuterLWE.uniform_cost FreeSet.index aux hl
    (FirstMask.budget (FirstMask.budget (TriangleWeak.budget r P)))
  let f (i : ℕ) := SampleTest.charge i + (ε i + ε i)
  refine ⟨fun i ↦ allowance i r + f i,negligible_ofReal_add (small r)
    (negligible_ofReal_add SampleTest.small (negligible_ofReal_add he he)),?_⟩
  filter_upwards [plenty,IntervalTriangle.enough] with i hi hv
  intro c
  have hw (s : Bits (aux i)) := matched i hi hv c s r (F i)
  have hq : 0 ≤ f i := by
    have hh := hp i
    unfold f SampleTest.charge Reduction.loss
    positivity
  have hz : 0 ≤ allowance i r := by
    obtain ⟨_,ht⟩ := hw (fun _ ↦ false)
    exact (abs_nonneg _).trans ht
  refine ⟨fun s ↦ ?_,fun a ↦ ?_⟩
  · obtain ⟨a,ha⟩ := hw s
    exact ⟨a,ha.trans (le_add_of_nonneg_right hq)⟩
  exact (unmatched i _ (TriangleWeak.efficient i r P (F i) (hf i)) (hc i) c a).trans
    (le_add_of_nonneg_left hz)

end

end FormalProof4FHE.LWE.GSWOneCircular.HintHole
