import FormalProof4FHE.LWE.GSWOneCircularFreePatternCondition

/-! # A common test for changes chosen from the secret -/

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
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FirstParity (given)
open TriangleCenter (yes)
open NativeBias (iid_average)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open SignedError (symmetric)
open TriangleWeak (levels)

open HintHole (patch genuine at_secret)

open HintPattern (tags)
open HintVote (reference polarity orient either decision deviation)

/-! ## A test with uniform control over changes chosen from the secret -/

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
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "T" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "src" => IntervalTriangle.source k
local notation "cost" => FirstMask.price (aux k) (Nat.choose (aux k) 2) (width (FreeSet.index k))
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Z" => IntervalOrdinary.correction k
local notation "sym" => symmetric (narrow (FreeSet.index k))
local notation "both" => ProbComp.sampleIID (Nat.choose (aux k) 2)
  (symmetric (narrow (FreeSet.index k)))

theorem matched (he : 2*B+4 ≤ S) (hv : B ≤ v) (c : Col) (s : Ks) (r : ℕ) (F : offer) :
    ∃ a : Bool, |score (given sym Z s) (test k c a (TriangleWeak.reader k r F)) -
      SumVotes.left k r F| ≤ HintHole.allowance k r := by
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
  refine OffColumn.keep c (patch k c a) S t B s e _ hb (genuine k c s)
    (TriangleWeak.reader k r F) p _ fun f hf ↦ ?_
  refine WideCenter.ballot k F s f (fun j ↦ (hf j).trans ?_) r
  exact (show B+(S*B+S) ≤ B+2*(S*B+S) by omega).trans (HintHole.limit k he)

noncomputable def branch (c : Col) (r : ℕ) (F : offer) (a : Bool) : Test :=
  orient (polarity k r F) (test k c a (TriangleWeak.reader k r F))

noncomputable def votes (c : Col) (r : ℕ) (F : offer) : Test :=
  either (branch k c r F)

theorem build (c : Col) (r : ℕ) (P : Polynomial ℕ) (F : offer)
    (hf : Mixture (wires k) F (P.eval k)) :
    Mixture T (votes k c r F) ((HintVote.budget r P).eval k) := by
  simp only [HintVote.budget,Polynomial.eval_add,Polynomial.eval_one]
  exact HintVote.build (fun a ↦ HintVote.direction (polarity k r F)
    (efficient k _ (TriangleWeak.efficient k r P _ hf) c a))

theorem correct (he : 2*B+4 ≤ S) (hv : B ≤ v) (c : Col) (s : Ks) (r : ℕ) (F : offer) :
    HintVote.target k r F - HintHole.allowance k r ≤ score (given sym Z s) (votes k c r F) := by
  obtain ⟨a,ha⟩ := matched k he hv c s r F
  refine le_trans ?_ (HintVote.lower _ (branch k c r F) a)
  rw [branch,decision]
  rw [← deviation (polarity k r F)] at ha
  exact sub_le_iff_le_add.mpr (by unfold HintVote.target; linarith [(abs_le.mp ha).1])

noncomputable def costAt (c : Col) (r : ℕ) (F : offer) (s : Ks) :=
  price k c false (TriangleWeak.reader k r F) s + price k c true (TriangleWeak.reader k r F) s

theorem incorrect (c : Col) (s : Ks) (r : ℕ) (F : offer) (p : Rows) (hp : p c = true) :
    score (given sym (tags k p) s) (votes k c r F) ≤ 2 * reference k r F + costAt k c r F s := by
  have h (a : Bool) : score (given sym (tags k p) s) (branch k c r F a) ≤
      reference k r F + price k c a (TriangleWeak.reader k r F) s := by
    rw [branch,decision]
    apply sub_le_iff_le_add'.mp
    apply (abs_le.mp _).2
    rw [HintVote.reference,deviation]
    exact point k c a _ s p hp
  refine (HintVote.upper _ (branch k c r F)).trans ?_
  unfold costAt
  linarith [h false,h true]

end

/-! ## One comparison for every change pattern at the same secret -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "offer" => ViewObserver k
local notation "n" => Nat.choose (aux k) 2
local notation "S" => WideCenter.radius k
local notation "Test" => IntervalTriangle.Table k → ProbComp Bool
local notation "T" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Z" => IntervalOrdinary.correction k
local notation "sym" => symmetric (narrow (FreeSet.index k))
local notation "fee" a:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) (aux k) (count k)
  (width (FreeSet.index k)) a (narrow (FreeSet.index k)) δ

noncomputable def agree (r : ℕ) (F : offer) : Test :=
  HintAgreement.every n (fun c ↦ votes k c r F)

theorem efficient_all (r : ℕ) (P : Polynomial ℕ) (F : offer)
    (hf : Mixture (wires k) F (P.eval k)) :
    Mixture T (agree k r F) ((HintAgreement.budget r P).eval k) := by
  apply TableMoment.grow (HintAgreement.size_bound (fun c ↦ build k c r P _ hf))
  simp only [HintAgreement.budget,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_one,size_eq]
  exact Nat.mul_le_mul_right _ (SumVotes.columns k)

noncomputable def loss (r : ℕ) (F : offer) (s : Ks) :=
  ∑ c, costAt k c r F s

theorem component (c : Col) (s : Ks) (r : ℕ) (F : offer) :
    costAt k c r F s ≤ loss k r F s :=
  Finset.single_le_sum (f := fun j ↦ costAt k j r F s)
    (fun _ _ ↦ add_nonneg (nonneg _ _ _ _ _) (nonneg _ _ _ _ _)) (Finset.mem_univ c)

theorem loss_nonneg (s : Ks) (r : ℕ) (F : offer) :
    0 ≤ loss k r F s :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (nonneg _ _ _ _ _) (nonneg _ _ _ _ _)

theorem all_good (he : 2*B+4 ≤ S) (hv : B ≤ v) (s : Ks) (r : ℕ) (F : offer) :
    1 - score (given sym Z s) (agree k r F) ≤
      (n:ℝ) * (1 - TriangleWeak.outcome k r F + HintHole.allowance k r) := by
  refine HintAgreement.lower _ _ fun c ↦ ?_
  linarith [correct k he hv c s r F,(HintPattern.limits k r F).2,HintVote.difference k r F]

theorem all_bad (s : Ks) (r : ℕ) (F : offer) (p : Rows) (hp : ∃ c, p c = true) :
    score (given sym (tags k p) s) (agree k r F) ≤
      2*(1 - TriangleWeak.outcome k r F) + loss k r F s := by
  obtain ⟨c,hc⟩ := hp
  refine (HintAgreement.upper _ _ c).trans ((incorrect k c s r F p hc).trans ?_)
  linarith [component k c s r F,(HintPattern.limits k r F).1,HintVote.difference k r F]

theorem bound (P : Polynomial ℕ) (r : ℕ) (F : offer)
    (hf : Mixture T (TriangleWeak.reader k r F) (P.eval k))
    {δ : ℝ} (hc : fee ((FirstMask.budget (FirstMask.budget P)).eval k) δ) :
    (𝔼 s, loss k r F s) ≤ (n:ℝ) * ((charge k + (δ+δ)) + (charge k + (δ+δ))) := by
  unfold loss
  rw [Finset.expect_sum_comm]
  have h (c : Col) : (𝔼 s, costAt k c r F s) ≤ (charge k + (δ+δ)) + (charge k + (δ+δ)) := by
    unfold costAt
    rw [Finset.expect_add_distrib]
    exact add_le_add (average k c false P hf hc) (average k c true P hf hc)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun c _ ↦ h c)

end

/-! ## Negligible mean loss for arbitrary patterns depending on the secret -/

section

theorem uniform (hl : OuterLWE.Secure FreeSet.index aux) (r : ℕ)
    (P : Polynomial ℕ) (F : Observers) (hf : Small F P) :
    negligible (fun i ↦ ENNReal.ofReal (𝔼 s, loss i r (F i) s)) := by
  obtain ⟨δ,_,hn,hc⟩ := OuterLWE.uniform_cost FreeSet.index aux hl
    (FirstMask.budget (FirstMask.budget (TriangleWeak.budget r P)))
  have hh := negligible_ofReal_add small (negligible_ofReal_add hn hn)
  have hm (i : ℕ) : (aux i).choose 2 ≤ (size^2).eval i := by
    simpa only [Polynomial.eval_pow,size_eq] using SumVotes.columns i
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_)
    (TriangleWeak.multiply _ hm (negligible_ofReal_add hh hh))
  exact bound i _ r _ (TriangleWeak.efficient i r P _ (hf i)) (hc i)

end

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Tag" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "sym" => symmetric (narrow (FreeSet.index k))

def altered (p : Ks → Rows) (s : Ks) : Tag := tags k (p s) s

theorem average_bad (r : ℕ) (F : offer) (p : Ks → Rows) (hp : ∀ s, ∃ c, p s c = true) :
    score (PackedTriangle.source sym (altered k p)) (agree k r F) ≤
      2*(1 - TriangleWeak.outcome k r F) + 𝔼 s, loss k r F s := by
  rw [FirstParity.marginal]
  have h (s : Ks) : score (given sym (altered k p) s) (agree k r F) ≤
      2*(1 - TriangleWeak.outcome k r F) + loss k r F s := by
    simpa only [TapePrivacy.score_eq,altered] using all_bad k s r F (p s) (hp s)
  refine (Finset.expect_le_expect (fun s _ ↦ h s)).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]

theorem message (a : Rows) (f : Ks → Ks) (r : ℕ) (F : offer)
    (h : ∀ s, ∃ c : Col, s (VertexMessage.owner k a c) ≠ f s (VertexMessage.owner k a c)) :
    VertexMessage.mean k a f (agree k r F) ≤
      2*(1 - TriangleWeak.outcome k r F) + 𝔼 s, loss k r F s := by
  let p : Ks → Rows := fun s ↦ VertexMessage.discrepancy k a s (f s)
  have hp (s : Ks) : ∃ c, p s c = true := by
    obtain ⟨c,hc⟩ := h s
    exact ⟨c,by simp [p,VertexMessage.discrepancy,hc]⟩
  have hh := average_bad k r F p hp
  simpa only [FirstParity.marginal,VertexMessage.mean,VertexMessage.sample,
    TapePrivacy.score_eq,altered,p,VertexMessage.exact] using hh

end

end FormalProof4FHE.LWE.GSWOneCircular.FreePattern
