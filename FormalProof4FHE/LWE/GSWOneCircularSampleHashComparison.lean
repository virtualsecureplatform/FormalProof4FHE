import FormalProof4FHE.LWE.GSWOneCircularSampleHashLinear

/-! # One selected tag sum and the exact extra response -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SampleHash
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

open FirstParity (given)

open FixedBlock (fixed)

open FirstSample (put)
open Sketch (accept)

open FirstMask (draw)
open CleanSample (changeAt)

open LabelledHash (Coins)

/-! ## Recovering the signed high-digit comparison on a fixed error tape -/

section

variable {k d n p u B r : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "W" => width k
local notation "V" => Fin d → ZMod (modulus k)
local notation "mag" => LatticeCrypto.centeredRepr

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

variable (T : Finset (Fin n)) (c : Fin n)
local notation "Joint" => (BatchTranscript (ZMod (modulus k)) d n ×
  BatchTranscript (ZMod (modulus k)) d n) → ProbComp Bool
local notation "Words" => Coins n p
local notation "rate" b:arg => (((2*b+1:ℕ):ℝ))⁻¹
local notation "th" D:arg X:arg => (fun Y ↦ D (X,Y))
local notation "point" s:arg f:arg z:arg A:arg => draw s (f+z) A
local notation "challenge" s:arg a:arg e:arg =>
  put c (0 : BatchTranscript (ZMod (modulus k)) d n) a ((binaryEmbed s ⬝ᵥ a) + e)

noncomputable def high (h : R) (s : Ks) (D : Joint) (X : Tr) :=
  𝔼 a : V, changeAt c h (th D X) (challenge s a 0)

noncomputable def trial (h : R) (z : Ys) (B : ℕ) (D : Joint) (x : Words) (X : Tr) :=
  accept (simulate c x (body z x) (guess c B D) X) -
    accept (simulate c x (body z x) (pad c h (guess c B D)) X)

theorem normalize (s : Ks) (X : Tr) (f : Ys) (hr : r < W) (hB : 2*B ≤ 2^r)
    {h : R} (hd : 2^(r+1) ∣ h) (hb : ∀ x : Words, (mag (body f x)).natAbs ≤ B) (D : Joint) :
    (𝔼 x : Words, 𝔼 a : V,
      (accept (guess c B D (X,challenge s a (body f x))) -
      accept (pad c h (guess c B D) (X,challenge s a (body f x))))) =
      rate B * high c h s D X := by
  refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const Finset.univ_nonempty _)
  exact fun x _ ↦ CleanSample.scale_at c s 0 hr hB hd (hb x) (th D X)

theorem fixed_tape (s : Ks) (f z : Ys) (hw : Room k d n p u)
    (hr : r < W) (hB : 2*B ≤ 2^r) {h : R} (hd : 2^(r+1) ∣ h)
    (hb : ∀ x : Words, (mag (body f x)).natAbs ≤ B) (D : Joint) :
    |(𝔼 A : As, 𝔼 x : Words, trial c h z B D x (point s f z A)) -
      rate B * 𝔼 A : As, high c h s D (point s f z A)| ≤ 2 * loss p u B := by
  have h1 := replacement c s f z hw hb (guess c B D)
  have h2 := replacement c s f z hw hb (pad c h (guess c B D))
  rw [Finset.mul_expect]
  simp only [← normalize c s _ f hr hB hd hb D,trial,Finset.expect_sub_distrib]
  rw [sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem weighted {I : Type} [Fintype I] (P : ProbComp I) (g : I → ℝ) {δ : ℝ}
    (hg : ∀ i ∈ support P, |g i| ≤ δ) : |expectation P g| ≤ δ := by
  refine le_trans ?_ (expectation_const P δ).le
  unfold expectation
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  by_cases hi : i ∈ support P
  · rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hg i hi) ENNReal.toReal_nonneg
  simp [probOutput_eq_zero_of_not_mem_support hi]

end

/-! ## Averaging over the existing error distribution -/

section

variable {k d n p u B r : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "W" => width k
local notation "Col" => Fin n
local notation "mag" => LatticeCrypto.centeredRepr

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "atKey" s:arg => given χ Z s
local notation "errs" => ProbComp.sampleIID n χ
variable (T : Finset (Fin n)) (c : Fin n)
local notation "Joint" => (BatchTranscript (ZMod (modulus k)) d n ×
  BatchTranscript (ZMod (modulus k)) d n) → ProbComp Bool
local notation "Words" => Coins n p
local notation "rate" b:arg => (((2*b+1:ℕ):ℝ))⁻¹
local notation "point" s:arg f:arg z:arg A:arg => draw s (f+z) A

theorem at_secret (s : Ks) (D : Tr → ℝ) :
    expectation (atKey s) D = expectation errs fun f ↦ 𝔼 A : As, D (point s f (Z s) A) := by
  rw [HelperEntropy.exchange]
  simp only [given,Tangent.Twin.fixed,expectation_map,SquaredBias.expectation_bind_nested,
    expectation_pure,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,PackedOrdinary.shift,draw,add_assoc]

noncomputable def combined (c : Col) (p : ℕ) (P : ProbComp Tr) (z : Ys) (D : Joint) :=
  𝔼 x : Coins n p, score P (simulate c x (body z x) D)

theorem computation (s : Ks) (D : Joint) (p : ℕ) :
    combined c p (atKey s) (Z s) D = expectation errs fun f ↦
      𝔼 A : As, 𝔼 x : Coins n p, accept (simulate c x (body (Z s) x) D (point s f (Z s) A)) := by
  simp only [combined,HelperEntropy.exchange]
  conv_rhs => rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun x _ ↦ TableParity.fixed_score χ Z s _

theorem real (s : Ks) (hw : Room k d n p u)
    (hr : r < W) (hB : 2*B ≤ 2^r) {h : R} (hd : 2^(r+1) ∣ h)
    (hb : ∀ f ∈ support errs, ∀ x : Words, (mag (body f x)).natAbs ≤ B) (D : Joint) :
    |combined c p (atKey s) (Z s) (guess c B D) -
      combined c p (atKey s) (Z s) (pad c h (guess c B D)) -
      rate B * expectation (atKey s) (high c h s D)| ≤ 2 * loss p u B := by
  rw [computation,computation,at_secret,← expectation_const_mul,
    ← SquaredBias.expectation_sub,← SquaredBias.expectation_sub]
  refine weighted errs _ fun f hf ↦ ?_
  simpa only [trial,Finset.expect_sub_distrib] using
    fixed_tape c s f (Z s) hw hr hB hd (hb f hf) D

theorem narrow_errors (f : Ys) (hf : f ∈ support (ProbComp.sampleIID n (narrow k))) (x : Words) :
    (mag (body f x)).natAbs ≤ n * (narrowPrecision k * 2^p) :=
  small (fun i ↦ narrow_support_bound k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply
    _ _ f hf i)) x

end

/-! ## Choosing one projected tag after fixing the coefficients -/

section

variable {k d n p u B r : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits d
local notation "W" => width k
local notation "Tag" => Bits d → Fin n → ZMod (modulus k)
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "Col" => Fin n
local notation "mag" => LatticeCrypto.centeredRepr

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "atKey" s:arg => given χ Z s
local notation "errs" => ProbComp.sampleIID n χ
variable (T : Finset (Fin n)) (c : Fin n)
local notation "Joint" => (BatchTranscript (ZMod (modulus k)) d n ×
  BatchTranscript (ZMod (modulus k)) d n) → ProbComp Bool
local notation "Words" => Coins n p
local notation "rate" b:arg => (((2*b+1:ℕ):ℝ))⁻¹

def Short (Z : Tag) (p L : ℕ) :=
  ∀ x : Coins n p, ∃ y : Fin L → R, ∀ s, ∃ j, body (Z s) x = y j

theorem zero_short (p : ℕ) : Short (0:Tag) p 1 := by
  intro x
  exact ⟨fun _ ↦ 0,fun s ↦ ⟨0,by simp [body]⟩⟩

noncomputable def gapAt (c : Col) (p : ℕ) (s : Ks) (D : Joint) :=
  |combined c p (atKey s) (Z s) D - combined c p ideal (Z s) D|

theorem menu {L : ℕ} (hz : Short Z p L) (D : Joint) {ε : ℝ}
    (ht : ∀ (x : Words) (v : R), TableMoment.mean χ Z (simulate c x v D) ≤ ε) :
    (𝔼 s, gapAt χ Z c p s D) ≤ L * ε := by
  unfold gapAt combined
  simp only [← Finset.expect_sub_distrib]
  refine (Finset.expect_le_expect fun s _ ↦ Finset.abs_expect_le _ _).trans ?_
  rw [Finset.expect_comm]
  refine le_trans ?_ (Finset.expect_const (Finset.univ_nonempty (α := Words)) _).le
  refine Finset.expect_le_expect fun x _ ↦ ?_
  obtain ⟨y,hy⟩ := hz x
  choose z h using hy
  simp only [h]
  exact LowInnerProduct.choose L
    (fun s j ↦ score (atKey s) (simulate c x (y j) D) - score ideal (simulate c x (y j) D))
    z (fun j ↦ ht x (y j))

theorem estimate {a b c' d' e g : ℝ}
    (h1 : |a-b-e| ≤ 2*g) (h2 : |c'-d'| ≤ 2*g) :
    |e| ≤ |a-c'| + |b-d'| + 4*g := by
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [le_abs_self (a-c'),le_abs_self (b-d'),neg_le_abs (a-c'),neg_le_abs (b-d')]

theorem pointwise (s : Ks) (hw : Room k d n p u)
    (hr : r < W) (hB : 2*B ≤ 2^r) {h : R} (hd : 2^(r+1) ∣ h)
    (hb : ∀ f ∈ support errs, ∀ x : Words, (mag (body f x)).natAbs ≤ B) (D : Joint) :
    rate B * |expectation (atKey s) (high c h s D)| ≤
      gapAt χ Z c p s (guess c B D) +
      gapAt χ Z c p s (pad c h (guess c B D)) + 4 * loss p u B := by
  have h0 := estimate (real χ Z c s hw hr hB hd hb D) (uniform c (Z s) hw B h (guess c B D))
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ rate B)] at h0
  exact h0

theorem comparison {L : ℕ} (hz : Short Z p L) (hw : Room k d n p u)
    (hr : r < W) (hB : 2*B ≤ 2^r) {h : R} (hd : 2^(r+1) ∣ h)
    (hb : ∀ f ∈ support errs, ∀ x : Words, (mag (body f x)).natAbs ≤ B) (D : Joint)
    {ε : ℝ}
    (ht : ∀ (x : Words) (v : R), TableMoment.mean χ Z (simulate c x v (guess c B D)) ≤ ε)
    (ht' : ∀ (x : Words) (v : R),
      TableMoment.mean χ Z (simulate c x v (pad c h (guess c B D))) ≤ ε) :
    (𝔼 s, |expectation (atKey s) (high c h s D)|) ≤
      ((2*B+1:ℕ):ℝ) * (2 * L * ε + 4 * loss p u B) := by
  apply (inv_mul_le_iff₀ (by positivity : 0 < ((2*B+1:ℕ):ℝ))).mp
  rw [Finset.mul_expect]
  refine (Finset.expect_le_expect fun s _ ↦ pointwise χ Z c s hw hr hB hd hb D).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  rw [mul_assoc 2, two_mul]
  exact add_le_add (add_le_add (menu χ Z c hz _ ht) (menu χ Z c hz _ ht')) le_rfl

theorem two_values (p : ℕ) (z : R) (hz : ∀ s i, Z s i = 0 ∨ Z s i = z) :
    Short Z p (n * 2^p + 1) := by
  intro x
  refine ⟨fun j ↦ z * j.val,fun s ↦ ?_⟩
  have hc (i : Fin n) : ∃ a : ℕ, a ≤ 2^p ∧ Z s i * coefficients x i = z * (a:R) := by
    rcases hz s i with e|e
    · exact ⟨0,Nat.zero_le _,by simp [e]⟩
    exact ⟨(x i).val,(x i).isLt.le,by simp only [e,coefficients]⟩
  choose a ha he using hc
  have hn : (∑ i, a i) ≤ n * 2^p := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ ha i)
  refine ⟨⟨_,Nat.lt_succ_of_le hn⟩,?_⟩
  simp only [body,dotProduct,he,Nat.cast_sum,Finset.mul_sum]

theorem quadratic (i p : ℕ) :
    Short (IntervalOrdinary.correction i) p ((aux i).choose 2 * 2^p + 1) := by
  refine two_values _ p (-ResponsePad.height i) (fun s l ↦ ?_)
  obtain ⟨x,y,hxy,rfl⟩ := Triangle.covers l
  cases hx : s x <;> cases hy : s y <;>
    simp [IntervalOrdinary.entry,ResponsePad.height,binaryEmbed,hx,hy]

end

end FormalProof4FHE.LWE.GSWOneCircular.SampleHash
