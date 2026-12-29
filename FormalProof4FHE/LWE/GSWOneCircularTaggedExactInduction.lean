import FormalProof4FHE.LWE.GSWOneCircularTaggedExactComparison

/-! # A finite estimate for many exact tagged positions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TaggedExact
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

open FirstParity (given)
open IntervalCover.Circuit.Gates.Decode (budget)

open ResponsePad (blind)

open LowInnerProduct (reveal)

/-! ## One more exact column at a bounded loss -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "W" => width k
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "Tests" => Bits d → BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "price" => FirstMask.price d n (width k)
local notation "mag" => LatticeCrypto.centeredRepr

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

variable (T : Finset (Fin n)) (c : Fin n)
local notation "tag" s:arg => Z s c
local notation "updated" s:arg => table χ Z (insert c T) s
local notation "Fee" a:arg => 4 * FirstMask.price d n (width k) + a
local notation "poly" a:arg => FirstMask.price d n (width k) + a
local notation "highStep" l:arg => (2 : ZMod (modulus k))^l
local notation "loss" l:arg => (2:ℝ)^l

def Moments (a : ℕ) (δ : ℝ) := ∀ G : Tests,
  (∀ x, Mixture S (G x) a) → TableMoment.second (given χ Z) G ≤ δ

theorem pooled_bound {a l : ℕ} {δ ε : ℝ} (ht : Good χ Z T (poly a) δ)
    (h₀ : Good χ Z ∅ (poly a) δ) (hm : Moments χ Z (poly a) ε)
    (hz : ∀ s, 2^l ∣ tag s) (F : Test) (hf : Mixture S F a) :
    mean χ Z (insert c T) (blind (highStep l) c F) ≤
      loss l * (δ+δ) + ((3*loss l)*Real.sqrt ε + δ) := by
  simp only [mean,FixedBlock.distance,high χ Z T c _ _ l (hz _)]
  have hu := uniform_pad c (highStep l) F
  rw [hu]
  refine (Finset.expect_le_expect fun s _ ↦ abs_sub_le _ (exposed χ Z ∅ c s F l) _).trans ?_
  rw [Finset.expect_add_distrib]
  refine add_le_add (compare_low χ Z T c ht h₀ F hf l) ?_
  simp only [original]
  refine (Finset.expect_le_expect fun s _ ↦ abs_sub_le _
    (reveal χ Z (ExactSample.replace c F) s 0) _).trans ?_
  rw [Finset.expect_add_distrib]
  refine add_le_add (LowInnerProduct.low χ Z _ (ExactSample.fit c hf) hm l) ?_
  have hp := h₀ _ (ResponsePad.blind_cost 1 c hf)
  simpa only [start,base,TableMoment.mean,ExactSample.uniform_pad] using hp

theorem step {a B r : ℕ} {δ ε : ℝ} (hd : 0 ≤ δ) (hr₀ : Real.sqrt ε ≤ δ)
    (ht : Good χ Z T (Fee a) δ) (h₀ : Good χ Z ∅ (Fee a) δ)
    (hm : Moments χ Z (poly a) ε) (hc : c ∉ T) (hr : r < W) (hB : 2*B ≤ 2^r)
    (he : ∀ e ∈ support χ, (mag e).natAbs ≤ B)
    (z : R) (hu : 2^(r+1) ∣ z) (hz : ∀ s, tag s = 0 ∨ tag s = z) :
    Good χ Z (insert c T) a (10*loss (r+1)*δ) := by
  intro F hf
  have hh := changed χ Z T c ht hc hr hB he z hz F hf
  have hz' (s : Ks) : 2^(r+1) ∣ tag s := (hz s).elim
    (fun h ↦ h.symm ▸ dvd_zero _) (fun h ↦ h.symm ▸ hu)
  have h' : poly a ≤ Fee a := by omega
  have hl := pooled_bound χ Z T c (smaller χ Z T h' ht) (smaller χ Z ∅ h' h₀)
    hm hz' F hf
  unfold mean FixedBlock.distance
  refine (Finset.expect_le_expect fun s _ ↦ abs_sub_le _
    (score (updated s) (blind (highStep (r+1)) c F)) _).trans ?_
  rw [Finset.expect_add_distrib]
  -- The uniform input law is invariant under the pad.
  have heq := uniform_pad c (highStep (r+1)) F
  unfold mean FixedBlock.distance at hl
  rw [heq] at hl
  refine (add_le_add hh hl).trans ?_
  have hN : ((2*B+1:ℕ):ℝ) ≤ loss (r+1) := by
    exact_mod_cast (show 2*B+1 ≤ 2^(r+1) by rw [pow_succ]; have := Nat.two_pow_pos r; omega)
  have hL : 1 ≤ loss (r+1) := one_le_pow₀ (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hN hd,mul_le_mul_of_nonneg_right hL hd,
    mul_le_mul_of_nonneg_left hr₀ (show 0 ≤ loss (r+1) by positivity)]

end

/-! ## Removing the errors on a whole set of tagged positions -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "price" => FirstMask.price d n (width k)
local notation "Col" => Fin n
local notation "mag" => LatticeCrypto.centeredRepr

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

variable (T : Finset (Fin n)) (c : Fin n)
local notation "loss" l:arg => (2:ℝ)^l

def BinaryTags (r : ℕ) := ∀ c : Col, ∃ z : R, 2^(r+1) ∣ z ∧ ∀ s, Z s c = 0 ∨ Z s c = z

theorem many {a b B r : ℕ} {δ ε : ℝ} (hd : 0 ≤ δ) (hr₀ : Real.sqrt ε ≤ δ)
    (h₀ : Good χ Z ∅ b δ) (hm : Moments χ Z b ε)
    (hr : r < W) (hB : 2*B ≤ 2^r) (he : ∀ e ∈ support χ, (mag e).natAbs ≤ B)
    (hz : BinaryTags Z r) (ha : T.card * (4*price) + a ≤ b) :
    Good χ Z T a ((10*loss (r+1))^T.card * δ) := by
  induction T using Finset.induction_on generalizing a with
  | empty =>
    rw [Finset.card_empty,pow_zero,one_mul]
    exact smaller χ Z ∅ (by omega) h₀
  | @insert j T hj ih =>
    rw [Finset.card_insert_of_notMem hj] at ha ⊢
    rw [Nat.add_mul,one_mul,add_assoc] at ha
    rw [pow_succ',mul_assoc]
    have hh : 1 ≤ 10 * loss (r+1) :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
    have hl : δ ≤ (10*loss (r+1))^T.card * δ :=
      le_mul_of_one_le_left hd (one_le_pow₀ hh)
    obtain ⟨z,hz,hz'⟩ := hz j
    refine step χ Z T j (hd.trans hl) (hr₀.trans hl) (ih ha) ?_ ?_ hj hr hB he z hz hz'
    · exact fun F hf ↦ (h₀ _ (budget hf (by omega))).trans hl
    exact fun G hg ↦ hm _ fun x ↦ budget (hg x) (by omega)

end

end FormalProof4FHE.LWE.GSWOneCircular.TaggedExact
