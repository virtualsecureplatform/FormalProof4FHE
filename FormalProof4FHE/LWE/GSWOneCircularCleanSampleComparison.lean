import FormalProof4FHE.LWE.GSWOneCircularCleanSampleReader

/-! # Replacing narrow noise by an exact response in a high-digit test -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CleanSample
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

open FixedBlock (fixed clear)

open ResponsePad (afterHints distance blind translated)

open FirstSample (put cut)
open Sketch (accept)

/-! ## A single exact inner product after the other hints -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "W" => width k
local notation "V" => Fin d → ZMod (modulus k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "rate" B:arg => (((2*B+1:ℕ) : ℝ))⁻¹

variable (c : Fin n)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
  (U : Finset (Fin d))
local notation "real" => fixed χ Z U

def fresh (η : ProbComp R) : ProbComp Tr := do
  let t ← $ᵗ Ks
  let s := clear U t
  let X ← given χ Z s
  let a ← $ᵗ V
  let e ← η
  pure (put c (cut c X) a (binaryEmbed s ⬝ᵥ a + e))

theorem same (hz : ∀ s, Z (clear U s) c = 0) (F : Test) :
    score (fresh c χ Z U χ) F = score real F := by
  rw [← ResponsePad.actual c χ Z U hz]
  simp only [score,fresh,bind_assoc,LawfulMonad.pure_bind,Sketch.accept,afterHints,
    FirstSample.next,ite_true]

theorem rate_formula (η : ProbComp R) (h : R) (F : Test) :
    score (fresh c χ Z U η) F - score (fresh c χ Z U η) (blind h c F) =
      𝔼 t : Ks, expectation (given χ Z (clear U t)) fun X ↦
        expectation η fun e ↦ 𝔼 a : V, changeAt c h F
          (put c (cut c X) a (binaryEmbed (clear U t) ⬝ᵥ a + e)) := by
  simp only [score,fresh,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,changeAt,Sketch.accept,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    HelperEntropy.exchange η,SquaredBias.expectation_sub,Finset.expect_sub_distrib]

theorem signed {B r : ℕ} (hr : r < W) (hB : 2*B ≤ 2^r) {h : R} (hd : 2^(r+1) ∣ h)
    (he : ∀ e ∈ support χ, (mag e).natAbs ≤ B) (F : Test) :
    score (fresh c χ Z U χ) (tune c B F) - score (fresh c χ Z U χ) (blind h c (tune c B F)) =
      rate B * (score (fresh c χ Z U (pure 0)) F -
        score (fresh c χ Z U (pure 0)) (blind h c F)) := by
  rw [rate_formula,rate_formula,Finset.mul_expect]
  refine Finset.expect_congr rfl fun t _ ↦ ?_
  rw [← expectation_const_mul]
  refine congrArg (expectation _) (funext fun X ↦ ?_)
  rw [expectation_pure]
  refine (expectation_congr_on_support χ _ (fun _ ↦ _) ?_).trans (expectation_const χ _)
  exact fun e hy ↦ scale_at c _ _ hr hB hd (he e hy) F

theorem transfer {B r : ℕ} (hr : r < W) (hB : 2*B ≤ 2^r) {h : R} (hd : 2^(r+1) ∣ h)
    (he : ∀ e ∈ support χ, (mag e).natAbs ≤ B) (hz : ∀ s, Z (clear U s) c = 0) (F : Test) :
    distance (fresh c χ Z U (pure 0)) h c F =
      ((2*B+1:ℕ):ℝ) * distance real h c (tune c B F) := by
  rw [distance,distance,← same c χ Z U hz,← same c χ Z U hz,
    signed c χ Z U hr hB hd he F,abs_mul,abs_of_nonneg (show 0 ≤ rate B by positivity),
    ← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul]

end

/-! ## Adding independent errors to the clean challenge -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool

variable (c : Fin n)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
  (U : Finset (Fin d))
local notation "real" => fixed χ Z U

def jitter (F : Test) : Test := fun X ↦ χ >>= fun e ↦ translated c e F X

theorem jitter_score (η : ProbComp R) (F : Test) :
    score (fresh c χ Z U η) F =
      score (fresh c χ Z U (pure 0)) (jitter c η F) := by
  simp only [score,fresh,bind_assoc,LawfulMonad.pure_bind,jitter,translated,
    ResponsePad.rotate,add_zero]

theorem smooth (h : R) (F : Test) (X : Tr) :
    accept (jitter c χ (blind h c F) X) = accept (blind h c (jitter c χ F) X) := by
  simp only [jitter,blind,translated,Color.mix,Sketch.accept,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,HelperEntropy.exchange χ]
  refine Finset.expect_congr rfl fun u _ ↦ congrArg (expectation χ) (funext fun y ↦ ?_)
  rw [add_right_comm]

theorem reinsert (h : R) (hz : ∀ s, Z (clear U s) c = 0) (F : Test) :
    distance real h c F = distance (fresh c χ Z U (pure 0)) h c (jitter c χ F) := by
  rw [distance,distance,← same c χ Z U hz,← same c χ Z U hz,jitter_score,jitter_score c χ Z U χ]
  congr 2
  rw [score,score,PartialSearch.event,PartialSearch.event]
  exact congrArg (expectation _) (funext (smooth c χ h F))

end

/-! ## Cost of a public odd multiple and an error guess -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "W" => width k
local notation "price" => FirstMask.price d n (width k)
local notation "menu" B:arg => Fin (2*B+1)

variable (c : Fin n)

theorem size (x y : R) : BatchSize S W (adjust c x y) (scaleCost W + adder W) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  constructor
  · intro i j
    by_cases hj : j = c
    · subst j
      simp only [adjust,put,updateCol_self,Pi.smul_apply,smul_eq_mul]
      exact (times hq (input.mask i c) (odd x)).budget (by unfold scaleCost; omega)
    simp only [adjust,put,updateCol_ne hj]
    exact (input.mask i j).budget (Nat.zero_le _)
  intro j
  by_cases hj : j = c
  · subst j
    simp only [adjust,put,Function.update_self,sub_eq_add_neg]
    exact (times hq (plus hq (input.body c) (constant (-y))) (odd x)).budget
      (by unfold scaleCost; omega)
  simp only [adjust,put,Function.update_of_ne hj]
  exact (input.body j).budget (Nat.zero_le _)

theorem fit (B : ℕ) {a : ℕ} {F : Test} (hf : Mixture S F a) :
    Mixture S (tune c B F) (price+a) := by
  apply JointCompression.mixture ($ᵗ menu B)
    (D := fun j ↦ Color.mix fun x ↦ F ∘ adjust c x (candidate B j))
  intro j
  apply JointCompression.mixture ($ᵗ R) (D := fun x ↦ F ∘ adjust c x (candidate B j))
  exact fun x ↦ NativeCoupled.compose _ (bundle (size c x (candidate B j))) hf

theorem jitter_fit (χ : ProbComp R) {a : ℕ} {F : Test} (hf : Mixture S F a) :
    Mixture S (jitter c χ F) (price+a) :=
  JointCompression.mixture χ (D := fun y ↦ translated c y F)
    (fun _ ↦ ResponsePad.insert_cost _ hf)

end

end FormalProof4FHE.LWE.GSWOneCircular.CleanSample
