import FormalProof4FHE.LWE.GSWOneCircularLowInnerProductSecurity

/-! # Pseudorandomness with an exact ordinary column -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExactSample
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
open Tangent.Clique.Direct.Square (mix_score)

open NativePublic (bump)
open FixedBlock (fixed clear)

open ResponsePad (distance blind translated)

open FirstSample (put cut)
open Sketch (accept)

open DigitSlice (avg)
open TableParity (Near)

open LowInnerProduct (reveal)

/-! ## Testing the exact column at each response precision -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "W" => width k
local notation "price" => FirstMask.price d n (width k)
local notation "V" => Fin d → ZMod (modulus k)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

variable (U : Finset (Fin d)) (c : Fin n)
local notation "clean" => CleanSample.fresh c χ Z U (pure 0)

def replace (F : Test) (a : V) (y : R) : Test :=
  F ∘ (fun X ↦ put c (cut c X) a y)

theorem test (F : Test) (j : ℕ) :
    score clean (blind (2^j) c F) = 𝔼 t, reveal χ Z (replace c F) (clear U t) j := by
  simp only [score,CleanSample.fresh,bind_assoc,LawfulMonad.pure_bind,blind,translated,
    Color.mix,add_zero,ResponsePad.rotate,LowInnerProduct.reveal,avg,LowInnerProduct.profile,
    replace,Function.comp_apply,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,HelperEntropy.exchange (given _ _ _)]

theorem masks (a : V) (y : R) :
    BatchSize S W (fun X ↦ put c (cut c X) a y) (scaleCost W + adder W) := by
  constructor
  · intro i j
    by_cases hj : j = c
    · subst j
      simp only [put,updateCol_self]
      exact (constant (a i)).budget (Nat.zero_le _)
    simp only [cut,put,updateCol_ne hj]
    exact (input.mask i j).budget (Nat.zero_le _)
  intro j
  by_cases hj : j = c
  · subst j
    simp only [put,Function.update_self]
    exact (constant y).budget (Nat.zero_le _)
  simp only [cut,put,Function.update_of_ne hj]
  exact (input.body j).budget (Nat.zero_le _)

theorem fit {b : ℕ} {F : Test} (hf : Mixture S F b) (a : V) (y : R) :
    Mixture S (replace c F a y) (price+b) :=
  NativeCoupled.compose _ (bundle (masks c a y)) hf

theorem low_bits (F : Test) (j : ℕ) :
    |score clean (blind (2^j) c F) - score clean (blind 1 c F)| ≤
      𝔼 s, |reveal χ Z (replace c F) (clear U s) j -
        reveal χ Z (replace c F) (clear U s) 0| := by
  rw [test,← pow_zero (2:R),test,← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

end

/-! ## Combining the high and low bits with the other columns -/

section

variable {k d n : ℕ}
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "W" => width k
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "price" => FirstMask.price d n (width k)
local notation "mag" => LatticeCrypto.centeredRepr

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

variable (U : Finset (Fin d)) (c : Fin n)
local notation "clean" => CleanSample.fresh c χ Z U (pure 0)
local notation "real" => fixed χ Z U

theorem uniformized (hz : ∀ s, Z (clear U s) c = 0) (F : Test) :
    score clean (blind 1 c F) = score real (blind 1 c F) := by
  rw [← CleanSample.same c χ Z U hz,CleanSample.jitter_score c χ Z U χ]
  rw [score,score,PartialSearch.event,PartialSearch.event]
  refine congrArg (expectation clean) (funext fun X ↦ ?_)
  simp only [CleanSample.jitter,blind,Color.mix,translated,PartialSearch.event,one_mul,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [← expectation_const χ (𝔼 y, Pr[=true | F (X+bump c y)].toReal)]
  refine congrArg (expectation χ) (funext fun y ↦ ?_)
  symm
  refine Fintype.expect_equiv (Equiv.addLeft y) _ _ fun u ↦ ?_
  exact congrArg (fun G : Test ↦ accept (G X)) (ResponsePad.add c y u F)

theorem uniform_pad (F : Test) : score ideal (blind 1 c F) = score ideal F := by
  rw [blind,mix_score]
  exact (Finset.expect_congr rfl fun u _ ↦ TableParity.translated F (bump c (1*u))).trans
    (Finset.expect_const Finset.univ_nonempty _)

theorem random (hz : ∀ s, Z (clear U s) c = 0) (F : Test) :
    FixedBlock.distance clean F ≤ distance clean 1 c F + FixedBlock.distance real (blind 1 c F) := by
  have hi := uniform_pad c F
  rw [FixedBlock.distance,FixedBlock.distance,hi,distance,uniformized χ Z U c hz]
  exact abs_sub_le _ _ _

theorem bound {a B r : ℕ} {δ : ℝ} (hr : r < W) (hB : 2*B ≤ 2^r)
    (he : ∀ e ∈ support χ, (mag e).natAbs ≤ B) (hz : ∀ s, Z (clear U s) c = 0)
    (hp : Near χ Z ((U.card+1)*price+(price+a)) δ)
    (F : Test) (hf : Mixture S F a) :
    FixedBlock.distance clean F ≤
      ((2*B+1:ℕ):ℝ) * ((2:ℝ)^U.card * (δ+δ)) +
        (𝔼 s, |reveal χ Z (replace c F) (clear U s) (r+1) -
          reveal χ Z (replace c F) (clear U s) 0|) +
        (2:ℝ)^U.card * δ := by
  refine (random χ Z U c hz F).trans (add_le_add ?_ ?_)
  · rw [distance]
    refine (abs_sub_le _ (score clean (blind (2^(r+1)) c F)) _).trans
      (add_le_add ?_ (low_bits χ Z U c F _))
    rw [← distance,CleanSample.transfer c χ Z U hr hB (dvd_refl _) he hz]
    exact mul_le_mul_of_nonneg_left
      (ResponsePad.near χ Z U _ c hp _ (CleanSample.fit c B hf)) (Nat.cast_nonneg _)
  exact ResponsePad.fixed_close χ Z U (TableParity.near_le _ _
    (show U.card * price + (price+a) ≤ _ by rw [Nat.add_mul,one_mul]; omega) hp)
      _ (ResponsePad.blind_cost 1 c hf)

end

/-! ## Reintroducing the error and the cleared bits -/

section

variable {k d n : ℕ}
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))

variable (U : Finset (Fin d)) (c : Fin n)
local notation "clean" => CleanSample.fresh c χ Z U (pure 0)
local notation "real" => fixed χ Z U

theorem jitter_uniform (F : Test) :
    score ideal (CleanSample.jitter c χ F) = score ideal F := by
  unfold CleanSample.jitter
  rw [score,probOutput_bind_bind_swap,PartialSearch.event]
  change expectation χ (fun z ↦ score ideal (translated c z F)) = _
  exact (expectation_congr_on_support χ _ (fun _ ↦ score ideal F)
    (fun z _ ↦ TableParity.translated F (bump c z))).trans (expectation_const χ _)

theorem inject (hz : ∀ s, Z (clear U s) c = 0) (F : Test) :
    FixedBlock.distance real F = FixedBlock.distance clean (CleanSample.jitter c χ F) := by
  rw [FixedBlock.distance,FixedBlock.distance,← CleanSample.same c χ Z U hz,
    CleanSample.jitter_score c χ Z U χ,jitter_uniform]

theorem pad (P : ProbComp Tr) (F : Test) :
    distance P 1 c F ≤ FixedBlock.distance P F + FixedBlock.distance P (blind 1 c F) := by
  have hi := uniform_pad c F
  rw [FixedBlock.distance,FixedBlock.distance,hi,distance,abs_sub_comm (score P (blind _ _ _))]
  exact abs_sub_le _ _ _

end

end FormalProof4FHE.LWE.GSWOneCircular.ExactSample
