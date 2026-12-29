import FormalProof4FHE.LWE.GSWOneCircularIntervalMomentSecurity

/-! # Mean square on a shared sample and the rank of the test matrix -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SharedMoment
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding mass
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open NativeDiagonal (energy probe)

open TableMoment (second)
open PositiveSet (residual)
open FirstParity (given)
open TableMoment (centered)
open NativeDiagonal (energy_rank)
open FirstMask (draw)

/-! ## One array of tests per mask and error draw -/

section

variable {k d n : ℕ}
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Tests" => Bits d → BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "DSize" => (Fintype.card (Bits d):ℝ)
variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "tape" => ProbComp.sampleIID n χ

theorem seed (s : Ks) (f : Tr → ℝ) :
    expectation (given χ Z s) f =
      𝔼 B : As, expectation (tape) fun e ↦ f (draw s (e + Z s) B) := by
  simp only [given,expectation_map,Tangent.Twin.fixed,SquaredBias.expectation_bind_nested,
    expectation_pure,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    PackedOrdinary.shift,draw,add_assoc]

noncomputable def panel (F : Tests) (B : As) (e : Ys) (s x : Ks) :=
  centered (F x) (draw s (e + Z s) B)

theorem entry (F : Tests) (B : As) (e : Ys) (s x : Ks) :
    |panel Z F B e s x| ≤ 1 := by
  unfold panel centered Sketch.accept
  generalize F x _ = P
  have h : Pr[= true | P].toReal ≤ 1 := (ENNReal.toReal_mono ENNReal.one_ne_top
    probOutput_le_one).trans_eq ENNReal.toReal_one
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ Pr[= true | P].toReal from ENNReal.toReal_nonneg]

theorem identity (F : Tests) :
    second (given χ Z) F =
      𝔼 B : As, expectation (tape) fun e ↦ energy (panel Z F B e) / DSize := by
  simp only [TableMoment.second,seed]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun B _ ↦ ?_
  rw [← HelperEntropy.exchange]
  refine congrArg (expectation _) ?_
  funext e
  rw [Fintype.expect_eq_sum_div_card]
  rfl

theorem monotone {α : Type} [Fintype α] (P : ProbComp α) {f h : α → ℝ}
    (hb : ∀ x, f x ≤ h x) : expectation P f ≤ expectation P h :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hb x) ENNReal.toReal_nonneg

theorem rank (F : Tests) :
    second (given χ Z) F ≤
      𝔼 B : As, expectation (tape) fun e ↦ ((Matrix.of (panel Z F B e)).rank:ℝ) / DSize := by
  rw [identity]
  refine Finset.expect_le_expect fun B _ ↦ monotone _ fun e ↦ ?_
  exact div_le_div_of_nonneg_right (energy_rank _ (entry Z F B e)) (by positivity)

end

/-! ## Charging rank and mean square error separately -/

section

variable {n : ℕ}
local notation "Bs" => Bits n
local notation "Card" => (Fintype.card (Bits n) : ℝ)
local notation "Rect" => Bits n → Bits n → ℝ

noncomputable def error (F G : Rect) := 𝔼 s, 𝔼 x, (F s x - G s x)^2

theorem residual (F G : Rect) :
    energy (fun s x ↦ F s x - G s x) / Card ≤ error F G := by
  unfold energy error
  rw [← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  let f : Bs → ℝ := fun x ↦ F s x - G s x
  have h := Finset.single_le_sum (f := fun t ↦ (probe t f)^2)
    (fun t _ ↦ sq_nonneg _) (Finset.mem_univ s)
  rwa [NativeDiagonal.parseval,← Fintype.expect_eq_sum_div_card] at h

theorem compare (F G : Rect) {a : ℝ} (hg : energy G ≤ a) :
    energy F / Card ≤ 2 * (a/Card + error F G) := by
  let H := fun s x ↦ F s x - G s x
  have h := NativeDiagonal.energy_add G H
  rw [show (fun s x ↦ G s x + H s x) = F by funext s x; dsimp [H]; ring] at h
  refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ Card)).trans ?_
  rw [mul_div_assoc,add_div]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (div_le_div_of_nonneg_right hg (by positivity)) (residual F G)) (by norm_num)

noncomputable def work (F G : Rect) :=
  2 * (((Matrix.of G).rank:ℝ)/Card + error F G)

theorem bill (F G : Rect) (hg : ∀ s x, |G s x| ≤ 1) :
    energy F / Card ≤ work F G :=
  compare _ _ (energy_rank _ hg)

theorem protocol (F G : Rect) {b : ℕ} (hg : NativeSparse.Random 1 b G) :
    energy F / Card ≤ 2 * ((2:ℝ)^b/Card + error F G) :=
  compare _ _ (NativeDiagonal.random_energy hg)

end

end FormalProof4FHE.LWE.GSWOneCircular.SharedMoment
