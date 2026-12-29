import FormalProof4FHE.LWE.GSWOneCircularCleanSampleArithmetic

/-! # Rescaling a distinguished column after arbitrary side data -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CleanSample
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open FirstSample (sample)

open NativePublic (bump)
open FixedBlock (fixed)

open ResponsePad (blind translated)

open FirstSample (put)
open Sketch (accept)

/-! ## Rescaling one sample of a shared table -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "V" => Fin d → ZMod (modulus k)
local notation "menu" B:arg => Fin (2*B+1)

variable (c : Fin n)

def adjust (x y : R) (X : Tr) : Tr :=
  put c X (odd x • (fun i ↦ X.1 i c)) (odd x * (X.2 c-y))

def tune (B : ℕ) (F : Test) : Test :=
  Color.mix fun j : menu B ↦ Color.mix fun x : R ↦ F ∘ adjust c x (candidate B j)

noncomputable def changeAt (h : R) (F : Test) (X : Tr) :=
  accept (F X) - accept (blind h c F X)

theorem average (h : R) (F : Test) (X : Tr) :
    changeAt c h F X = accept (F X) - 𝔼 u, accept (F (X+bump c (h*u))) := by
  simp only [changeAt,blind,Color.mix,translated,Sketch.accept,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem adjust_put (x y : R) (X : Tr) (a : V) (z : R) :
    adjust c x y (put c X a z) = put c X (odd x • a) (odd x * (z-y)) := by
  refine Prod.ext ?_ (funext fun i ↦ ?_)
  · ext i j
    by_cases ht : j = c <;> simp [adjust,put,ht,updateCol_ne]
  by_cases hi : i = c <;> simp [adjust,put,hi]

theorem one (h x y : R) (F : Test) (X : Tr) (a : V) (z : R) :
    changeAt c h (F ∘ adjust c x y) (put c X a z) =
      changeAt c h F (put c X (odd x • a) (odd x * (z-y))) := by
  simp only [average,Function.comp_apply,ResponsePad.rotate,adjust_put]
  congr 1
  let e : R ≃ R := Equiv.ofBijective ((odd x) * ·)
    (by
      obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (unit x)
      exact ⟨fun a b hab ↦ by
        have := congrArg ((· * u) : R → R) hab
        simpa only [mul_right_comm (odd x) _ u,hu,one_mul] using this,
        fun a ↦ ⟨u*a,by dsimp; rw [← mul_assoc,hu,one_mul]⟩⟩)
  refine Fintype.expect_equiv e _ _ fun u ↦ ?_
  change accept (F (put c X (odd x • a) (odd x * (z+h*u-y)))) =
    accept (F (put c X (odd x • a) (odd x * (z-y)+h*(odd x*u))))
  rw [show odd x * (z+h*u-y) = odd x * (z-y)+h*(odd x*u) by ring]

theorem mixed {I : Type} [Fintype I] [SampleableType I] (h : R) (F : I → Test) (X : Tr) :
    changeAt c h (Color.mix F) X = 𝔼 i, changeAt c h (F i) X := by
  simp only [average,Color.mix,Sketch.accept,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    Finset.expect_sub_distrib]
  congr 1
  exact Finset.expect_comm _ _ _

end

/-! ## The exact factor for a fresh mask at a fixed secret -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "W" => width k
local notation "V" => Fin d → ZMod (modulus k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "rate" B:arg => (((2*B+1:ℕ) : ℝ))⁻¹

variable (c : Fin n)

variable (s : Bits d) (X : BatchTranscript (ZMod (modulus k)) d n)
local notation "point" a:arg f:arg => put c X a (binaryEmbed s ⬝ᵥ a + f)

noncomputable def profile (F : Test) (z : R) := 𝔼 a : V, accept (F (point a z))

theorem change (F : Test) (h z : R) :
    (𝔼 a : V, changeAt c h F (point a z)) =
      profile c s X F z - 𝔼 u, profile c s X F (z+h*u) := by
  simp only [average,ResponsePad.rotate,add_assoc,Finset.expect_sub_distrib,profile]
  congr 1
  exact Finset.expect_comm _ _ _

theorem mask (F : Test) (h e x y : R) :
    (𝔼 a : V, changeAt c h (F ∘ adjust c x y) (point a e)) =
      profile c s X F (odd x*(e-y)) - 𝔼 u, profile c s X F (odd x*(e-y)+h*u) := by
  rw [← change]
  refine Fintype.expect_equiv (perm x) _ _ fun a ↦ ?_
  rw [one]
  change changeAt c h F (put c X (odd x • a) _) =
    changeAt c h F (point (odd x • a) (odd x*(e-y)))
  rw [dotProduct_smul,smul_eq_mul,add_sub_assoc,mul_add]

theorem scale_at {B r : ℕ} (hr : r < W) (hB : 2*B ≤ 2^r) {h : R} (hd : 2^(r+1) ∣ h)
    {e : R} (he : (mag e).natAbs ≤ B) (F : Test) :
    (𝔼 a : V, changeAt c h (tune c B F) (point a e)) =
      rate B * (𝔼 a : V, changeAt c h F (point a 0)) := by
  rw [change c s X F]
  simp only [zero_add]
  rw [← isolate hr hB hd he (profile c s X F)]
  simp only [tune,mixed]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun j _ ↦ ?_
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun x _ ↦ mask c s X F h e x (candidate B j)

end

end FormalProof4FHE.LWE.GSWOneCircular.CleanSample
