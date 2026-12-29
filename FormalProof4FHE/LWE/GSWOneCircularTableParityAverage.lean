import FormalProof4FHE.LWE.GSWOneCircularFirstParitySecurity

/-! # Averaging all responses with one public binary direction -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.TableParity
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
open Tangent.Twin (fixed)
open PackedOrdinary (shift)
open Sketch (accept)

open NativeMeasure (countAt parity)
open FirstMask (draw)

open FirstParity (given guess success correctly joint)
open Tangent.Clique.Direct.Square (mix_score)

/-! ## Randomizing every response together at fixed secret -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "W" => width k
local notation "Tag" => Bits d → Fin n → ZMod (modulus k)
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)

theorem uniform (F : Test) :
    score ideal F = 𝔼 A : As, 𝔼 y : Ys, accept (F (A,y)) := by
  have he : score ideal F = 𝔼 X, accept (F X) := by
    simp only [score,Sketch.accept,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
      ← Fintype.expect_eq_sum_div_card]
  rw [he,← Finset.univ_product_univ,Finset.expect_product]

theorem translated (F : Test) (Y : Tr) : score ideal (fun X ↦ F (X+Y)) = score ideal F := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (Equiv.addRight Y) _ _ (fun _ ↦ rfl)

theorem fixed_score (χ : ProbComp R) (Z : Tag) (s : Ks) (F : Test) :
    score (given χ Z s) F =
      𝔼 A : As, expectation (ProbComp.sampleIID n χ) (fun f ↦ accept (F (draw s (f+Z s) A))) := by
  simp only [score,given,Tangent.Twin.fixed,map_eq_bind_pure_comp,Function.comp_apply,
    bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,Sketch.accept,shift,draw,add_assoc]

theorem average (χ : ProbComp R) (Z : Tag) (s : Ks) (F : Test) :
    (𝔼 y : Ys, score (given χ Z s) (fun X ↦ F (X + (0,y)))) = score ideal F := by
  simp_rw [fixed_score]
  rw [uniform,Finset.expect_comm]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  conv_rhs => rw [← expectation_const (ProbComp.sampleIID n χ) (𝔼 y, accept (F (A,y)))]
  simp only [expectation,Finset.expect_sum_comm,← Finset.mul_expect]
  refine Finset.sum_congr rfl fun f _ ↦ congrArg (_ * ·) ?_
  refine Fintype.expect_equiv (Equiv.addLeft (binaryEmbed s ᵥ* A + (f + Z s))) _ _ fun y ↦ ?_
  simp only [draw,Prod.mk_add_mk,add_zero,Equiv.coe_addLeft]

def test (F : Test) (x : Ks) :=
  Color.mix fun y : Ys ↦ guess y F 1 x

theorem ideal_test (F : Test) (x : Ks) : score ideal (test F x) = 1/2 := by
  let _ : NeZero W := ⟨by unfold width scale; positivity⟩
  simp only [test,guess,FirstParity.query,FirstParity.one,FirstParity.shifted,mix_score,
    FirstParity.blend_eq,translated,Finset.expect_const Finset.univ_nonempty,sub_self,
    zero_div,add_zero]

theorem centred (χ : ProbComp R) (Z : Tag) (s x : Ks) (F : Test) :
    score (given χ Z s) (test F x) = 1/2 - (-1:ℝ)^countAt x s *
      ((score (given χ Z s) F - score ideal F)/(2*W)) := by
  have hh (y : Ys) : (FirstParity.offset y 0 : Tr) = 0 := Prod.ext rfl (by simp [FirstParity.offset])
  have ho (y : Ys) : (FirstParity.offset y 1 : Tr) = (0,y) := by simp [FirstParity.offset]
  rw [test,mix_score]
  simp only [FirstParity.average,FirstParity.profile,hh,add_zero,ho,
    Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,← Finset.mul_expect,
    ← Finset.expect_div,Finset.expect_sub_distrib,average]
  ring

theorem correct (χ : ProbComp R) (Z : Tag) (s x : Ks) (F : Test) :
    correctly (given χ Z s) (test F x) (parity x s) =
      1/2 + (score (given χ Z s) F - score ideal F)/(2*W) := by
  rw [FirstParity.correct_eq,centred,FirstParity.sign]
  cases parity x s <;> simp; ring

theorem comparison (χ : ProbComp R) (Z : Tag) (F : Test) :
    FirstParity.success χ Z (test F) - 1/2 =
      (score (PackedTriangle.source χ Z) F - score ideal F)/(2*W) := by
  rw [FirstParity.success,FirstParity.marginal]
  simp only [correct,Finset.expect_const Finset.univ_nonempty,Finset.expect_add_distrib,
    ← Finset.expect_div,Finset.expect_sub_distrib,add_sub_cancel_left]

theorem correct_delta (χ : ProbComp R) (Z : Tag) (s x : Ks) (F : Test) :
    correctly (given χ Z s) F (parity x s) - correctly ideal F (parity x s) =
      2 * (W:ℝ) * (score (given χ Z s) (test F x) - 1/2) := by
  have hw : (W:ℝ) ≠ 0 := by unfold width scale; positivity
  rw [FirstParity.correct_eq,FirstParity.correct_eq,centred,FirstParity.sign]
  cases parity x s <;> simp <;> field_simp; ring

theorem reverse (χ : ProbComp R) (Z : Tag) (x : Ks) (F : Test) :
    (𝔼 s, correctly (given χ Z s) F (parity x s)) -
        (𝔼 s, correctly ideal F (parity x s)) =
      2 * (W:ℝ) * (score (PackedTriangle.source χ Z) (test F x) -
        score ideal (test F x)) := by
  rw [FirstParity.marginal,ideal_test,← Finset.expect_sub_distrib]
  simp only [correct_delta,← Finset.mul_expect,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty]

end

/-! ## Using one input direction and fixing a public subset in a circuit -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "W" => width k
local notation "Tag" => Bits d → Fin n → ZMod (modulus k)
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "Pub" => Bits d → BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "In" => Bits d × BatchTranscript (ZMod (modulus k)) d n
local notation "wire" => FirstParity.joint k d n
local notation "fee" a:arg => FirstMask.gates d n (width k) a

theorem build {a : ℕ} {F : Test} (hf : Mixture S F a) :
    Mixture wire (Function.uncurry (test F)) (fee a) :=
  JointCompression.mixture ($ᵗ Ys) (D := fun y ↦ Function.uncurry (guess y F 1))
    (fun y ↦ FirstParity.guess_cost y hf 1)

theorem insert (x : Ks) : Builds S (pull (Prod.mk x) wire) 0 := by
  have he : pull (Prod.mk x) wire =
      S ∪ Set.range (fun i ↦ fun _ : Tr ↦ x i) := by
    unfold joint pull
    rw [Set.image_union,Set.image_image,← Set.range_comp]
    have hh : (fun f : Tr → Bool ↦ (f ∘ Prod.snd) ∘ (Prod.mk x : Tr → In)) = id := rfl
    rw [hh,Set.image_id]
    rfl
  rw [he]
  have hc : Builds S (Set.range fun i ↦ fun _ : Tr ↦ x i) 0 := by
    simpa using bank (fun i ↦ fun _ : Tr ↦ x i) (fun i ↦ Builds.constant S _)
  exact .parallel (.wires Set.Subset.rfl) hc

theorem pin {a : ℕ} {D : Pub} (hd : Mixture wire (Function.uncurry D) a) (x : Ks) :
    Mixture S (D x) a := by
  rw [← zero_add a]
  exact NativeCoupled.compose _ (insert x) hd

theorem pinned {a : ℕ} {F : Test} (hf : Mixture S F a) (x : Ks) :
    Mixture S (test F x) (fee a) := pin (D := test F) (build hf) x

theorem cost_nn (k : ℕ) : 0 < 2 * (width k:ℝ) := by unfold width scale; positivity

noncomputable def dist (χ : ProbComp R) (Z : Tag) (F : Test) :=
  |score (PackedTriangle.source χ Z) F - score ideal F|

noncomputable def bias (χ : ProbComp R) (Z : Tag) (D : Pub) := |success χ Z D - 1/2|

def Near (χ : ProbComp R) (Z : Tag) (a : ℕ) (δ : ℝ) :=
  ∀ F : Test, Mixture S F a → dist χ Z F ≤ δ

def Hidden (χ : ProbComp R) (Z : Tag) (a : ℕ) (δ : ℝ) :=
  ∀ D : Pub, Mixture wire (Function.uncurry D) a → bias χ Z D ≤ δ

theorem to_table (χ : ProbComp R) (Z : Tag) {a : ℕ} {δ : ℝ}
    (hh : Hidden χ Z (fee a) δ) : Near χ Z a (2*(W:ℝ)*δ) := by
  intro F hf
  have hu := hh _ (build hf)
  rw [bias,comparison,abs_div,abs_of_pos (cost_nn k)] at hu
  rw [mul_comm]
  exact (div_le_iff₀ (cost_nn k)).mp hu

end

end FormalProof4FHE.LWE.GSWOneCircular.TableParity
