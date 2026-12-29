import FormalProof4FHE.LWE.GSWOneCircularTableParitySecurity

/-! # Fixing an endpoint of the first unordered pair -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FirstSample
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

open NativeMeasure (countAt)
open FirstMask (draw)

open FirstParity (given)
open Tangent.Clique.Direct.Square (mix_score)

open FirstMask (Moves draw remove)

/-! ## Public translations setting a fixed binary coordinate -/

section

variable {k d n : ℕ}
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Tag" => Bits d → Fin n → ZMod (modulus k)
variable (i : Fin d)

def off (s : Ks) := Function.update s i false

theorem at_off (s : Ks) : off i s i = false := by simp [off]

theorem on_off (s : Ks) : Prediction.toggle i (off i s) = Function.update s i true := by
  funext t
  by_cases ht : t = i <;> simp [Prediction.toggle,off,ht]

theorem fair (f : Ks → ℝ) :
    (𝔼 s, (f (off i s) + f (Prediction.toggle i (off i s))) / 2) = 𝔼 s, f s := by
  have hu : (𝔼 s, f (Prediction.toggle i s)) = 𝔼 s, f s :=
    Fintype.expect_equiv (Prediction.toggle i) _ _ fun _ ↦ rfl
  have he (s : Ks) : f (off i s) + f (Prediction.toggle i (off i s)) =
      f s + f (Prediction.toggle i s) := by
    have ht : Prediction.toggle i s = Function.update s i (!s i) := by
      funext t
      by_cases hh : t = i <;> simp [Prediction.toggle,hh]
    rw [on_off,off,ht]
    cases hs : s i
    · rw [← hs,Function.update_eq_self]
      simp [hs]
    rw [← hs,Function.update_eq_self]
    simp [hs,add_comm]
  simp only [he,← Finset.expect_div,Finset.expect_add_distrib,hu]
  ring

def restore (C : As) (X : Tr) : Tr :=
  (X.1 - C,X.2 + (X.1 - C) i)

theorem insert (C : As) (X : Tr) : restore i C (remove i C X) = X := by
  simp [remove,restore]

theorem shift (C : As) (X : Tr) (z : Ys) :
    restore i C (X + (0,z)) = restore i C X + (0,z) := by
  simp [restore,add_right_comm]

theorem set {Z : Tag} {C : As} (hc : Moves i Z C) (s : Ks) (hs : s i = false)
    (f : Ys) (A : As) :
    restore i C (draw s (f + Z s) A) =
      draw (Prediction.toggle i s) (f + Z (Prediction.toggle i s)) (A - C) := by
  have ht : Prediction.toggle i s i = true := by simp [Prediction.toggle,hs]
  have he := FirstMask.removed i Z C hc _ ht f (A - C)
  have hh : Prediction.toggle i (Prediction.toggle i s) = s := by
    funext t
    by_cases h : t = i <;> simp [Prediction.toggle,h]
  rw [hh,sub_add_cancel] at he
  rw [← he,insert]

end

/-! ## Restoring a uniform bit without changing the errors -/

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d n
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "Tag" => Bits d → Fin n → ZMod (modulus k)
variable (i : Fin d)

def sample (χ : ProbComp R) (Z : Tag) : ProbComp Tr := do
  let s ← $ᵗ Ks
  given χ Z (off i s)

theorem conditional (χ : ProbComp R) (Z : Tag) (F : Test) :
    score (sample i χ Z) F = 𝔼 s, score (given χ Z (off i s)) F := by
  rw [score,sample,bind_assoc,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rfl

def view (C : As) (F : Test) :=
  Color.mix fun b : Bool ↦ if b then F ∘ restore i C else F

theorem with_bit (χ : ProbComp R) {Z : Tag} {C : As} (hc : Moves i Z C)
    (s : Ks) (hs : s i = false) (F : Test) :
    score (given χ Z s) (F ∘ restore i C) = score (given χ Z (Prediction.toggle i s)) F := by
  rw [TableParity.fixed_score,TableParity.fixed_score]
  refine Fintype.expect_equiv (Equiv.subRight C) _ _ fun A ↦ ?_
  apply congrArg (expectation _)
  funext f
  rw [Function.comp_apply,set i hc s hs]
  rfl

theorem branch (χ : ProbComp R) {Z : Tag} {C : As} (hc : Moves i Z C) (F : Test) :
    score (sample i χ Z) (view i C F) = score (PackedTriangle.source χ Z) F := by
  rw [conditional,FirstParity.marginal,← fair i (fun s ↦ score (given χ Z s) F)]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [view,mix_score,NativeColumn.fair_coin false]
  simp only [Bool.false_eq_true,ite_false,Bool.not_false,ite_true,with_bit i χ hc _ (at_off i s)]

theorem commutes (C : As) (F : Test) (v : Ys) :
    (fun X ↦ view i C F (X + (0,v))) = view i C (fun X ↦ F (X + (0,v))) := by
  funext X
  unfold view Color.mix
  apply congrArg (Bind.bind ($ᵗ Bool))
  funext b
  cases b <;> simp [shift]

noncomputable def gap (P : ProbComp Tr) (v : Ys) (F : Test) :=
  |score P F - score P (fun X ↦ F (X+(0,v)))|

theorem law (χ : ProbComp R) {Z : Tag} {C : As} (hc : Moves i Z C)
    (v : Ys) (F : Test) :
    gap (sample i χ Z) v (view i C F) = gap (PackedTriangle.source χ Z) v F := by
  rw [gap,gap,commutes,branch i χ hc,branch i χ hc]

end

/-! ## Averaging the unused row and the exact converse -/

section

open FirstParity (bump offset)

section

variable {k d n : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Ks" => Bits d
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "Tag" => Bits d → Fin n → ZMod (modulus k)
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
variable (i : Fin d)

def pick : Ks := fun a ↦ decide (a = i)

theorem picks (s : Ks) : countAt (pick i) s = if s i then 1 else 0 := by
  simp [pick,countAt]

def average (F : Test) :=
  Color.mix fun y : Ys ↦ fun X ↦ F (X + bump y (pick i) 0 0)

theorem vanish (χ : ProbComp R) (Z : Tag) (s : Ks) (hs : s i = true) (F : Test) :
    score (given χ Z s) (average i F) = score ideal F := by
  rw [average,mix_score,← TableParity.average χ Z s]
  refine Fintype.expect_equiv (Equiv.neg _) _ _ fun y ↦ ?_
  rw [FirstParity.move,picks,hs]
  simp [FirstParity.profile,offset]

theorem keep (χ : ProbComp R) (Z : Tag) (s : Ks) (hs : s i = false) (F : Test) :
    score (given χ Z s) (average i F) = score (given χ Z s) F := by
  rw [average,mix_score]
  refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const Finset.univ_nonempty _)
  intro y _
  have hz : (offset y 0 : Tr) = 0 := Prod.ext rfl (by simp [offset])
  rw [FirstParity.move,picks,hs]
  simp [FirstParity.profile,hz]

theorem half (χ : ProbComp R) (Z : Tag) (F : Test) :
    score (PackedTriangle.source χ Z) (average i F) =
      (score (sample i χ Z) F + score ideal F)/2 := by
  rw [FirstParity.marginal,← fair i (fun s ↦ score (given χ Z s) (average i F)),conditional]
  have ht (s : Ks) : Prediction.toggle i (off i s) i = true := by
    rw [on_off]
    simp
  simp only [keep i χ Z _ (at_off i _),vanish i χ Z _ (ht _),← Finset.expect_div,
    Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]

theorem commute (F : Test) (v : Ys) :
    (fun X ↦ average i F (X + (0,v))) = average i (fun X ↦ F (X + (0,v))) := by
  funext X
  unfold average Color.mix
  apply congrArg (Bind.bind ($ᵗ Ys))
  funext y
  exact congrArg F (add_right_comm X _ _)

theorem twice (χ : ProbComp R) (Z : Tag) (v : Ys) (F : Test) :
    gap (sample i χ Z) v F = 2 * gap (PackedTriangle.source χ Z) v (average i F) := by
  rw [gap,gap,commute,half,half,TableParity.translated]
  conv_rhs => lhs; rw [← abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← abs_mul]
  congr 1
  ring

end

end

end FormalProof4FHE.LWE.GSWOneCircular.FirstSample
