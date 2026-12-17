import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleOpposite

/-! # Signed LWE test for the upper split-count projection -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy.Top
open Interaction Prediction GSWSampling Tangent Tangent.Clique Extrapolate Sides

variable {l : ℕ}

def flip (a b : Bits l) : ℕ := if parity a * parity b = 1 then 0 else 1

theorem sign (a b : Bits l) :
    (-1:ℝ)^flip a b = (parity a : ℝ) * parity b := by
  have hp (s : Bits l) : parity s = 1 ∨ parity s = -1 := Parity.unit _ _
  rcases hp a with ha | ha <;> rcases hp b with hb | hb <;> norm_num [flip,ha,hb]

theorem signed_delta {α : Type} (X Y : ProbComp α) (i : ℕ) (T : α → ProbComp Bool) :
    2 * delta X Y (Extrapolate.signed i T (fun _ ↦ pure false)) =
      (-1:ℝ)^i * delta X Y T := by
  have hz : delta X Y (fun _ ↦ pure false) = 0 := by simp [delta,score]
  rw [delta_signed,hz,sub_zero,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

variable {q m n d : ℕ} [NeZero q] (e : Fin l ⊕ Fin l ≃ Fin n) (χ : ProbComp (ZMod q))
    (fit : d * (m*m) ≤ n) (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p) (r t : ℕ)
local notation "M" => errorCount g n p
local notation "X" => LearningWithErrors.distr (binary d M χ)
local notation "Y" => LearningWithErrors.uniformDistr (binary d M χ)

def signedGrid (W V : Groups l) (a : Bits l) :=
  Color.mix fun y : Bits l ↦ Color.mix fun z : Bits l ↦
    Extrapolate.signed (flip a (replace W a y))
      (grid e fit g p D r (replace V (replace W a y) z)) (fun _ ↦ pure false)

def over (W V : Groups l) : Prefix.Test q d M :=
  if hw : d+d ≤ W.card then liftTest hw (signedGrid e fit g p D r W V)
  else fun _ ↦ pure false

theorem over_delta (W V : Groups l) (hw : d+d ≤ W.card) :
    4 * (factor r : ℝ)^2 * delta X Y (over e fit g p D r W V) =
      responseAt e χ fit g p D r W V := by
  have hi (a b : Bits l) (hp : parity a = parity b) (he : ∀ y, replace W a y = replace W b y) :
      signedGrid e fit g p D r W V a = signedGrid e fit g p D r W V b := by
    unfold signedGrid flip
    simp_rw [he,hp]
  rw [over,dite_eq_left hw,lift_delta χ hw _ hi,responseAt]
  simp only [signedGrid,Color.mix_delta,Finset.mul_expect]
  refine Finset.expect_congr rfl fun a _ ↦ Finset.expect_congr rfl fun y _ ↦
    Finset.expect_congr rfl fun z _ ↦ ?_
  rw [show (4:ℝ)*(factor r:ℝ)^2 = 2*(factor r:ℝ)^2 * 2 by ring, mul_assoc,
    signed_delta, sign, value]
  ring

def layerTest (W : Groups l) (i : ℕ) : Prefix.Test q d M :=
  if hi : node d t i ≤ l then uniformTest (over e fit g p D r W) _ hi
  else fun _ ↦ pure false

def subtest (W : Groups l) := runLine t (layerTest e fit g p D r t W)

noncomputable def part (W : Groups l) :=
  ∑ x, bucket e χ fit g p D r x * Sides.multiplier d t (support x) * avoid (support x)ᶜ W

theorem subtest_eq (hr : r^2 ≤ m) (ht : d*t^2 ≤ l) (W : Groups l) (hw : d+d ≤ W.card) :
    4 * (factor r : ℝ)^2 * factor t * delta X Y (subtest e fit g p D r t W) =
      part e χ fit g p D r t W := by
  rw [subtest,mul_assoc,line_delta,← line_mul]
  trans line t (fun i ↦ mean (responseAt e χ fit g p D r W) (node d t i))
  · refine line_congr t fun i hi ↦ ?_
    have hu : node d t i ≤ l := by
      by_cases h : i = t
      · simp [h,node_center]
      exact (node_range hi h).2.trans ht
    rw [layerTest,dite_eq_left hu,uniform_delta,Shared.mean_scale]
    simp_rw [over_delta e χ fit g p D r W _ hw]
  let c := fun x ↦ bucket e χ fit g p D r x * avoid (support x)ᶜ W
  have hs : responseAt e χ fit g p D r W =
      fun V ↦ ∑ x, c x * avoid (support x) V := by
    funext V
    rw [formula e χ fit g p D r hr]
    exact Finset.sum_congr rfl fun x _ ↦ mul_right_comm _ _ _
  rw [hs]
  simp_rw [mean_weighted c (fun x ↦ avoid (support x))]
  rw [line_weighted t c (fun x i ↦ mean (avoid (support x)) (node d t i))]
  exact Finset.sum_congr rfl fun x _ ↦ mul_right_comm _ _ _

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired.Energy.Top
