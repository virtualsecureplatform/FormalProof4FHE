import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangle
import FormalProof4FHE.LWE.GSWOneCircularSidesOrders

/-! # Two full guesses with a shared hidden coordinate set -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid
open Recycle Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate
  Tangent Tangent.Clique GSWQuadraticPreimageGSW

variable {q n d : ℕ} [NeZero q] (h : d ≤ n) (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "K" => liftObserver g n p D

def adjust (u v : Bits n) : Raw :=
  (slope g p (binaryEmbed u) (binaryEmbed v), form g p (binaryEmbed u) (binaryEmbed v))

def translated (u v : Bits n) (X : Raw) := K (X - adjust g p u v)

theorem exact_phase (s u v : Bits n) (he : u = s ∨ v = s) :
    Direct.signal g p s ∅ =
      vecMul (binaryEmbed s) (adjust g p u v).1 - (adjust g p u v).2 := by
  have hz (x y : Vec q n) (hh : x = 0 ∨ y = 0) : form g p x y = 0 := by
    rcases hh with rfl | rfl <;> funext j <;>
      refine Fin.addCases (m := p) (n := columns g n) (fun i ↦ ?_) (fun i ↦ ?_) j <;>
      simp [form] <;> rfl
  simp only [adjust,expand,Direct.signal]
  rw [hz _ _ (by rcases he with rfl | rfl <;> simp)]
  have hc : Layout.cross g n p (offset s ∅) = 0 := by
    funext i
    refine Fin.addCases (m := p) (n := columns g n) (fun i ↦ ?_) (fun i ↦ ?_) i <;>
      simp [Layout.cross, offset, dotProduct] <;> rfl
  rw [hc]

theorem law (s u v : Bits n) (he : u = s ∨ v = s) :
    evalDist (Twin.fixed χ M s >>= translated g p D u v) =
      evalDist (Twin.fixed χ M s >>= Direct.observe g p D s ∅) := by
  simp only [Twin.fixed, bind_assoc, pure_bind]
  let E := Equiv.subRight (adjust g p u v).1
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  have hE : E A = A - (adjust g p u v).1 := rfl
  unfold translated Direct.observe
  rw [hE, vecMul_sub, exact_phase g p s u v he, show (A, vecMul (binaryEmbed s) A + f) -
      adjust g p u v = (A - (adjust g p u v).1,
      vecMul (binaryEmbed s) A + f - (adjust g p u v).2) from rfl]
  congr 3
  dsimp only
  abel


def control (S T : Groups n) (s : Bits n) :=
  Color.mix fun y : Bits n × Bits n ↦
    translated g p D (replace S s y.1) (replace T s y.2)

noncomputable def gap (S T : Groups n) :=
  𝔼 s, (score (Twin.fixed χ M s) (control g p D S T s) - score (Twin.fixed χ M s) K)

theorem on_axis (S T : Groups n) (ht : S = ∅ ∨ T = ∅) :
    gap g p χ D S T = Direct.curve g p χ D ∅ := by
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [control, Direct.Square.mix_score]
  have he (y : Bits n × Bits n) : replace S s y.1 = s ∨ replace T s y.2 = s := by
    rcases ht with rfl | rfl
    · left; funext i; simp [replace]
    · right; funext i; simp [replace]
  simp only [score,probOutput_congr (rfl : true = true) (law g p χ D s _ _ (he _)),
    Finset.expect_const Finset.univ_nonempty]

def single (S T : Groups n) : Prefix.Test q d M :=
  if hs : d ≤ (S ∩ T).card then Prefix.padWith (layout hs) (control g p D S T)
  else base h g p D

theorem insensitive {S T : Groups n} (hs : d ≤ (S ∩ T).card)
    (a : Bits d) (b : Bits (n-d)) :
    control g p D S T (join (layout hs) Bool (a,b)) =
      control g p D S T (join (layout hs) Bool (fun _ ↦ false,b)) := by
  have aux (U : Groups n) (hu : S ∩ T ⊆ U) (y : Bits n) :
      replace U (join (layout hs) Bool (a,b)) y =
        replace U (join (layout hs) Bool (fun _ ↦ false,b)) y := by
    funext i
    by_cases hi : i ∈ U
    · simp [replace, hi]
    have hj : i ∉ S ∩ T := fun hh ↦ hi (hu hh)
    simpa [replace,hi,hj] using congrFun (independent hs a b y) i
  unfold control
  simp_rw [aux S Finset.inter_subset_left,aux T Finset.inter_subset_right]

theorem uniform_law (u v : Bits n) :
    evalDist (($ᵗ Raw) >>= translated g p D u v) = evalDist (($ᵗ Raw) >>= K) :=
  evalDist_bind_bijective_uniform_cross (Equiv.subRight (adjust g p u v))
    (Equiv.subRight (adjust g p u v)).bijective _

theorem single_eq (S T : Groups n) (hs : d ≤ (S ∩ T).card) :
    let L := LearningWithErrors.distr (binary d M χ)
    let U := LearningWithErrors.uniformDistr (binary d M χ)
    delta L U (single h g p D S T) - delta L U (base h g p D) = gap g p χ D S T := by
  have hr := Prefix.realWith (layout hs) χ (control g p D S T) (by
    intro x y
    exact insensitive g p D hs x y)
  have hb := Prefix.real_law h χ (fun _ ↦ K) (fun _ _ ↦ rfl)
  have hu : evalDist (LearningWithErrors.randomExperiment (binary d M χ)
      (Prefix.padWith (layout hs) (control g p D S T))) =
      evalDist (LearningWithErrors.randomExperiment (binary d M χ) (base h g p D)) := by
    rw [base, Prefix.uniformWith, Prefix.uniform_law]
    refine evalDist_bind_congr' _ fun b ↦ ?_
    unfold control Color.mix
    rw [evalDist_bind_bind_swap]
    conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      ($ᵗ (Bits n × Bits n)) (by simp)]
    exact evalDist_bind_congr' _ fun _ ↦ uniform_law _ _ _ _ _
  have he (T : Bits n → Raw → ProbComp Bool) :
      evalDist (Pair.instanceDraw n M χ >>= fun x ↦ T x.1 x.2) =
        evalDist (do
          let s ← $ᵗ Bits n
          Twin.fixed χ M s >>= T s) := by
    simp only [Pair.instanceDraw, Twin.fixed, bind_assoc, pure_bind]
  dsimp only
  rw [single, dite_eq_left hs, gap]
  unfold LearningWithErrors.realExperiment at hr hb
  unfold LearningWithErrors.randomExperiment at hu
  unfold delta score
  rw [probOutput_congr rfl hu, sub_sub_sub_cancel_right, base,
    probOutput_congr rfl (hr.trans (he _)), probOutput_congr rfl (hb.trans (he (fun _ ↦ K))),
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal, Finset.expect_sub_distrib,
    Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid
