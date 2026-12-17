import FormalProof4FHE.LWE.GSWOneCircularStoredParityFeedbackCounting

/-! # Native binary LWE rules out success on affine response maps -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.SecurityBound
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open IntervalCover.Circuit.Gates.Decode (unpack)
open GSWBinaryRandomization (Monomial monomialValue)
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "read" => unpack (native k) (publicSamples k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)


open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Hard Builds)

open Distinct (Seeds test score)
variable (p : Plan k) (f : Guess k)
local notation "G" => fun x : Batch k ↦ step k p f (save x)


open Counting (rate realRate refRate)
open Filter
open scoped Topology

variable {m : ℕ} (a : Seeds (dimension k) m) (i : Fin m)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)

def detector (v : View k) : ProbComp Bool := pure (Distinct.test (step k p f v) a i)

theorem law :
    |realRate k p f a i - refRate k p f a i| =
      LearningWithErrors.realAdvantage (binary N M (fresh k))
        (liftObserver (native k) N (publicSamples k) (detector k p f a i)) := by
  rw [← zero_advantage]
  have he : evalDist (Z >>= detector k p f a i) =
      evalDist (source k >>= fun x ↦ detector k p f a i (save x.2)) := by
    simp only [zero,map_eq_bind_pure_comp,Function.comp_def,source,Pair.instanceDraw,
      LearningWithErrors.distr,binary,embeddedBatchProblem,bind_assoc]
    exact evalDist_bind_bind_swap _ _ _
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl he,PartialSearch.event]
  simp only [ideal,map_eq_bind_pure_comp,Function.comp_def,bind_assoc]
  rw [PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  simp only [PartialSearch.event,expectation_pure,detector,Correction.output,realRate,refRate,Distinct.score]

variable (F : ∀ j, Guess j) (plan : ∀ j, Plan j) (P L : Polynomial ℕ)
  (hl : Hard dimension)
  (hf : ∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j))
include hl hf

theorem indistinguishable (A : ∀ j, Seeds (dimension j) (L.eval j)) (I : ∀ j, Fin (L.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal
      |realRate j (plan j) (F j) (A j) (I j) - refRate j (plan j) (F j) (A j) (I j)|) := by
  let O := fun j ↦ detector j (plan j) (F j) (A j) (I j)
  have ho : Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Small O (Distinct.Gates.budget P L) := by
    intro j
    refine ⟨Unit,inferInstance,fun _ ↦ 1,fun _ v ↦ Distinct.test (step j (plan j) (F j) v) (A j) (I j),
      fun _ ↦ zero_le_one,by simp,fun _ ↦ Distinct.Gates.compiled j _ _ (hf j) L _ _,?_⟩
    intro x
    simp [O,detector]
  simp_rw [law]
  exact Restriction.wide_negligible (r := dimension)
    (fun j ↦ liftObserver (native j) (dimension j) (publicSamples j) (O j))
    (zero_native _ hl ho)

theorem solve_small :
    negligible (fun j ↦ ENNReal.ofReal (Counting.success j (plan j) (F j))) := by
  have h (j : ℕ) : ∃ a, Counting.success j (plan j) (F j) ≤
      Plain.chance j (Compile.guess j (plan j) (F j) a) := by
    rw [Counting.average]
    obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ
      (fun a ↦ Plain.chance j (Compile.guess j (plan j) (F j) a)) Finset.univ_nonempty
    exact ⟨a,Finset.expect_le Finset.univ_nonempty ha⟩
  choose a ha using h
  refine negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (ha j))
    (Plain.secure hl (Compile.budget P) (fun j ↦ Compile.guess j (plan j) (F j) (a j)) ?_)
  intro j l
  rw [Compile.eval]
  exact Compile.output j _ _ (hf j) _ l

theorem truncated (hlp : ∀ j, 0 < L.eval j) :
    negligible (fun j ↦ ENNReal.ofReal
      (Counting.rate j (plan j) (F j) - 1 / ((L.eval j : ℕ) : ℝ))) := by
  choose a i hi using fun j ↦ Counting.finite j (plan j) (F j) (L.eval j) (hlp j)
  have hs : negligible (fun j ↦ ENNReal.ofReal
      (((L.eval j : ℕ) : ℝ) * Counting.success j (plan j) (F j))) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul (solve_small F plan P hl hf) L)
    intro j
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  refine negligible_of_le ?_ (negligible_ofReal_add (indistinguishable F plan P L hl hf a i) hs)
  intro j
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mpr (hi j))

theorem secure :
    negligible (fun j ↦ ENNReal.ofReal (Counting.rate j (plan j) (F j))) := by
  let r := fun j ↦ Counting.rate j (plan j) (F j)
  have hr (j) : 0 ≤ r j := by
    unfold r Counting.rate expectation
    refine Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    unfold Counting.event
    split <;> norm_num
  rw [negligible_ofReal_iff hr]
  intro b
  let M' : Polynomial ℕ := (Polynomial.X + 1)^(b+1)
  have hp (j) : 0 < M'.eval j := by simp [M']
  let u := fun j ↦ max (r j - 1 / ((M'.eval j : ℕ) : ℝ)) 0
  have hu (j) : 0 ≤ u j := le_max_right _ _
  have hn : negligible (fun j ↦ ENNReal.ofReal (u j)) := by
    refine negligible_of_le ?_ (truncated F plan P M' hl hf hp)
    intro j
    unfold u r
    rw [ENNReal.ofReal_max,ENNReal.ofReal_zero]
    exact max_le le_rfl bot_le
  have ht := (negligible_ofReal_iff hu).mp hn b
  have hs : Tendsto (fun j : ℕ ↦ 1 / ((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ ↦ show (j:ℝ) ≤ j + 1 by linarith) tendsto_natCast_atTop_atTop)
  have hj := ht.add hs
  rw [zero_add] at hj
  refine squeeze_zero' (Eventually.of_forall fun j ↦ mul_nonneg (by positivity) (hr j)) ?_ hj
  refine Eventually.of_forall fun j ↦ ?_
  have he : r j ≤ u j + 1 / ((M'.eval j : ℕ) : ℝ) := sub_le_iff_le_add.mp (le_max_left _ _)
  refine (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ (j:ℝ)^b)).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  have hex : ((M'.eval j : ℕ) : ℝ) = ((j:ℝ)+1)^(b+1) := by simp [M']
  rw [hex,pow_succ,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Feedback.Eliminate.SecurityBound
