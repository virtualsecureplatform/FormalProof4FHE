import FormalProof4FHE.LWE.GSWOneCircularStoredParityMarginal
import FormalProof4FHE.LWE.GSWOneCircularSwitchSlice
import FormalProof4FHE.LWE.GSWOneCircularReorderUniform

/-! # Conditional independence of the two stored blocks given the binary secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Conditional
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval translated)
open Rigidity.Public (operational display)
open Splice (select join take give take_give give_size)
open scoped Classical

variable (k : ℕ) (D : ViewObserver k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "read" => unpack (native k) (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

local notation "E" => ProbComp.sampleIID M (fresh k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)

def draw (s : Secret k) (x : Batch k) : View k :=
  save (x.1,binaryEmbed s ᵥ* x.1 + x.2 + Q s)

noncomputable def weight (x : Batch k) := Pr[= x.1 | $ᵗ AType].toReal * Pr[= x.2 | E].toReal

noncomputable def mean (F : Batch k → ℝ) := ∑ x, weight k x * F x

theorem expand (F : Batch k → ℝ) :
    mean k F = expectation ($ᵗ AType) (fun A ↦ expectation E (fun e ↦ F (A,e))) := by
  simp only [mean,Fintype.sum_prod_type,weight,expectation,Finset.mul_sum,mul_assoc]

theorem constant (c : ℝ) : mean k (fun _ ↦ c) = c := by
  rw [expand]
  simp only [expectation_const]

theorem preserve (x y : Batch k) :
    weight k (select k (active k) x y) * weight k (select k (active k) y x) =
      weight k x * weight k y := by
  have h : Pr[= (select k (active k) x y).2 | E] * Pr[= (select k (active k) y x).2 | E] =
      Pr[= x.2 | E] * Pr[= y.2 | E] := by
    simp only [ProbComp.sampleIID,FiniteProduct.probOutput_fin_mOfFn,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    cases hj : active k j <;> simp [select,hj,mul_comm]
  apply_fun ENNReal.toReal at h
  simp only [ENNReal.toReal_mul] at h
  unfold weight
  rw [mul_mul_mul_comm, h, mul_mul_mul_comm]
  simp

theorem split (s : Secret k) (x y : Batch k) :
    join k (draw k s x) (draw k s y) = draw k s (select k (active k) x y) := by
  simp only [join,draw,unpack,readView_storeTranscript]
  apply congrArg (storeTranscript (native k))
  apply Prod.ext
  · rfl
  funext j
  cases hj : active k j <;> simp [select,hj,vecMul,dotProduct]

theorem independent (s : Secret k) (F : View k → ℝ) :
    mean k (fun x ↦ mean k (fun y ↦ F (join k (draw k s x) (draw k s y)))) =
      mean k (fun x ↦ F (draw k s x)) := by
  conv_rhs => arg 2; ext x; rw [← constant k (F (draw k s x))]
  simp only [mean,Finset.mul_sum,← mul_assoc,← Fintype.sum_prod_type',split]
  refine Fintype.sum_equiv (Equiv.ofBijective _ (Splice.inv k).bijective) _ _ fun z ↦ ?_
  simp only [Equiv.ofBijective_apply,Splice.shuffle,preserve]

open Tangent.Clique.Direct.Reorder.Block

theorem accept_bind {α : Type} [Fintype α] (X : ProbComp α) (A : α → ProbComp Bool) :
    Sketch.accept (X >>= A) = expectation X (fun t ↦ Sketch.accept (A t)) :=
  Fixed.expand X A

theorem average :
    Sketch.accept (K >>= D) =
      𝔼 s, mean k (fun x ↦ Sketch.accept (D (draw k s x))) := by
  have he : evalDist (K >>= D) = evalDist ((display k <$> target k) >>= D) := by
    rw [evalDist_bind,operational,← evalDist_bind]
  unfold Sketch.accept
  rw [probOutput_congr rfl he]
  change Sketch.accept ((display k <$> target k) >>= D) = _
  simp only [target,source,Pair.instanceDraw,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,pure_bind,accept_bind,expand,actual,display,Prod.mk_add_mk,add_zero,draw]
  rw [SquaredBias.expectation_uniform_eq_sum_div,Fintype.expect_eq_sum_div_card]
  rfl

noncomputable def payoff (x : View k) (s : Secret k) :=
  mean k (fun y ↦ Sketch.accept (D (join k x (draw k s y))))

noncomputable def row (x : View k) (s : Secret k) :=
  payoff k (PublicBit.changed k D) x s - payoff k D x s

theorem diagonal : PublicBit.gap k D =
    |𝔼 s, mean k (fun x ↦ row k D (draw k s x) s)| := by
  unfold PublicBit.gap ProbComp.boolDistAdvantage
  rw [abs_sub_comm]
  change |Sketch.accept (K >>= PublicBit.changed k D) - Sketch.accept (K >>= D)| = _
  rw [average,average,← Finset.expect_sub_distrib]
  refine congrArg abs ?_
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [← independent k s (fun x ↦ Sketch.accept (PublicBit.changed k D x)),
      ← independent k s (fun x ↦ Sketch.accept (D x))]
  simp only [row,payoff,mean,mul_sub,Finset.sum_sub_distrib]

open Fixed Switch.Slice Extrapolate

noncomputable def restrictTo (x : View k) : ViewObserver k := fun v ↦ D (join k x v)

theorem pay (x : View k) (s : Secret k) :
    score (Tangent.Twin.fixed (fresh k) M s)
      (onHalf (native k) (publicSamples k) (restrictTo k D x) (whole N) (Independent.offset k)) =
      payoff k D x s := by
  let F := fun A : AType ↦ E >>= fun e ↦ D (join k x (draw k s (A,e)))
  have he : evalDist (Tangent.Twin.fixed (fresh k) M s >>=
      onHalf (native k) (publicSamples k) (restrictTo k D x) (whole N) (Independent.offset k)) =
      evalDist ($ᵗ AType >>= F) := by
    simp only [Tangent.Twin.fixed,bind_assoc,pure_bind,onHalf,Fixed.shifted,pad_id,liftObserver,
      restrictTo]
    conv_rhs => rw [← evalDist_bind_bijective_uniform_cross _
      (AddGroup.addRight_bijective (Independent.offset k).1)]
    refine evalDist_bind_congr' _ fun A ↦ ?_
    refine evalDist_bind_congr' _ fun e ↦ ?_
    rw [Independent.affine]
    simp only [display,actual,draw,Prod.mk_add_mk,add_zero]
  unfold score
  rw [probOutput_congr rfl he]
  change Sketch.accept ($ᵗ AType >>= F) = _
  simp only [F,accept_bind,payoff,Conditional.expand]

theorem sensitivity_eq (x : View k) (s : Secret k) :
    diff (r := dimension) k (restrictTo k D x) (whole N) (Independent.offset k)
      (0,PublicBit.bit k) s = row k D x s := by
  unfold row diff sensitivity
  rw [← pay,← pay,pad_id]
  refine congrArg₂ (· - ·) ?_ rfl
  apply congrArg (score (Tangent.Twin.fixed (fresh k) M s))
  funext y
  simp only [onHalf,Fixed.shifted,liftObserver,restrictTo,PublicBit.changed,
    Function.comp_apply,Splice.change]
  rw [← add_assoc,add_right_comm]

theorem small (x : View k) {a : ℕ} (h : Mixture (wires k) D a) :
    Mixture (wires k) (restrictTo k D x) a := by
  simpa only [give,pure_bind,restrictTo] using! give_size k D (pure x) h

theorem uniform (P : Polynomial ℕ) (hl : Hard dimension) :
    ∃ ε : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (ε j)) ∧
      ∀ j (O : ViewObserver j), Within P j O → ∀ x : View j,
        (𝔼 s, (row j O x s)^2) ≤ ε j := by
  obtain ⟨ε,he,h⟩ := uniform_square P hl
  refine ⟨ε,he,fun j O ho x ↦ ?_⟩
  simp_rw [← sensitivity_eq]
  exact h j _ (small j O x ho) _ _ _

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Conditional
