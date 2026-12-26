import FormalProof4FHE.LWE.GSWOneCircularNativeRadixSample

/-! # One product of two affine integers in a single LWE sample -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeRadix
open Prediction

section

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open HelperEntropy NativeHints
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "Body" => Fin (count k) → ZMod (modulus k)

open Tangent.Clique.Direct.Complement (real_score zero_score)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
local notation "realKey" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "zeroKey" => GSWOneCircular.zero (native k) N pub (fresh k)
local notation "idealKey" => GSWOneCircular.ideal (native k) N pub
local notation "standard" => sample k 0
local notation "actual" => sample k (shift k)
local notation "uniform" => ($ᵗ (Point k) : ProbComp (Point k))

theorem real_near (D : offer) :
    |score actual (D ∘ read k) - score realKey D| ≤ loss k := by
  rw [sample_score,real_score]
  apply NativeBias.uniform_average
  intro s
  rw [← observe_mark,genuine_body,← pack_signal]
  exact compare k s _ D

theorem zero_near (D : offer) :
    |score standard (D ∘ read k) - score zeroKey D| ≤ loss k := by
  rw [sample_score,zero_score]
  apply NativeBias.uniform_average
  intro s
  have h : pack (0 : Body) = 0 := by simp [pack,number]
  have hx := compare k s 0 D
  rw [h] at hx
  have he : observeBody k D s 0 =
      score (Tangent.Twin.fixed (fresh k) M s) (liftObserver (native k) N pub D) := by
    simp only [observeBody,NativeHints.translated,Extrapolate.score,Prod.mk_zero_zero,add_zero,
      map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind]
    rfl
  rw [he] at hx
  exact hx

theorem uniform_same (D : offer) : score uniform (D ∘ read k) = score idealKey D := by
  simp only [Extrapolate.score,GSWOneCircular.ideal,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,BlockBinary.probOutput_bind_uniform_fintype_toReal,
    ← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (bundle k).symm _ _ (fun _ ↦ rfl)

noncomputable def difference (d : Test k) :=
  |score actual d - score standard d|

theorem loss_bound (D : offer) :
    |difference k (D ∘ read k) - advantage (native k) N pub (fresh k) D| ≤
      loss k + loss k := by
  change abs (|score actual (D ∘ read k) - score standard (D ∘ read k)| -
    |score realKey D - score zeroKey D|) ≤ _
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (real_near k D) (zero_near k D))

theorem cancel (d : Test k) : (d ∘ write k) ∘ read k = d := by
  funext x
  simp [write_read]

def Efficient (d : ∀ i, Test i) (P : Polynomial ℕ) :=
  ∀ i, Mixture (inputs i) (d i) (P.eval i)

theorem ordinary (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, Test i) (hd : Efficient d P) :
    negligible (fun i ↦ ENNReal.ofReal
      |score (sample i 0) (d i) - score ($ᵗ (Point i)) (d i)|) := by
  let D := fun i ↦ d i ∘ write i
  have hs : Small D P := fun i ↦ write_size _ _ (hd i)
  refine negligible_of_le ?_ (negligible_ofReal_add loss_small (NativeFlip.zero_to_ideal hl P D hs))
  intro i
  apply ENNReal.ofReal_le_ofReal
  have hh := zero_near i (D i)
  have he := uniform_same i (D i)
  simp only [D,cancel] at hh he
  rw [he]
  exact (abs_sub_le _ _ _).trans (add_le_add hh le_rfl)

/-- An unconditional equivalence on the original parameter family.
The only additional term inside the single sample is a product of
two affine integers computed on the same binary secret. -/
theorem circular_iff : Circular ↔
    ∀ (P : Polynomial ℕ) (d : ∀ i, Test i), Efficient d P →
      negligible (fun i ↦ ENNReal.ofReal (difference i (d i))) := by
  have he := negligible_ofReal_add loss_small loss_small
  constructor
  · intro h P d hd
    let D := fun i ↦ d i ∘ write i
    have hs : Small D P := fun i ↦ write_size _ _ (hd i)
    refine negligible_of_le ?_ (negligible_ofReal_add he (h P D hs))
    intro i
    apply ENNReal.ofReal_le_ofReal
    have hx := loss_bound i (D i)
    simp only [D,cancel] at hx
    exact sub_le_iff_le_add.mp (abs_le.mp hx).2
  intro h P D hd
  have hh := h P (fun i ↦ D i ∘ read i) (fun i ↦ read_size i _ (hd i))
  refine negligible_of_le ?_ (negligible_ofReal_add he hh)
  intro i
  apply ENNReal.ofReal_le_ofReal
  have hx := loss_bound i (D i)
  rw [abs_sub_comm] at hx
  exact sub_le_iff_le_add.mp (abs_le.mp hx).2

/-- Under the native assumption only the product-shifted single
sample needs a proof against uniform. -/
theorem circular_iff_uniform (hl : Hard dimension) : Circular ↔
    ∀ (P : Polynomial ℕ) (d : ∀ i, Test i), Efficient d P →
      negligible (fun i ↦ ENNReal.ofReal
        |score (sample i (shift i)) (d i) - score ($ᵗ (Point i)) (d i)|) := by
  rw [circular_iff]
  constructor
  · intro h P d hd
    refine negligible_of_le ?_ (negligible_ofReal_add (h P d hd) (ordinary hl P d hd))
    intro i
    exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
  intro h P d hd
  refine negligible_of_le ?_ (negligible_ofReal_add (h P d hd) (ordinary hl P d hd))
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [abs_sub_comm (score (sample i 0) (d i))]
  exact abs_sub_le _ _ _

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeRadix
