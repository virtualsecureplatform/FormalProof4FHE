import FormalProof4FHE.LWE.GSWOneCircularNativeUnitCoins
import FormalProof4FHE.LWE.GSWOneCircularNativeUnitDirected
import FormalProof4FHE.LWE.GSWOneCircularNativeHintsGroupMap
import FormalProof4FHE.LWE.GSWOneCircularNativeFlipSingle

/-! # Hiding one positive increment of the linear hint -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeUnit
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding
open StoredParity.Circuit
open Extrapolate (score)
open NativePad (base length Test Fits Efficient)
open NativeDouble (sample)
open NativeHints (reserve)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-! ## Security of the full hint with one independent added bit per selected position -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "U" => Finset (Fin (dimension k))

open NativePad (average uniform_eq)

abbrev Selector := (Cmat) → U
abbrev Shift := Fin (dimension k) → ZMod (base k)

def move (F : Test k) (a : (Cmat) → Shift k) : Test k :=
  fun p ↦ F (p.1,p.2.1,p.2.2 + a p.2.1)

def add (F : Test k) (z : Shift k) := move k F (fun _ ↦ z)

theorem add_fits (F : Test k) {r : ℕ} (hf : Fits k F r) (z : Shift k) :
    Fits k (add k F z) r := fun C h ↦ hf C (h + z)

theorem uniform_move (F : Test k) (a : (Cmat) → Shift k) :
    score ($ᵗ NativePad.Sample k) (move k F a) = score ($ᵗ NativePad.Sample k) F := by
  rw [uniform_eq,uniform_eq]
  refine Finset.expect_congr rfl fun C _ ↦ ?_
  exact Fintype.expect_equiv (Equiv.addRight (a C)) _ _ fun _ ↦ rfl

theorem noisy_mean (A : Selector k) (F : Test k) (X : ProbComp (NativePad.Sample k)) :
    score X (noisy k A F) = 𝔼 w, score X (move k F (fun C ↦ extra k (A C) w)) := by
  unfold score noisy
  rw [probOutput_bind_bind_swap,BlockBinary.probOutput_bind_uniform_fintype_toReal,
    ← Fintype.expect_eq_sum_div_card]
  rfl

theorem noisy_uniform (A : Selector k) (F : Test k) :
    score ($ᵗ NativePad.Sample k) (noisy k A F) = score ($ᵗ NativePad.Sample k) F := by
  rw [noisy_mean]
  simp only [uniform_move,Finset.expect_const Finset.univ_nonempty]

/-- The observer gets the perturbed hint in full, including all carries.
Only the locations depend on the public matrix. -/
def perturbed (A : Selector k) : ProbComp (NativePad.Sample k) := do
  let p ← sample k id
  let w ← $ᵗ Ks
  return (p.1,p.2.1,p.2.2 + extra k (A p.2.1) w)

theorem perturbed_score (A : Selector k) (F : Test k) :
    score (perturbed k A) F = score (sample k id) (noisy k A F) := by
  unfold score perturbed noisy
  simp only [bind_assoc,LawfulMonad.pure_bind]

/-- The locations are public. They can be chosen separately for each
hash matrix. All the other words and the entire marked batch remain. -/
theorem perturbed_secure (hl : Hard dimension) (P : Polynomial ℕ) (F : ∀ i, Test i)
    (hf : Efficient F P) (A : ∀ i, Selector i)
    (ha : ∀ᶠ i in atTop, ∀ C, 3*(reserve i+i) ≤ (A i C).card) :
    negligible (fun i ↦ ENNReal.ofReal
      |score (perturbed i (A i)) (F i) - score ($ᵗ NativePad.Sample i) (F i)|) := by
  have hu (i) := noisy_uniform i (A i) (F i)
  simp_rw [perturbed_score,← hu]
  refine NativeDouble.split_secure hl P _ (fun i ↦ noisy_fits i _ _ (hf i)) _
    DiscreteGaussianTail.half_pow_negligible ?_
  filter_upwards [ha] with i hi
  exact NativeDouble.splits_approx i _ (approximate i _ _ hi)

def all : Selector k := fun _ ↦ Finset.univ

theorem enough : ∀ᶠ i in atTop, ∀ C, 3*(reserve i+i) ≤ (all i C).card := by
  filter_upwards [NativeHints.room 6] with i hi
  intro C
  rw [all,Finset.card_univ,Fintype.card_fin]
  have hi' : i ≤ reserve i := by unfold reserve; omega
  rw [dim_formula]
  omega

noncomputable def value (F : Test k) (z : Shift k) :=
  score (sample k id) (add k F z)

theorem value_zero (F : Test k) : value k F 0 = score (sample k id) F := by
  have he : add k F 0 = F := by funext p; simp [add,move]
  rw [value,he]

theorem value_range (F : Test k) (z : Shift k) : 0 ≤ value k F z ∧ value k F z ≤ 1 :=
  ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩

theorem all_score (F : Test k) :
    score (perturbed k (all k)) F = 𝔼 w : Ks, value k F (binaryEmbed w) := by
  rw [perturbed_score,noisy_mean]
  refine Finset.expect_congr rfl fun w _ ↦ ?_
  have he : (fun C ↦ extra k (all k C) w) = fun _ ↦ (binaryEmbed w : Shift k) := by
    funext C i
    simp [extra,all]
  rw [he]
  rfl

end

/-! ## Equivalence to hiding a single addition of one -/

section

variable (k : ℕ)
local notation "N" => dimension k

attribute [local instance] NativeFlip.dim_ne

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

local notation "unif" => ($ᵗ NativePad.Sample k)

/-- A single modular increment, at a uniformly sampled hidden position. -/
def once : ProbComp (NativePad.Sample k) := do
  let p ← sample k id
  let j ← $ᵗ Fin N
  return (p.1,p.2.1,p.2.2 + unitAt j)

noncomputable def gap (F : Test k) := |score (once k) F - score (sample k id) F|

theorem once_score (F : Test k) (z : Shift k) :
    score (once k) (add k F z) = step unitAt (value k F) z := by
  unfold score once
  simp only [bind_assoc,LawfulMonad.pure_bind]
  rw [probOutput_bind_bind_swap,BlockBinary.probOutput_bind_uniform_fintype_toReal,
    ← Fintype.expect_eq_sum_div_card]
  unfold step value score add move
  simp only [add_assoc,add_comm (unitAt _) z]

theorem gap_add (F : Test k) (z : Shift k) :
    gap k (add k F z) = |step unitAt (value k F) z - value k F z| := by
  rw [gap,once_score]
  rfl

theorem once_zero (F : Test k) : score (once k) F = 𝔼 i, value k F (unitAt i) := by
  simpa only [step,zero_add,show add k F 0 = F from by funext p; simp [add,move]]
    using once_score k F 0

theorem select (F : Test k) :
    ∃ z : Shift k, |score (perturbed k (all k)) F - score (sample k id) F|^4 ≤
      20 * (N:ℝ)^5 * gap k (add k F z) := by
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ (fun z ↦ gap k (add k F z))
    Finset.univ_nonempty
  refine ⟨z,?_⟩
  rw [all_score,← value_zero]
  exact mean_bound (value k F) (value_range k F) (fun x ↦
    (gap_add k F x).symm.le.trans (hz x (Finset.mem_univ _)))

theorem reverse_bound (F : Test k) :
    ∃ z : Shift k, gap k F ≤
      |score (sample k id) (add k F z) - score unif (add k F z)| +
        |score (sample k id) F - score unif F| := by
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ
    (fun z ↦ |value k F z - score unif F|) Finset.univ_nonempty
  refine ⟨z,?_⟩
  rw [gap,once_zero,show score unif (add k F z) = score unif F from uniform_move k F _,
    abs_sub_comm (score (sample k id) F)]
  refine (abs_sub_le _ (score unif F) _).trans (add_le_add ?_ le_rfl)
  conv_lhs => arg 1; rhs; rw [← Finset.expect_const (ι := Fin N) Finset.univ_nonempty
    (score unif F)]
  rw [← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty fun i _ ↦ hz (unitAt i) (Finset.mem_univ _))

def Uniform (F : ∀ i, Test i) :=
  negligible (fun i ↦ ENNReal.ofReal
    |score (sample i id) (F i) - score ($ᵗ NativePad.Sample i) (F i)|)

def Hidden (F : ∀ i, Test i) := negligible (fun i ↦ ENNReal.ofReal (gap i (F i)))

def shifted (F : ∀ i, Test i) (z : ∀ i, Shift i) := fun i ↦ add i (F i) (z i)

theorem uniform_of_hidden (hl : Hard dimension) (P : Polynomial ℕ)
    (F : ∀ i, Test i) (hf : Efficient F P) (h : ∀ z, Hidden (shifted F z)) :
    Uniform F := by
  choose z hz using fun i ↦ select i (F i)
  let g := fun i ↦ |score (perturbed i (all i)) (F i) - score (sample i id) (F i)|
  have hn : negligible (fun i ↦ ENNReal.ofReal (g i)) := by
    apply SearchFiber.decay_of_square g (fun _ ↦ abs_nonneg _)
    apply SearchFiber.decay_of_square _ (fun _ ↦ sq_nonneg _)
    refine negligible_of_le ?_ (scaled (20*size^5) (h z))
    intro i
    apply ENNReal.ofReal_le_ofReal
    rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,size_eq,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,← pow_mul]
    exact hz i
  refine negligible_of_le ?_ (negligible_ofReal_add hn (perturbed_secure hl P F hf all enough))
  intro i
  apply ENNReal.ofReal_le_ofReal
  unfold g
  rw [abs_sub_comm (score (perturbed i (all i)) (F i)) (score (sample i id) (F i))]
  exact abs_sub_le _ _ _

theorem hidden_of_uniform (F : ∀ i, Test i) (hf : Uniform F) (h : ∀ z, Uniform (shifted F z)) :
    Hidden F := by
  choose z hz using fun i ↦ reverse_bound i (F i)
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (hz i)) (negligible_ofReal_add (h z) hf)

theorem raw_iff (hl : Hard dimension) :
    (∀ (P : Polynomial ℕ) (F : ∀ i, Test i), Efficient F P → Uniform F) ↔
    (∀ (P : Polynomial ℕ) (F : ∀ i, Test i), Efficient F P → Hidden F) := by
  constructor
  · intro h P F hf
    exact hidden_of_uniform F (h P F hf)
      (fun z ↦ h P (shifted F z) (fun i ↦ add_fits i _ (hf i) (z i)))
  intro h P F hf
  exact uniform_of_hidden hl P F hf
    (fun z ↦ h P (shifted F z) (fun i ↦ add_fits i _ (hf i) (z i)))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeUnit
