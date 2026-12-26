import FormalProof4FHE.LWE.GSWOneCircularNativeHintsLabels

/-! # Ordinary fresh batches with a circuit chosen by a secret label -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeHints
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)
local notation "M" => count k

open Mini.Remix.Roll.Wet.Public (uniformRate)
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k

theorem public_bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L : Type) [Fintype L], Fintype.card L ≤ budget i →
        ∀ (a : Bits (dimension i) → L) (F : L → HelperEntropy.Observation i → Bool),
        Fits i (fun s ↦ F (a s)) (P.eval i) →
        score (fresh i) (fun s ↦ F (a s)) ≤ (𝔼 s, uniformRate (F (a s))) + ε i := by
  obtain ⟨δ,hδ,hd⟩ := compare_both hl P
  obtain ⟨ε,hε,he⟩ := public_model hl P
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add
    (negligible_ofReal_add hε image_small) loss_small) hδ,?_⟩
  filter_upwards [smaller,space,hd,he] with j hj hsp ha hb
  intro L _ h a F hF
  have hu := Finset.expect_le_expect (s := Finset.univ) fun s _ ↦
    (independent_le j hj (F (a s))).trans (add_le_add (hb hj _ (hF s)) le_rfl)
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at hu
  have ht := projected j hj hsp a h F
  unfold independent at ht
  have hg := (abs_le.mp (ha hj _ hF)).2
  linarith only [hu,ht,hg]

noncomputable def fixed (s : Ks) (G : Obs → Bool) :=
  𝔼 A : Mask, expectation (ProbComp.sampleIID M (fresh k))
    (fun e ↦ flag (G (A,binaryEmbed s ᵥ* A + e) = true))

theorem fixed_eq (F : HelperEntropy.Test k) :
    (𝔼 s, fixed k s (F s)) = score (fresh k) F := by
  rw [score_eq,Finset.expect_comm]
  rfl

def choose (t : Bool) (G : Obs → Bool) := if t then G else fun X ↦ !(G X)

theorem choose_fixed (s : Ks) (G : Obs → Bool) :
    fixed k s (choose k false G) = 1 - fixed k s G := by
  have hh (X : Obs) :
      flag (choose k false G X = true) = 1 - flag (G X = true) := by
    cases h : G X <;> simp [flag,choose,h]
  simp only [fixed,hh,SquaredBias.expectation_sub,expectation_const,
    Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]

theorem choose_uniform (G : Obs → Bool) :
    uniformRate (choose k false G) = 1 - uniformRate G := by
  rw [uniform_eq,uniform_eq]
  change (𝔼 X, flag (flipTest k (fun _ ↦ G) (fun _ ↦ false) X = true)) = _
  simp only [flip_flag,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]

attribute [local irreducible] fixed uniformRate in
theorem absolute (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L : Type) [Fintype L], 2 * Fintype.card L ≤ budget i →
        ∀ (a : Bits (dimension i) → L) (F : L → HelperEntropy.Observation i → Bool),
        Fits i (fun s ↦ F (a s)) (P.eval i) →
        (𝔼 s, |fixed i s (F (a s)) - uniformRate (F (a s))|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := public_bound hl (P+1)
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro L _ ht a F hF
  let r := fun s ↦ fixed i s (F (a s)) - uniformRate (F (a s))
  let b := fun s ↦ (decide (0 ≤ r s),a s)
  let G : Bool × L → HelperEntropy.Observation i → Bool := fun t ↦ choose i t.1 (F t.2)
  have hg : Fits i (fun s ↦ G (b s)) ((P+1).eval i) := by
    intro s
    simp only [G,b,choose,Polynomial.eval_add,Polynomial.eval_one]
    split
    · exact (hF s).budget (Nat.le_succ _)
    exact combine (hF s) (.constant _ false) fun u _ ↦ !u
  have hp : Fintype.card (Bool × L) ≤ budget i := by
    rwa [Fintype.card_prod,Fintype.card_bool]
  have hm := hi _ hp b G hg
  rw [← fixed_eq,← sub_le_iff_le_add',← Finset.expect_sub_distrib] at hm
  refine le_trans (le_of_eq ?_) hm
  apply Finset.expect_congr rfl
  intro s _
  by_cases hs : 0 ≤ r s
  · simp only [G,b,decide_eq_true hs,choose,ite_true]
    exact abs_of_nonneg hs
  simp only [G,b,decide_eq_false hs,choose_fixed,choose_uniform]
  rw [abs_of_neg (lt_of_not_ge hs)]
  ring

/-! ## Fixing the observer coins separately for each hint -/

section Coins
open Extrapolate
variable {X Y L : Type} [Fintype X] [Fintype Y] [Fintype L]
  {S : Signals X} {b : ℕ}

theorem best {I : Type} [Fintype I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ht : (∑ i, p i) = 1) (f : I → ℝ) : ∃ i, (∑ j, p j * f j) ≤ f i := by
  have hn : (Finset.univ : Finset I).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at ht
    exact zero_ne_one ht
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f hn
  refine ⟨i,(Finset.sum_le_sum fun j hj ↦
    mul_le_mul_of_nonneg_left (hi j hj) (hp j)).trans ?_⟩
  rw [← Finset.sum_mul,ht,one_mul]

omit [Fintype Y] in
theorem for_class (A : X → ProbComp Bool) (ha : Mixture S A b)
    (P Q : Y → ProbComp X) (t : Finset Y) :
    ∃ f : X → Bool, Builds S {f} b ∧
      (∑ y ∈ t, |Extrapolate.score (P y) A - Extrapolate.score (Q y) A|) ≤
      ∑ y ∈ t, |Extrapolate.score (P y) (fun x ↦ pure (f x)) -
        Extrapolate.score (Q y) (fun x ↦ pure (f x))| := by
  obtain ⟨I,inst,c,f,hc,ht,hf,he⟩ := ha
  let K := fun i x ↦ (pure (f i x) : ProbComp Bool)
  let gap := fun i y ↦ |Extrapolate.score (P y) (K i) - Extrapolate.score (Q y) (K i)|
  obtain ⟨i,hi⟩ := best c hc ht (fun j ↦ ∑ y ∈ t, gap j y)
  refine ⟨f i,hf i,le_trans ?_ hi⟩
  have hs (T : ProbComp X) : Extrapolate.score T A = ∑ j, c j * Extrapolate.score T (K j) :=
    Sketch.linear T A c K he
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  rw [hs,hs,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun j _ ↦ by rw [← mul_sub,abs_mul,abs_of_nonneg (hc j)]

theorem for_labels (a : Y → L) (A : L → X → ProbComp Bool) (ha : ∀ i, Mixture S (A i) b)
    (P Q : L → Y → ProbComp X) :
    ∃ f : L → X → Bool, (∀ i, Builds S {f i} b) ∧
      (𝔼 y, |Extrapolate.score (P (a y) y) (A (a y)) -
        Extrapolate.score (Q (a y) y) (A (a y))|) ≤
      𝔼 y, |Extrapolate.score (P (a y) y) (fun x ↦ pure (f (a y) x)) -
        Extrapolate.score (Q (a y) y) (fun x ↦ pure (f (a y) x))| := by
  choose f hf he using fun i ↦ for_class (A i) (ha i) (P i) (Q i)
    (Finset.univ.filter (fun y ↦ a y = i))
  have hm (F : L → Y → ℝ) :
      (∑ y, F (a y) y) = ∑ i, ∑ y ∈ Finset.univ.filter (fun y ↦ a y = i), F i y := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  refine ⟨f,hf,?_⟩
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [hm (fun i y ↦ |Extrapolate.score (P i y) (A i) - Extrapolate.score (Q i y) (A i)|),
      hm (fun i y ↦ |Extrapolate.score (P i y) (fun x ↦ pure (f i x)) -
        Extrapolate.score (Q i y) (fun x ↦ pure (f i x))|)]
  exact Finset.sum_le_sum fun i _ ↦ he i

end Coins

end FormalProof4FHE.LWE.GSWOneCircular.NativeHints
