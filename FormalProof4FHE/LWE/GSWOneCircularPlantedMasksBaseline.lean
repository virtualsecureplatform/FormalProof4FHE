import FormalProof4FHE.LWE.GSWOneCircularPlantedMasksEnergy

/-! # A uniform comparison for fixed openings and observation tests -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PlantedMasks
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
open Mini.Remix
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)
local notation "N" => dimension k
local notation "V" => ZMod (modulus (atRoot k))

open LeftoverHash (binarySubsetSum)
variable (π : Split k)

local notation "T" => Mask k
local notation "Obs" => HelperEntropy.Observation k
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)

section

abbrev Observer (j : ℕ) := HelperEntropy.Observation j → Bool
variable (x y : PairHalf k) (G : Observer k)

noncomputable def onRows :=
  𝔼 A, onMask k π x y (fun _ _ ↦ G) A

noncomputable def onClean (hk : atRoot k ≤ k) :=
  𝔼 h, 𝔼 H, 𝔼 C, value k G (assemble k π x)
    (clean k hk h H (plantedRows k π C x y)) (clean k hk h H (plantedRows k π C x y))

theorem clean_eq (hk : atRoot k ≤ k) :
    onClean k π x y G hk = expectation (drawPair k hk)
      (fun X ↦ onMask k π x y (fun _ _ ↦ G) X.1) := by
  simp only [onClean,drawPair,Span.bind_E,expectation_pure,expectation_const,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    onMask,clean_plant]

theorem small_change (X : T × T) (hx : Bounded k X.2 (smallBound k)) :
    |onMask k π x y (fun _ _ ↦ G) (X.1+X.2) -
      onMask k π x y (fun _ _ ↦ G) X.1| ≤ PlantedMasks.cost k := by
  let P := plant k π x y
  let s := assemble k π x
  have he := plant_bound k π X.2 x y _ hx
  have ha := shift_body k G s (P X.1 + P X.2) (P X.1) (P X.2) he
  have hb := shift_mask k G s (P X.1) (P X.1) (P X.2) he
  simp only [onMask,plant_add]
  exact (abs_sub_le _ _ _).trans (add_le_add ha hb)

theorem fixed_gap (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : atRoot i ≤ i) (S : Split i) (a b : PairHalf i) (g : Observer i),
        Builds (signals i) {g} (P.eval i) →
        |onRows i S a b g - onClean i S a b g hk| ≤ ε i := by
  obtain ⟨ε,he,hh⟩ := masks hl (prepareCost P)
  refine ⟨_,negligible_ofReal_add he cost_small,?_⟩
  filter_upwards [hh] with i hi
  intro hk S a b g hg
  let Q := drawPair i hk
  let V' := onMask i S a b (fun _ _ ↦ g)
  rw [clean_eq]
  refine (abs_sub_le _ (expectation Q fun X ↦ V' (X.1+X.2)) _).trans
    (add_le_add ?_ (average_bound Q (fun X hx ↦
      small_change i S a b g X (small_support i hk X hx))))
  simp only [onRows,V',onMask_eq]
  rw [← HelperEntropy.exchange,Amplify.swapE Q]
  apply average_bound
  intro Z _
  rw [← HelperEntropy.exchange,Amplify.swapE Q]
  apply average_bound
  intro e _
  exact hi hk (fun A ↦ g (prepare i S a b Z e A))
    (prepare_gates i S a b P g hg Z e)

end

/-! ## Removing both row conditions when the test uses bounded hints -/

section

variable (x y : PairHalf k)
theorem value_bound (G : Observer k) (s : Bits N) (A B : T) :
    |value k G s A B| ≤ 1 := by
  have bound {α : Type} [Fintype α] (P : ProbComp α) {f : α → ℝ}
      (hf : ∀ a, |f a| ≤ 1) : |expectation P f| ≤ 1 :=
    abs_le.mpr ⟨(expectation_const P (-1)).symm.le.trans
      (Span.mono_E _ fun a ↦ (abs_le.mp (hf a)).1),
      (Span.mono_E _ fun a ↦ (abs_le.mp (hf a)).2).trans_eq (expectation_const _ _)⟩
  refine bound _ fun Z ↦ bound _ fun e ↦ ?_
  unfold flag
  split <;> norm_num

theorem same_projection (C : Projection k) : plantedRows k π C x x = C := by
  simp only [plantedRows,force,ne_eq,not_true_eq_false,dite_false,Prod.mk.eta,Equiv.symm_apply_apply]

theorem same_plant (A : T) : plant k π x x A = A := by
  ext i j
  obtain ⟨i,rfl⟩ := π.surjective i
  cases i <;> simp [plant,reset,force]

theorem clean_menu (hk : atRoot k ≤ k) (F : PairHalf k → Observer k) (hf : Limited k F) :
    |(𝔼 b, onClean k π x b (F b) hk) - 𝔼 b, onClean k π x x (F b) hk| ≤
      tolerance k + tolerance k := by
  unfold onClean
  simp only [same_projection]
  rw [HelperEntropy.front,HelperEntropy.front (fun b h H ↦ 𝔼 C,
    value k (F b) (assemble k π x) (clean k hk h H C) (clean k hk h H C))]
  apply uniform_bound
  intro h
  apply uniform_bound
  intro H
  exact two_menus k π x F hf
    (fun g C ↦ value k g (assemble k π x) (clean k hk h H C) (clean k hk h H C))
    (fun g _ ↦ value_bound k g _ _ _)

noncomputable def anchor (G : Observer k) :=
  𝔼 A : T, expectation Noise fun e ↦ flag (G (A,binaryEmbed (assemble k π x) ᵥ* A+e) = true)

theorem anchor_gap (G : Observer k) :
    |onRows k π x x G - anchor k π x G| ≤ fee k := by
  let s := assemble k π x
  let J := fun A : T ↦ expectation Noise (fun e ↦ flag (G (A,binaryEmbed s ᵥ* A+e) = true))
  simp only [onRows,onMask_eq]
  rw [← HelperEntropy.exchange,← expectation_const (blur k) (anchor k π x G)]
  apply average_bound
  intro Z hz
  have ha := Fintype.expect_equiv (Equiv.addRight Z) (fun A ↦ J (A+Z)) J (fun _ ↦ rfl)
  change |(𝔼 A, _) - 𝔼 A, J A| ≤ _
  rw [← ha,abs_sub_comm]
  apply uniform_bound
  intro A
  have ht := (abs_probOutput_toReal_sub_le_tvDist _ _).trans (body_flood k s
    (binaryEmbed s ᵥ* A) Z (fun i j ↦ (blur_bound k Z hz i j).trans (Nat.le_add_left _ _))
    (fun b ↦ pure (G (A+Z,b))))
  simp only [PartialSearch.event,Amplify.pure_flag] at ht
  simp only [J,prepare,same_plant,vecMul_add]
  exact ht

end

/-! ## Simulation from an ordinary batch with the first opening -/

noncomputable def baseline (F : Probe k) :=
  𝔼 x, 𝔼 y, anchor k π x (F x y)

def HasMenus (j : ℕ) (G : Probe j) := ∀ x, Limited j (G x)

theorem unplant_gap (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (S : Split i) (G : Probe i),
        FitsProbe i G (P.eval i) → HasMenus i G →
          |probeScore i S G - baseline i S G| ≤ ε i := by
  obtain ⟨ε,he,h⟩ := fixed_gap hl P
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add
    (negligible_ofReal_add he (negligible_ofReal_add tolerance_small tolerance_small))
      he) fee_small,?_⟩
  filter_upwards [smaller,h] with j hj hh
  intro S G hg hm
  apply uniform_bound
  intro x
  let F := G x
  let a := 𝔼 y, onRows j S x y (F y)
  let b := 𝔼 y, onClean j S x y (F y) hj
  let c := 𝔼 y, onClean j S x x (F y) hj
  let d := 𝔼 y, onRows j S x x (F y)
  let e := 𝔼 y, anchor j S x (F y)
  have hab : |a-b| ≤ ε j := uniform_bound fun y ↦ hh hj S x y _ (hg x y)
  have hbc : |b-c| ≤ tolerance j + tolerance j := clean_menu j S x hj F (hm x)
  have hcd : |c-d| ≤ ε j := by
    rw [abs_sub_comm]
    exact uniform_bound fun y ↦ hh hj S x x _ (hg x y)
  have hde : |d-e| ≤ fee j := uniform_bound fun y ↦ anchor_gap j S x (F y)
  exact (abs_sub_le a d e).trans (add_le_add ((abs_sub_le a c d).trans
    (add_le_add ((abs_sub_le a b c).trans (add_le_add hab hbc)) hcd)) hde)

/-- Hints of bounded range can be retained on both sides. In the comparison
experiment only the first opening determines the ordinary batch. -/
theorem simulate (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (S : Split i) (G : Probe i),
        FitsProbe i G (P.eval i) → HasMenus i G →
          |rowScore i S G - baseline i S G| ≤ ε i := by
  obtain ⟨ε,he,h⟩ := unplant_gap hl P
  refine ⟨_,negligible_ofReal_add bodyFee_small he,?_⟩
  filter_upwards [h] with j hj
  intro S G hg hm
  exact (abs_sub_le _ _ _).trans (add_le_add (row_gap j S G) (hj S G hg hm))

theorem hints {L : Type} [Fintype L] (a : PairHalf k → PairHalf k → L)
    (d : PairHalf k → L → Observer k) (h : Fintype.card L ≤ HelperEntropy.allowance k) :
    HasMenus k (fun x y ↦ d x (a x y)) := by
  intro x
  exact ⟨fun b ↦ common_menu k (fun z ↦ a x (z,b)) (d x) h,
    fun b ↦ common_menu k (fun z ↦ a x (b,z)) (d x) h⟩

/-! ## The independent opening has negligible recovery -/

section

open Mini.Remix.Roll.Wet.Public (uniformRate)
variable (f : Guess k)
def last : Probe k := fun _ y ↦ HelperEntropy.recover k f (assemble k π y)

theorem check_le (x y : PairHalf k) (X : Obs) :
    flag (answers k π f x y X = true) ≤ flag (last k π f x y X = true) := by
  rw [answers,check_flag]
  unfold last full flag
  split
  · next h => exact (ite_eq_left h.2.2.2.1).ge
  split <;> norm_num

theorem baseline_le :
    baseline k π (answers k π f) ≤ baseline k π (last k π f) :=
  Finset.expect_le_expect fun x _ ↦ Finset.expect_le_expect fun y _ ↦
    Finset.expect_le_expect fun _ _ ↦ Span.mono_E _ fun _ ↦ check_le _ _ _ x y _

theorem last_eq :
    baseline k π (last k π f) = 𝔼 s, score (fresh k) (fun _ ↦ HelperEntropy.recover k f s) := by
  unfold baseline
  rw [Finset.expect_comm]
  refine Fintype.expect_equiv (assemble k π) _ _ fun y ↦ ?_
  rw [score_eq]
  unfold anchor last
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun A _ ↦
    Fintype.expect_equiv (assemble k π) _ _ (fun _ ↦ rfl)

theorem baseline_secure (hl : Hard dimension) (S : ∀ j, Split j) (P : Polynomial ℕ)
    (g : ∀ j, Guess j) (hg : FitsGuess P g) :
    negligible (fun j ↦ ENNReal.ofReal (baseline j (S j) (last j (S j) (g j)))) := by
  obtain ⟨ε,hε,he⟩ := public_model hl (recoverCost P)
  obtain ⟨δ,hδ,hd⟩ := compare_both hl (recoverCost P)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add Affine.Lossy.Hash.small_chance hε) hδ)
  filter_upwards [he,hd,smaller] with j hj hn hk
  rw [last_eq]
  have ht := Finset.expect_le_expect (s := Finset.univ) fun s _ ↦
    (sub_le_iff_le_add'.mp (abs_le.mp
      (hn hk (fun _ ↦ HelperEntropy.recover j (g j) s)
        (fun _ ↦ recover_gates j (g j) (hg j) s))).2).trans
      (add_le_add_left (hj hk _ (recover_gates j (g j) (hg j) s)) _)
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,chance_eq] at ht
  exact ENNReal.ofReal_le_ofReal ht

theorem check_baseline_secure (hl : Hard dimension) (S : ∀ j, Split j) (P : Polynomial ℕ)
    (g : ∀ j, Guess j) (hg : FitsGuess P g) :
    negligible (fun j ↦ ENNReal.ofReal (baseline j (S j) (answers j (S j) (g j)))) :=
  negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (baseline_le j (S j) (g j)))
    (baseline_secure hl S P g hg)

/-- The ordinary comparison is already negligible for the full test.
Only its change under the two planted row constraints is needed. -/
theorem circular_iff_excess (hl : Hard dimension) (S : ∀ j, Split j) :
    Circular ↔ ∀ (P : Polynomial ℕ) (g : ∀ j, Guess j), FitsGuess P g →
      negligible (fun j ↦ ENNReal.ofReal
        (rowScore j (S j) (answers j (S j) (g j)) -
          baseline j (S j) (answers j (S j) (g j)))) := by
  rw [circular_iff_rows hl S]
  constructor
  · intro h P g hg
    refine negligible_of_le ?_ (h P g hg)
    intro j
    apply ENNReal.ofReal_le_ofReal
    apply sub_le_self
    unfold baseline anchor
    iterate 3
      apply Finset.expect_nonneg
      intro _ _
    refine (expectation_const _ 0).symm.le.trans (Span.mono_E _ fun _ ↦ ?_)
    unfold flag
    split <;> norm_num
  intro h P g hg
  refine negligible_of_le ?_ (negligible_ofReal_add (h P g hg)
    (check_baseline_secure hl S P g hg))
  intro j
  rw [sub_add_cancel]

theorem limited_check (hl : Hard dimension) (S : ∀ j, Split j) (P : Polynomial ℕ)
    (g : ∀ j, Guess j) (hg : FitsGuess P g)
    (hm : ∀ᶠ j in atTop, HasMenus j (answers j (S j) (g j))) :
    negligible (fun j ↦ ENNReal.ofReal (rowScore j (S j) (answers j (S j) (g j)))) := by
  obtain ⟨ε,he,h⟩ := simulate hl (allCost P)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (check_baseline_secure hl S P g hg) he)
  filter_upwards [h,hm] with j hj ht
  have hn : FitsProbe j (answers j (S j) (g j)) ((allCost P).eval j) :=
    fun a b ↦ check_gates _ _ a b _ P (hg j)
  exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (abs_le.mp (hj _ _ hn ht)).2)

end

end FormalProof4FHE.LWE.GSWOneCircular.PlantedMasks
