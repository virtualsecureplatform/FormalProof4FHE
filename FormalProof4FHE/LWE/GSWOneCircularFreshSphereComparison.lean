import FormalProof4FHE.LWE.GSWOneCircularFreshSphereCount

/-! # The fresh GSW game with a nearby message and extra side information -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.FreshSphere
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open PairBalance (test)
open BinaryAux (compressedView)
open NativePublic (rowMask)
open NativeDiagonal (probe energy)
open DigitSlice (layer avg addAt)
open NativeMeasure (countAt)
open NativeHints (translated)

open NativeHints (upperPart body observeBody internalGap adjust record)
open RowColumn (price row panel bill)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open RowColumn (rate change branch compressed)
open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (sum_expect abs_mean)
open FreshEntropy (Source of_cap advice reserve error)
open NativeHints (Label as_message restore)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (observe blank toZero zero_bound)
open PrecisionGates (twoWidths twoWidths_fits)
open NativeShort (dist dif mem_dif)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)

/-! ## Side information about the secret and its selected neighbor -/

section
variable {n : ℕ} {L : Type} [Fintype L]

noncomputable def tagged (A : Finset (Bits n)) (a : Bits n → L) : Finset (Bits n × L) :=
  A.image fun t ↦ (t,a t)

omit [Fintype L] in
theorem size_tagged (A : Finset (Bits n)) (a : Bits n → L) :
    (tagged A a).card = A.card :=
  Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)

omit [Fintype L] in
theorem avg_tagged (A : Finset (Bits n)) (a : Bits n → L) (f : Bits n × L → ℝ) :
    (𝔼 t ∈ tagged A a, f t) = 𝔼 t ∈ A, f (t,a t) := by
  rw [Finset.expect_eq_sum_div_card,Finset.expect_eq_sum_div_card,size_tagged,tagged,
    Finset.sum_image]
  intro x _ y _ he
  exact congrArg Prod.fst he

end

theorem hints (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L : Type) [Fintype L] (j : ℕ)
        (a : Bits (dimension i) → Bits (dimension i) → L)
        (D : Bits (dimension i) × L → ViewObserver i)
        (u v : Bits (dimension i) × L → Bits (dimension i)),
        Fintype.card L * 2^reserve i (dims (atRoot i)) ≤ (dimension i).choose j →
        (∀ t, Mixture (StoredParity.Circuit.wires i) (D t) (P.eval i)) →
        (𝔼 s, 𝔼 t ∈ sphere s j,
          |observe i (D (t,a s t)) s (u (t,a s t)) -
            observe i (D (t,a s t)) s (v (t,a s t))|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := FreshLabels.lists dims hd hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with i hi
  intro L hL j a D u v hj hD
  let : Nonempty L := ⟨a (fun _ ↦ false) (fun _ ↦ false)⟩
  have hs : 0 < (dimension i).choose j := lt_of_lt_of_le (by positivity) hj
  let t := fun s ↦ tagged (sphere s j) (a s)
  have hf : ∀ s, (dimension i).choose j ≤ (t s).card := fun s ↦ by
    simp only [t,size_tagged,card,le_refl]
  have hc : Fintype.card (Bits (dimension i) × L) * 2^reserve i (dims (atRoot i)) ≤
      2^dimension i * (dimension i).choose j := by
    rw [Fintype.card_prod,show Fintype.card (Bits (dimension i)) = 2^dimension i from
      by simp [Bits],mul_assoc]
    exact Nat.mul_le_mul_left _ hj
  have hh := hi _ t _ D (fun b ↦ stamp (native i) (publicSamples i) (u b))
    (fun b ↦ stamp (native i) (publicSamples i) (v b)) hs hf hc hD
  simp only [t,avg_tagged] at hh
  simp_rw [as_message]
  exact hh

/-! ## GSW with a sparse random change and the exact self-key comparison -/

section

theorem all (hl : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (L : Type) [Fintype L] (j : ℕ)
        (a : Bits (dimension i) → Bits (dimension i) → L)
        (D : Bits (dimension i) × L → ViewObserver i)
        (u v : Bits (dimension i) × L → Bits (dimension i)),
        radius i ≤ j → j + radius i ≤ dimension i → Fintype.card L ≤ 2^spare i →
        (∀ t, Mixture (StoredParity.Circuit.wires i) (D t) (P.eval i)) →
        (𝔼 s, 𝔼 t ∈ sphere s j,
          |observe i (D (t,a s t)) s (u (t,a s t)) -
            observe i (D (t,a s t)) s (v (t,a s t))|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := hints twoWidths twoWidths_fits hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h,room] with i hi hr
  intro L hL j a D u v hj hv hc hD
  exact hi L j a D u v ((Nat.mul_le_mul_right _ hc).trans
    (hr.2.trans (band hj hv))) hD

theorem adjacent (hl : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ D,
        Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        (𝔼 s, 𝔼 t ∈ sphere s (radius i),
          |observe i D s t - observe i D s (blank i)|) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := all hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [h,room] with i hi hr
  intro D hD
  refine hi Unit _ (fun _ _ ↦ ()) (fun _ ↦ D) Prod.fst (fun _ ↦ blank i)
    le_rfl (by rw [← two_mul]; exact hr.1) ?_ (fun _ ↦ hD)
  rw [Fintype.card_unit]
  exact Nat.one_le_two_pow

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "K" => Bits (dimension k)
local notation "adv" => advantage (native k) N (publicSamples k) (fresh k)

noncomputable def movement (D : ViewObserver k) :=
  |𝔼 s : K, (observe k D s s - 𝔼 t ∈ sphere s (radius k), observe k D s t)|

theorem close (D : ViewObserver k) (hr : radius k ≤ N) :
    |adv D - movement k D| ≤ 𝔼 s, 𝔼 t ∈ sphere s (radius k),
      |observe k D s t - observe k D s (blank k)| := by
  rw [NativeHints.advantage_eq,movement]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect ?_)
  intro s _
  have hs : (sphere s (radius k)).Nonempty :=
    Finset.card_pos.mp (by rw [card]; exact Nat.choose_pos hr)
  rw [sub_sub_sub_cancel_left]
  conv_lhs => arg 1; rhs; rw [← Finset.expect_const hs (observe k D s (blank k))]
  rw [← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

end

theorem circular_iff (hl : Hard twoWidths) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (movement i (D i))) := by
  constructor <;> intro h P D hD
  all_goals
    obtain ⟨ε,he,hh⟩ := adjacent hl P
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (h P D hD) he)
    filter_upwards [hh,room] with i hi hr
    apply ENNReal.ofReal_le_ofReal
    have hu := (close i (D i) (by have := hr.1; omega)).trans (hi _ (hD i))
    linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2]

end

end FormalProof4FHE.LWE.GSWOneCircular.FreshSphere
