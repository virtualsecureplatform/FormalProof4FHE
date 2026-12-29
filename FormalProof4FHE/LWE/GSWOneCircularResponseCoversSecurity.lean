import FormalProof4FHE.LWE.GSWOneCircularResponseCoversRank

/-! # Response records without membership or stability requirements -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseCovers
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (aux)
open FreeSet (amount)
open NativeSketch (centered)
open NativeTag (OnMasks)
open NativeHints (response)
open PairMarkers (first residual)
open PanelVertices (Count bits)

/-! ## Neighborhoods specified by incident words -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "m" => amount k
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "sets" => PositiveSet.sets k
local notation "Idx" => {A // A ∈ PositiveSet.sets k}
local notation "recall" => Affine.Body k → Finset (Fin (dimension k))
local notation "corr" A:arg => ActiveProducts.correction k (Subtype.val A)

/-- The set is chosen at y. There is no condition on the set at x. -/
def Agrees (V : Rows) (x y : Y) :=
  residual k x = residual k y ∧ ∀ i j, i ∈ V ∨ j ∈ V →
    x (first k i j) = y (first k i j)

noncomputable def nearby (B : recall) (x : Y) := Finset.univ.filter fun y ↦ Agrees k (B y) x y

theorem mem (B : recall) (x : Y) : x ∈ nearby k B x :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,fun _ _ _ ↦ rfl⟩

theorem disjoint (B : recall) (y : Y) (A : Idx) (ha : Disjoint A.val (B y)) :
    y ∈ nearby k B (y - corr A) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
  · simpa only [sub_add_cancel] using (PairMarkers.identical k (y - corr A) A.val).symm
  intro i j h
  have hh : ¬ PairPacking.Meets A.val (i,j) := by
    intro e
    exact h.elim (Finset.disjoint_left.mp ha e.1) (Finset.disjoint_left.mp ha e.2.1)
  rw [Pi.sub_apply,PairMarkers.reference,ite_eq_right hh,sub_zero]

theorem count_hits (B : recall) (y : Y) (Q : ℕ) (ht : Count k Q (B y)) :
    Covered k Q (nearby k B) y := by
  let T := (sets).filter (fun A ↦ Disjoint A (B y))
  let S := T.subtype (fun A ↦ A ∈ sets)
  have he : S.card = (N - (B y).card).choose m := by
    unfold S
    rw [Finset.card_subtype, Finset.filter_true_of_mem
      (show ∀ A ∈ T, A ∈ sets from fun _ h ↦ (Finset.mem_filter.mp h).1)]
    change ((SparseClique.supports N m).filter fun A ↦ Disjoint A (B y)).card = _
    rw [CleanTrials.count_clear,Finset.card_powersetCard,Finset.card_compl,Fintype.card_fin]
  have hs : S ⊆ hits k (nearby k B) y := by
    intro A hA
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      disjoint k B y A (Finset.mem_filter.mp (Finset.mem_subtype.mp hA)).2⟩
  unfold Covered
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Finset.card_le_card hs))
  rw [he,Fintype.card_coe,PositiveSet.sets,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  exact ht

noncomputable def bad (Q : ℕ) (B : recall) := 𝔼 y, if Count k Q (B y) then (0:ℝ) else 1

theorem bad_bound (Q : ℕ) (B : recall) : loss k Q (nearby k B) ≤ bad k Q B := by
  refine Finset.expect_le_expect fun y _ ↦ ?_
  by_cases h : Count k Q (B y)
  · rw [ite_eq_left (count_hits k B y Q h),ite_eq_left h]
  rw [ite_eq_right h]
  split <;> norm_num

end

/-! ## Arbitrary linear combinations at a display -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "recall" => Affine.Body k → Finset (Fin (dimension k))

/-- The generators need no circuits. Coefficients can grow arbitrarily
and vary with both response vectors. -/
def Span (F : offer) (B : recall) (l : ℕ) :=
  ∀ x : Y, ∃ u : Fin l → Mask → ℝ, ∀ y : Y, Agrees k (B y) x y →
    ∃ v : Fin l → ℝ, ∀ X : Mask, centered k F y X = ∑ i, v i * u i X

theorem low {F : offer} {B : recall} {l : ℕ} (h : Span k F B l)
    (hr : l + 1 ≤ K^m) :
    Local k F (nearby k B) := by
  intro x
  refine ⟨mem k B x,?_⟩
  obtain ⟨u,hu⟩ := h x
  choose v hv using fun y : ↥(nearby k B x) ↦ hu _ (Finset.mem_filter.mp y.property).2
  intro c j X
  let V : Matrix (nearby k B x) (Fin l) ℝ := Matrix.of v
  let W₀ : Matrix (Fin l) Ks ℝ := Matrix.of fun i z ↦ u i (X + (RowColumn.change k c j z 0).1)
  have he : matrix k F (nearby k B x) c j X = V * W₀ := by
    ext y z
    exact hv y _
  rw [he]
  refine (Nat.add_le_add_right ?_ 1).trans hr
  simpa using (Matrix.rank_mul_le_left V W₀).trans (Matrix.rank_le_card_width V)

/-- A label can specify the answer up to an arbitrary real factor. -/
def Listed (F : offer) (B : recall) (l : ℕ) :=
  ∀ x : Y, ∃ u : Fin l → Mask → ℝ, ∀ y : Y, Agrees k (B y) x y →
    ∃ (i : Fin l) (v : ℝ), ∀ X, centered k F y X = v * u i X

theorem listed {F : offer} {B : recall} {l : ℕ} (h : Listed k F B l) :
    Span k F B l := by
  intro x
  obtain ⟨u,hu⟩ := h x
  refine ⟨u,fun y hy ↦ ?_⟩
  obtain ⟨i,v,hv⟩ := hu y hy
  exact ⟨fun j ↦ if j = i then v else 0,fun X ↦ by simp [hv,ite_mul]⟩

def Determines (F : offer) (B : recall) :=
  ∀ x y : Y, Agrees k (B y) x y → centered k F y = centered k F x

theorem one {F : offer} {B : recall} (h : Determines k F B) :
    Span k F B 1 := by
  refine listed k fun x ↦ ⟨fun _ ↦ centered k F x,fun y hy ↦ ⟨0,1,fun X ↦ ?_⟩⟩
  rw [h x y hy,one_mul]

end

/-! ## The original fresh-key comparison for response covers -/

section

theorem by_count (hl : OuterLWE.Secure FreeSet.index aux) (P Q : Polynomial ℕ)
    (F : Observers) (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (B : ∀ i, Affine.Body i → Finset (Fin (dimension i)))
    (hr : ∀ᶠ i in atTop, Local i (F i) (nearby i (B i)))
    (hn : negligible (fun i ↦ ENNReal.ofReal (bad i (Q.eval i) (B i)))) :
    DigitSlice.Secure noise F := by
  refine secure hl P Q F hf (fun i ↦ nearby i (B i)) hr
    (negligible_of_eventuallyLE ?_ hn)
  exact Eventually.of_forall fun i ↦ ENNReal.ofReal_le_ofReal (bad_bound i _ _)

theorem size_bound (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (B : ∀ i, Affine.Body i → Finset (Fin (dimension i)))
    (hr : ∀ᶠ i in atTop, Local i (F i) (nearby i (B i)))
    (a : ℕ) (hn : negligible (fun i ↦ ENNReal.ofReal
      (𝔼 y, if ((B i y).card:ℝ) + amount i + (1/2:ℝ)^(bits i a)*dimension i ≤
        dimension i then (0:ℝ) else 1))) :
    DigitSlice.Secure noise F := by
  refine by_count hl P ((Polynomial.X+1)^a) F hf B hr (negligible_of_eventuallyLE ?_ hn)
  refine Eventually.of_forall fun i ↦ ENNReal.ofReal_le_ofReal ?_
  simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,bad]
  refine Finset.expect_le_expect fun y _ ↦ ?_
  split
  · split <;> norm_num
  rename_i h
  rw [ite_eq_right (fun hh ↦ h (PanelVertices.useful i a hh))]

theorem constant (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (B : ∀ i, Affine.Body i → Finset (Fin (dimension i)))
    (hr : ∀ᶠ i in atTop, Local i (F i) (nearby i (B i)))
    {p : ℝ} (hp : p < 1) (hn : negligible (fun i ↦ ENNReal.ofReal
      (𝔼 y, if ((B i y).card:ℝ) ≤ p*dimension i then (0:ℝ) else 1))) :
    DigitSlice.Secure noise F := by
  refine size_bound hl P F hf B hr 1 (negligible_of_eventuallyLE ?_ hn)
  filter_upwards [PanelVertices.length hp] with i hi
  apply ENNReal.ofReal_le_ofReal
  refine Finset.expect_le_expect fun y _ ↦ ?_
  by_cases h : ((B i y).card:ℝ) ≤ p*dimension i
  · rw [ite_eq_left (show ((B i y).card:ℝ) + amount i + (1/2:ℝ)^(bits i 1)*dimension i ≤
      dimension i by linarith),ite_eq_left h]
  rw [ite_eq_right h]
  split <;> norm_num

theorem determined (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ)
    (F : Observers) (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (B : ∀ i, Affine.Body i → Finset (Fin (dimension i)))
    (hr : ∀ᶠ i in atTop, Determines i (F i) (B i))
    {p : ℝ} (hp : p < 1) (hn : negligible (fun i ↦ ENNReal.ofReal
      (𝔼 y, if ((B i y).card:ℝ) ≤ p*dimension i then (0:ℝ) else 1))) :
    DigitSlice.Secure noise F := by
  refine constant hl P F hf B ?_ hp hn
  filter_upwards [hr,eventually_ge_atTop 1,FreeSet.growing.eventually (eventually_ge_atTop 1)]
    with i hi hk hm
  have hm' : 0 < amount i := by unfold FreeSet.amount; positivity
  exact low i (one i hi) (le_trans (by omega : 1+1 ≤ i+1) (Nat.le_pow hm'))

end

end FormalProof4FHE.LWE.GSWOneCircular.ResponseCovers
