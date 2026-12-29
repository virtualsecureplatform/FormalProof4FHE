import FormalProof4FHE.LWE.GSWOneCircularBlockRecordsSecurity

/-! # Conditional bounds for sums indexed by changing blocks -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BlockExpansion
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open NativeSketch (centered)
open NativeTag (OnMasks)
open NativeFixedBody (test)
open NativeBlock (Price)
open HintRank (dimensionOf)
open BlockDiagonal (bias)
open ShiftedMenus (read read_mul read_cell)

/-! ## One fixed-response mask test at a shifted display -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))
local notation "Mask" => PlantedMasks.Mask k
local notation "part" T:arg t:arg => IntervalBits.high k T (width (FreeSet.index k)) t
local notation "cost" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))
local notation "fn" => PlantedMasks.Mask k → ℝ
local notation "pay" δ:arg => ((dimension k:ℝ) * δ)
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)

def Realized (P : Polynomial ℕ) (f : fn) :=
  ∃ (F : offer) (y : Y), Mixture wire F (P.eval k) ∧ f = centered k F y

def freeze (F : offer) (y : Y) : offer := fun X ↦
  F (save ((IntervalCover.Circuit.Gates.Decode.unpack g pub (n := N) X).1,y))

theorem same (F : offer) (y z : Y) : centered k (freeze k F y) z = centered k F y := by
  funext X
  simp only [centered,NativeFixedBody.uniform,NativeHints.response,freeze,
    IntervalCover.Circuit.Gates.Decode.unpack,readView_storeTranscript]

noncomputable def measure (T : Rows) (b : Y) (s : Ks) (f : fn) :=
  |read k (b + part T s - sig s) s f|

theorem one {D : ℕ} (P : Polynomial ℕ) {δ : ℝ}
    (hp : Price k µ D (cost P) 1 δ) (hδ : 0 ≤ δ) (T : Rows) (ht : D ≤ T.card) (b : Y)
    (f : fn) (hf : Realized k P f) :
    (𝔼 s, measure k T b s f) ≤ toll + pay δ := by
  obtain ⟨F,y,hF,rfl⟩ := hf
  let G := freeze k F y
  have hg : OnMasks k G (P.eval k) := fun z ↦ ⟨F,y,hF,same k F y z⟩
  have hh : dimensionOf (BlockDiagonal.table k G T b) ≤ 1 := by
    refine (BlockDiagonal.rank k G T b).trans ?_
    have hx := HintRank.expanded (BlockDiagonal.masks k G T b)
      (fun _ : Unit ↦ centered k F y)
      (fun t ↦ Submodule.subset_span ⟨(),(same k F y _).symm⟩)
    simpa only [Fintype.card_unit] using hx
  have hu := BlockDiagonal.estimate k P hp hδ G hg T ht b
  refine le_trans (le_of_eq ?_) (hu.trans (add_le_add le_rfl
    (mul_le_of_le_one_left (by positivity) (by exact_mod_cast hh))))
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [measure,← same k F y (b+part T s),read_cell]
  rfl

end

/-! ## Signed combinations chosen after seeing the key and responses -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "µ" => noise k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))
local notation "Mask" => PlantedMasks.Mask k
local notation "part" T:arg t:arg => IntervalBits.high k T (width (FreeSet.index k)) t
local notation "cost" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))
local notation "pay" δ:arg => ((dimension k:ℝ) * δ)
local notation "Plan" => Affine.Body k → Finset (Fin (dimension k)) → ℝ
local notation "Series" => Affine.Body k → Finset (Fin (dimension k)) → PlantedMasks.Mask k → ℝ
local notation "takeAt" f:arg x:arg T:arg s:arg =>
  f (x - IntervalBits.high k T (width (FreeSet.index k)) s) T

/-- Cost applies only at a used term. The block and the mask test can
be chosen independently at each b. -/
def Valid (D : ℕ) (P : Polynomial ℕ) (u : Plan) (f : Series) :=
  ∀ b T, 0 ≤ u b T ∧ (u b T ≠ 0 → D ≤ T.card ∧ Realized k P (f b T))

noncomputable def volume (u : Plan) := 𝔼 b, ∑ T, u b T

def Fits (F : offer) (u : Plan) (f : Series) (y : Y) (s : Ks) (r : ℝ) :=
  ∃ v : Rows → ℝ, (∀ T, |v T| ≤ takeAt u y T s) ∧
    ∀ X, |centered k F y X - ∑ T, v T * (takeAt f y T s) X| ≤ r

noncomputable def bill (u : Plan) (f : Series) (y : Y) (s : Ks) :=
  ∑ T, (takeAt u y T s) * |read k (y-sig s) s (takeAt f y T s)|

theorem point {F : offer} {u : Plan} {f : Series} {y : Y} {s : Ks} {r : ℝ}
    (hr : 0 ≤ r) (h : Fits k F u f y s r) :
    |bias k F y s| ≤ r + bill k u f y s := by
  obtain ⟨v,hv,hh⟩ := h
  let G (T : Rows) (X : Mask) := v T * (takeAt f y T s) X
  have he := ShiftedMenus.contraction k (y-sig s) s (centered k F y)
    (fun X ↦ ∑ T, G T X) hr hh
  rw [read_cell,ShiftedMenus.read_sum k _ _ Finset.univ G] at he
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans he)).trans
    (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T _ ↦ ?_)
  dsimp only [G]
  rw [read_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (hv T) (abs_nonneg _)

theorem shift (u : Plan) (f : Series) :
    (𝔼 y, 𝔼 s, bill k u f y s) =
      𝔼 b, ∑ T, u b T * 𝔼 s, measure k T b s (f b T) := by
  simp only [bill,Finset.expect_sum_comm,Finset.mul_expect]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  symm
  refine Fintype.expect_equiv (Equiv.addRight (part T s)) _ _ fun b ↦ ?_
  simp only [Equiv.coe_addRight,add_sub_cancel_right,measure]

theorem finite {D : ℕ} (P : Polynomial ℕ) {δ : ℝ}
    (hp : Price k µ D (cost P) 1 δ) (hδ : 0 ≤ δ)
    (u : Plan) (f : Series) (hu : Valid k D P u f) :
    (𝔼 y, 𝔼 s, bill k u f y s) ≤ volume k u * (toll + pay δ) := by
  rw [shift,volume,Finset.expect_mul]
  refine Finset.expect_le_expect fun b _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun T _ ↦ ?_
  by_cases h : u b T = 0
  · rw [h,zero_mul,zero_mul]
  obtain ⟨ht,hf⟩ := (hu b T).2 h
  exact mul_le_mul_of_nonneg_left (one k P hp hδ T ht b _ hf) (hu b T).1

theorem compare {D r : ℕ} (P : Polynomial ℕ) {δ : ℝ}
    (hp : Price k µ D (cost P) 1 δ) (hδ : 0 ≤ δ)
    (F : offer) (u : Plan) (f : Series) (hu : Valid k D P u f) (hv : volume k u ≤ r)
    (a : Y → Ks → ℝ) (ha : ∀ y s, 0 ≤ a y s) (hc : ∀ y s, Fits k F u f y s (a y s)) :
    BlockDiagonal.target k F ≤ (𝔼 y, 𝔼 s, a y s) + (r:ℝ) * (toll + pay δ) := by
  have ht := (finite k P hp hδ u f hu).trans
    (mul_le_mul_of_nonneg_right hv (by unfold IntervalBits.loss Reduction.loss; positivity))
  refine le_trans ?_ (add_le_add le_rfl ht)
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun y _ ↦ ?_
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun s _ ↦ point k (ha y s) (hc y s)

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockExpansion
