import FormalProof4FHE.LWE.GSWOneCircularOuterBlockSecurity

/-! # A diagonal comparison at each fixed base and block -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BlockDiagonal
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
open IntervalDepth (residue)
open NativeSketch (centered)
open NativeTag (OnMasks)
open NativeFixedBody (test)
open ResponseQuantile (cell)
open NativeBlock (Price)
open NativeHints (body)
open IntervalDepth (costAt)
open HintRank (dimensionOf)

/-! ## Conditioning the masks on the affine part of the stored key -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "µ" => noise k
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "I" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "sets" => PositiveSet.sets k
local notation "part" T:arg t:arg => IntervalBits.high k T (width (FreeSet.index k)) t
local notation "cost" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))
local notation "pay" δ:arg => ((dimension k:ℝ) * δ)

/-- At a fixed ordinary base b, the row t sets only the display.
The column s controls the law of the masks. -/
noncomputable def table (F : offer) (T : Rows) (b : Y) (t s : Ks) :=
  cell k F (b - body k T s) s (b + part T t) 0

theorem row {D : ℕ} (P : Polynomial ℕ) {δ : ℝ}
    (hp : Price k µ D (cost P) 1 δ) (hδ : 0 ≤ δ)
    (F : offer) (hf : OnMasks k F (P.eval k)) (T : Rows) (ht : D ≤ T.card)
    (b : Y) (t : Ks) : (𝔼 s, |table k F T b t s|) ≤ pay δ := by
  let C (s : Ks) := body k T s + part T t
  let B (_ : Ks) := Equiv.addRight (part T t)
  have hl : NativeTag.Local k D 1 F C B b := by
    refine ⟨T,ht,Unit,inferInstance,by simp,fun _ ↦ (),fun a _ ↦ CommonPhase.linear k T a,
      fun _ _ ↦ 0,fun _ _ ↦ b + part T t,fun s ↦ ⟨?_,rfl⟩⟩
    dsimp only [C,B,Equiv.coe_addRight]
    rw [CommonPhase.linear_body]
    abel
  have hh (p : I) (_ : p ∈ Finset.univ) :=
    IntervalDepth.per_body k µ P hp hδ p F hf C B b hl
  have H := Finset.sum_le_sum hh
  rw [← Finset.expect_sum_comm,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at H
  refine le_trans (Finset.expect_le_expect fun s _ ↦ ?_) H
  have hn (p : I) (_ : p ∈ Finset.univ) : 0 ≤ costAt k µ p F C B b s := abs_nonneg _
  unfold table cell
  split
  · rename_i h
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum hn (Finset.mem_univ h.choose))
    rw [NeighborPanels.at_response,costAt]
    have he : C s + b - B s b = body k T s := by
      dsimp only [C,B,Equiv.coe_addRight]
      abel
    rw [he]
    rfl
  rw [abs_zero]
  exact Finset.sum_nonneg hn

theorem diagonal {D : ℕ} (P : Polynomial ℕ) {δ : ℝ}
    (hp : Price k µ D (cost P) 1 δ) (hδ : 0 ≤ δ)
    (F : offer) (hf : OnMasks k F (P.eval k)) (T : Rows) (ht : D ≤ T.card) (b : Y) :
    (𝔼 s, |table k F T b s s|) ≤ (dimensionOf (table k F T b) : ℝ) * (pay δ) :=
  HintRank.diagonal _ (row k P hp hδ F hf T ht b)

end

/-! ## Measuring the rank on masks alone -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "part" T:arg t:arg => IntervalBits.high k T (width (FreeSet.index k)) t
local notation "fn" => PlantedMasks.Mask k → ℝ

noncomputable def masks (F : offer) (T : Rows) (b : Y) (t : Ks) :=
  centered k F (b+part T t)

noncomputable def applyMask (T : Rows) (b : Y) : (fn) →ₗ[ℝ] (Ks → ℝ) where
  toFun f s := ShiftedMenus.read k (b-body k T s) s f
  map_add' f h := by
    funext s
    by_cases hs : ∃ p, s p = true
    · simp only [ShiftedMenus.read,dite_eq_left hs,Pi.add_apply,Finset.expect_add_distrib,
        expectation_add]
    simp [ShiftedMenus.read,hs]
  map_smul' u f := by
    funext s
    have he : u • f = fun X ↦ u * f X := by
      funext X
      exact smul_eq_mul _ _
    rw [he]
    exact ShiftedMenus.read_mul k (b-body k T s) s u f

theorem rank (F : offer) (T : Rows) (b : Y) :
    dimensionOf (table k F T b) ≤ dimensionOf (masks k F T b) := by
  have he : table k F T b = (applyMask k T b) ∘ masks k F T b := by
    funext t s
    exact (ShiftedMenus.read_cell k _ _ _ _).symm
  rw [he]
  exact HintRank.compose _ _

end

/-! ## Putting back the exact fresh-key signal -/

section
variable (k : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "offer" => ViewObserver k
local notation "µ" => noise k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))
local notation "part" T:arg t:arg => IntervalBits.high k T (width (FreeSet.index k)) t
local notation "cost" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))
local notation "pay" δ:arg => ((dimension k:ℝ) * δ)

/-- At a fixed display x, include the whole genuine signal in the
conditioning. The zero-secret convention agrees with ResponseQuantile. -/
noncomputable def bias (F : offer) (x : Y) (s : Ks) :=
  cell k F (x-sig s) s x 0

theorem unit (F : offer) (x : Y) (s : Ks) : |bias k F x s| ≤ 1 :=
  ResponseQuantile.cell_unit k F _ _ _ _

theorem remove (F : offer) (T : Rows) (b : Y) (s : Ks) :
    |bias k F (b+part T s) s - table k F T b s s| ≤ toll := by
  have he : b + part T s - sig s = b - (body k T s + IntervalBits.low k T w s) := by
    rw [IntervalBits.low,← NativePatch.patch_signal k T s]
    abel
  rw [bias,table,he]
  by_cases h : ∃ p, s p = true
  · simp only [cell,dite_eq_left h]
    rw [NeighborPanels.at_response,NeighborPanels.at_response,residue,residue,
      sub_sub_sub_cancel_right]
    exact IntervalBits.erase k T w (test k h.choose b (b+part T s) F) s (body k T s)
  simp only [cell,dite_eq_right h,sub_zero,abs_zero]
  unfold IntervalBits.loss Reduction.loss
  positivity

theorem estimate {D : ℕ} (P : Polynomial ℕ) {δ : ℝ}
    (hp : Price k µ D (cost P) 1 δ) (hδ : 0 ≤ δ)
    (F : offer) (hf : OnMasks k F (P.eval k)) (T : Rows) (ht : D ≤ T.card) (b : Y) :
    (𝔼 s, |bias k F (b+part T s) s|) ≤ toll + (dimensionOf (table k F T b) : ℝ) * (pay δ) := by
  refine le_trans ?_ (add_le_add le_rfl (diagonal k P hp hδ F hf T ht b))
  conv_rhs => rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty toll,
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans (remove k F T b s))

end

end FormalProof4FHE.LWE.GSWOneCircular.BlockDiagonal
