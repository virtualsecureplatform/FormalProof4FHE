import FormalProof4FHE.LWE.GSWOneCircularShiftedMenusSecurity

/-! # Matrix rank after fixing a response and a flipped key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NeighborPanels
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
open PrecisionBudget (span)
open FreeSet (amount)
open IntervalDepth (residue)
open NativeParity (offset)
open NativeSketch (centered)
open NativeFixedBody (test)
open ResponseQuantile (cell)
open SparseSigns (high smooth)
open UniformCharge (eval)
open LabeledProjection (Simulates)
open NativeHints (response)
open PanelFamily (rows Rank)
open NativeFixedBody (patch uniform)

/-! ## Conditioning each row on a common response -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "Col" => Fin (count k)
local notation "Mask" => PlantedMasks.Mask k
local notation "sets" => PositiveSet.sets k
local notation "Idx" => {A // A ∈ PositiveSet.sets k}
local notation "slot" => {A // A ∈ PositiveSet.sets k} → PlantedMasks.Mask k → ℝ

/-- Entries may use different fixed response vectors and different circuits. -/
def Available (P : Polynomial ℕ) (f : slot) :=
  ∀ A, ∃ (F : offer) (y : Y), Mixture wire F (P.eval k) ∧ f A = centered k F y

noncomputable def panel (f : slot) (c : Col) (j : ℕ) (X : Mask) : Matrix Idx Ks ℝ :=
  Matrix.of fun A x ↦ f A (X + (RowColumn.change k c j x 0).1)

def Narrow (f : slot) :=
  ∀ c j X, (panel k f c j X).rank + 1 ≤ K^m

theorem transport (p : I) (x y : Y) (F : offer) (c : Col) (j : ℕ)
    (Z : Obs) (a : Ks) :
    eval k (test k p x y F) (Z + RowColumn.change k c j a 0) =
      centered k F y (Z.1 + patch k p (x-Z.2) + (RowColumn.change k c j a 0).1) +
        uniform k F y := by
  rcases Z with ⟨V,z⟩
  have hz : (RowColumn.change k c j a 0).2 = 0 := by
    simp [RowColumn.change,DigitSlice.addAt]
  rw [eval,Prod.mk_add_mk]
  simp only [hz,add_zero,NativeFixedBody.test_save,centered,sub_add_cancel,response,
    add_right_comm V (RowColumn.change k c j a 0).1]

theorem rank (p : I) (x : Y) (F : Idx → offer) (u : Idx → Y)
    (hn : Narrow k (fun A ↦ centered k (F A) (u A))) :
    Rank k (fun A ↦ test k p x (u A) (F A)) (K^m) := by
  intro c j Z
  let M₀ := panel k (fun A ↦ centered k (F A) (u A)) c j (Z.1 + patch k p (x-Z.2))
  let V : Matrix Idx Unit ℝ := Matrix.of fun A _ ↦ uniform k (F A) (u A)
  let H : Matrix Unit Ks ℝ := Matrix.of fun _ _ ↦ 1
  have ht : Matrix.of (rows k (fun A ↦ test k p x (u A) (F A)) c j Z) = M₀ + V * H := by
    ext A a
    simp only [Matrix.of_apply,rows,transport,Matrix.add_apply,M₀,panel]
    simp [V,H,Matrix.mul_apply]
  rw [ht]
  refine (PairRank.add_rank _ _).trans (le_trans (Nat.add_le_add_left ?_ M₀.rank)
    (hn c j (Z.1 + patch k p (x-Z.2))))
  simpa using (Matrix.rank_mul_le_left V H).trans (Matrix.rank_le_card_width V)

end

/-! ## Holding both the displayed response and the flipped key fixed -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "µ" => noise k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "Sgn" => Bits (dimension k) → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "toll" => IntervalBits.loss k (width (FreeSet.index k))
local notation "Mask" => PlantedMasks.Mask k
local notation "sets" => PositiveSet.sets k
local notation "shiftAt" a:arg s:arg A:arg => IntervalOrder.change k A (a s A)
local notation "Idx" => {A // A ∈ PositiveSet.sets k}
local notation "slot" => {A // A ∈ PositiveSet.sets k} → PlantedMasks.Mask k → ℝ
local notation "switch" t:arg A:arg => FreshSphere.flip t (Subtype.val A)
local notation "slack" e:arg =>
  (IntervalFifteen.price k e + IntervalBits.loss k (width (FreeSet.index k)))

theorem at_response (p : I) (F : offer) (s : Ks) (v x y : Y) :
    residue k µ p F s (offset s (0 : Obs)) (x-v) y = residue k µ p F s v x y := by
  simp only [IntervalDepth.residue_eq,offset,Prod.snd_zero,Prod.fst_zero,vecMul_zero,
    sub_zero,add_zero]
  apply congrArg (expectation _)
  funext e
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  rw [show x-v - (binaryEmbed s ᵥ* A + e) = x - (binaryEmbed s ᵥ* A + v + e) by abel]

variable (hk : FreeSet.Ready k) (hs : 4*amount k ≤ span k)
    {P : Polynomial ℕ} {ε : ℝ} (hc : ∀ D : ViewObserver k,
      Mixture (StoredParity.Circuit.wires k) D (Polynomial.eval k (NativeFixedBody.budget P)) →
      Simulates k D ε)
include hk hs hc

theorem single (p : I) (x : Y) (t : Ks) (a : Sgn) (F : Idx → offer) (u : Idx → Y)
    (hf : ∀ A, Mixture wire (F A) (P.eval k))
    (hn : Narrow k (fun A ↦ centered k (F A) (u A))) :
    (𝔼 A : Idx, |residue k µ p (F A) (switch t A)
      (sig (switch t A) + shiftAt a (switch t A) A.val) x (u A)|) ≤ slack ε := by
  have : Nonempty sets := IntervalOrder.nonempty k (PositiveSet.plenty k hk)
  let D (A : Idx) := test k p x (u A) (F A)
  have hu := PanelFamily.point k (SparseSigns.budget k hk hs (le_refl (K^m))) t
    (fun A ↦ a (switch t A) A.val) D
    (PanelFamily.via_rank k (FreeSet.injective t) (rank k p x F u hn))
    (fun A ↦ hc _ (NativeFixedBody.gates k P _ (hf A) p x (u A)))
  refine le_trans ?_ (add_le_add hu le_rfl)
  conv_rhs => rw [← Finset.expect_const (ι := Idx) Finset.univ_nonempty toll,
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun A _ ↦ ?_
  simpa only [high,add_zero,D,NativeFixedBody.ideal_eq,residue] using
    smooth k (switch t A) (a (switch t A) A.val) A.val 0 (D A)

theorem point (x : Y) (t : Ks) (a : Sgn) (f : slot)
    (hf : Available k P f) (hn : Narrow k f) :
    (𝔼 A : Idx, |ShiftedMenus.read k (x - (sig (switch t A) + shiftAt a (switch t A) A.val))
      (switch t A) (f A)|) ≤ N * slack ε := by
  choose F u hg he using hf
  have hn' : Narrow k (fun A ↦ centered k (F A) (u A)) := (funext he) ▸ hn
  let cost (p : I) (A : Idx) := |residue k µ p (F A) (switch t A)
      (sig (switch t A) + shiftAt a (switch t A) A.val) x (u A)|
  have hh (p : I) (_ : p ∈ Finset.univ) : (𝔼 A, cost p A) ≤ slack ε :=
    single k hk hs hc p x t a F u hg hn'
  have H := Finset.sum_le_sum hh
  rw [← Finset.expect_sum_comm,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at H
  refine le_trans (Finset.expect_le_expect fun A _ ↦ ?_) H
  have hz (p : I) (_ : p ∈ Finset.univ) : 0 ≤ cost p A := abs_nonneg _
  rw [he,ShiftedMenus.read_cell]
  unfold cell
  split
  · rename_i h
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum hz (Finset.mem_univ h.choose))
    exact congrArg abs (at_response k _ _ _ _ _ _)
  rw [abs_zero]
  exact Finset.sum_nonneg hz

end

end FormalProof4FHE.LWE.GSWOneCircular.NeighborPanels
