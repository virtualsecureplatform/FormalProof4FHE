import FormalProof4FHE.LWE.GSWOneCircularShiftedMenusBias

/-! # Approximating a centered mask test by signed averages -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ShiftedMenus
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
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open FreeSet (aux)
open FreeSet (amount)
open NativeParity (offset)
open NativeSketch (centered)
open NativeTag (OnMasks)
open NativeFixedBody (test)
open ResponseQuantile (entry cell)

/-! ## A linear functional on the centered mask tests -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "Ks" => Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Noise" => ProbComp.sampleIID (count k) (noise k)
local notation "fn" => PlantedMasks.Mask k → ℝ

noncomputable def read (b : Y) (s : Ks) (f : fn) :=
  if h : ∃ p, s p = true then
    expectation Noise fun e ↦ 𝔼 X, f (X + NativeFixedBody.patch k h.choose
      (b-(binaryEmbed s ᵥ* X + e)))
  else 0

theorem read_cell (b : Y) (s : Ks) (F : offer) (x : Y) :
    read k b s (centered k F x) = cell k F b s x 0 := by
  simp only [read,cell,IntervalDepth.residue_eq,offset,Prod.fst_zero,Prod.snd_zero,
    vecMul_zero,sub_zero,add_zero]

theorem read_sum {T : Type} (b : Y) (s : Ks) (A : Finset T) (f : T → fn) :
    read k b s (fun X ↦ ∑ i ∈ A, f i X) = ∑ i ∈ A, read k b s (f i) := by
  by_cases h : ∃ p, s p = true
  · simp only [read,dite_eq_left h,Finset.expect_sum_comm,expectation,Finset.mul_sum]
    exact Finset.sum_comm
  simp [read,h]

theorem read_mul (b : Y) (s : Ks) (u : ℝ) (f : fn) :
    read k b s (fun X ↦ u * f X) = u * read k b s f := by
  by_cases h : ∃ p, s p = true
  · simp only [read,dite_eq_left h,← Finset.mul_expect,expectation,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
  simp [read,h]

theorem read_mean {T : Type} (b : Y) (s : Ks) (A : Finset T) (f : T → fn) :
    read k b s (fun X ↦ 𝔼 i ∈ A, f i X) = 𝔼 i ∈ A, read k b s (f i) := by
  simp only [Finset.expect_eq_sum_div_card,div_eq_inv_mul]
  rw [read_mul,read_sum k b s A f]

theorem contraction (b : Y) (s : Ks) (f h : fn) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ X, |f X - h X| ≤ r) : |read k b s f - read k b s h| ≤ r := by
  by_cases hz : ∃ p, s p = true
  · simp only [read,dite_eq_left hz,← SquaredBias.expectation_sub]
    rw [← expectation_const Noise r]
    unfold expectation
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
    rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    dsimp only
    rw [← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
      fun _ _ ↦ hf _)
  simpa only [read,dite_eq_right hz,sub_zero,abs_zero]

end

/-! ## Averaging signed expansions of the centered test -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "Sgn" => Bits (dimension k) → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "Mask" => PlantedMasks.Mask k
local notation "sets" => PositiveSet.sets k
local notation "Dct" J:arg => Affine.Body k → Bits (dimension k) → J → ViewObserver k
local notation "loc" a:arg s:arg A:arg b:arg =>
  b + (StoredParity.signal (native k) (publicSamples k) s + IntervalOrder.change k A (a s A))

variable {J : Type}

variable [Fintype J] [Nonempty J]
local notation "fn" => PlantedMasks.Mask k → ℝ

noncomputable def term (a : Sgn) (D : Dct J) (b : Y) (s : Ks) (A : Rows) (j : J) : fn :=
  let x := loc a s A b
  centered k (D x (FreshSphere.flip s A) j) x

/-- The coefficients can use the whole secret and the base. No single
shift has to reproduce the test on its own. -/
def Fits (Q : ℕ) (F : offer) (a : Sgn) (D : Dct J) (b : Y) (s : Ks) (r : ℝ) :=
  ∃ w : Rows → J → ℝ, (∀ A ∈ sets, (∑ j, |w A j|) ≤ Q) ∧
    ∀ X, |centered k F (b+sig s) X -
      𝔼 A ∈ sets, ∑ j, w A j * term k a D b s A j X| ≤ r

theorem weighted (a : Sgn) (D : Dct J) (b : Y) (s : Ks) (A : Rows)
    {Q : ℕ} (w : J → ℝ) (hw : (∑ j, |w j|) ≤ Q) :
    |read k b s (fun X ↦ ∑ j, w j * term k a D b s A j X)| ≤
      Q * peak k a D b s A := by
  rw [read_sum k b s _ (fun j X ↦ w j * term k a D b s A j X)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right hw (peak_nn k a D b s A)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [read_mul,abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  simp only [term,read_cell]
  exact le_peak k a D b s A j

theorem approximate {Q : ℕ} {F : offer} {a : Sgn} {D : Dct J} {b : Y} {s : Ks}
    {r : ℝ} (hr : 0 ≤ r) (h : Fits k Q F a D b s r) :
    |entry k F b s s| ≤ (Q:ℝ) * gain k a D b s + r := by
  obtain ⟨w,hw,hf⟩ := h
  let f (A : Rows) (X : Mask) := ∑ j, w A j * term k a D b s A j X
  have he := contraction k b s (centered k F (b+sig s)) (fun X ↦ 𝔼 A ∈ sets, f A X) hr hf
  rw [read_cell,read_mean k b s sets f] at he
  have hm : |𝔼 A ∈ sets, read k b s (f A)| ≤ Q * gain k a D b s := by
    rw [gain,Finset.mul_expect]
    exact (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun A hA ↦
      weighted k a D b s A (w A) (hw A hA))
  exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans he)).trans
    (add_le_add_left hm _)

end

/-! ## Reducing the full game to unmatched entries -/

section
variable {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "FitsAt" D:arg P:arg => (∀ᶠ i in atTop,
  Fintype.card (J i) ≤ (i+1)^amount i ∧ Cheap i P (D i))

theorem small (hl : regular) (P : Polynomial ℕ)
    (a : ∀ i, Bits (dimension i) → Finset (Fin (dimension i)) → Bits (dimension i))
    (D : ∀ i, Affine.Body i → Bits (dimension i) → J i → ViewObserver i)
    (hd : FitsAt D P) :
    negligible (fun i ↦ ENNReal.ofReal (𝔼 b, 𝔼 s, gain i (a i) (D i) b s)) := by
  obtain ⟨ε,he,hc⟩ := SparseSigns.uniform hl (NativeFixedBody.budget P)
  refine negligible_of_eventuallyLE ?_ (scaled size he)
  filter_upwards [FreeSet.ready,FreeSet.sparsity 4,hd] with i hi hs hj
  rw [size_eq]
  exact ENNReal.ofReal_le_ofReal (gain_bound i (hc i) hi hs hj.1 (a i) (D i) hj.2)

theorem comparison (hl : regular) (P U Q : Polynomial ℕ)
    (F : Observers) (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (a : ∀ i, Bits (dimension i) → Finset (Fin (dimension i)) → Bits (dimension i))
    (D : ∀ i, Affine.Body i → Bits (dimension i) → J i → ViewObserver i)
    (hd : FitsAt D U) :
    DigitSlice.Secure noise F ↔ negligible (fun i ↦
      ENNReal.ofReal (gap i (Q.eval i) (F i) (a i) (D i))) := by
  refine (ResponseQuantile.comparison hl P F hf).trans
    (ActiveSet.negligible_iff (scaled Q (small hl U a D hd)) ?_)
  exact Eventually.of_forall fun i ↦ discard i _ _ _ _

theorem secure (hl : regular) (P U Q : Polynomial ℕ)
    (F : Observers) (hf : ∀ᶠ i in atTop, OnMasks i (F i) (P.eval i))
    (a : ∀ i, Bits (dimension i) → Finset (Fin (dimension i)) → Bits (dimension i))
    (D : ∀ i, Affine.Body i → Bits (dimension i) → J i → ViewObserver i)
    (hd : FitsAt D U)
    (r : ∀ i, Affine.Body i → Bits (dimension i) → ℝ)
    (hr : ∀ᶠ i in atTop, ∀ b s, 0 ≤ r i b s)
    (h : ∀ᶠ i in atTop, ∀ b s, Fits i (Q.eval i) (F i) (a i) (D i) b s (r i b s))
    (hn : negligible (fun i ↦ ENNReal.ofReal (𝔼 b, 𝔼 s, r i b s))) :
    DigitSlice.Secure noise F := by
  refine (ResponseQuantile.comparison hl P F hf).mpr
    (negligible_of_eventuallyLE ?_ (negligible_ofReal_add (scaled Q (small hl U a D hd)) hn))
  filter_upwards [hr,h] with i hi hh
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.mul_expect,← Finset.expect_add_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun b _ ↦ ?_)
  rw [Finset.mul_expect,← Finset.expect_add_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  refine le_trans ?_ (approximate i (hi b s) (hh b s))
  unfold ResponseQuantile.rare
  split
  · exact le_rfl
  rw [abs_zero]
  exact abs_nonneg _

end

end FormalProof4FHE.LWE.GSWOneCircular.ShiftedMenus
