import FormalProof4FHE.LWE.GSWOneCircularFirstStableSecurity
import FormalProof4FHE.LWE.GSWOneCircularPanelBlockSecurity

/-! # Averaging higher mask digits to isolate the selected bits -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitPanel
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
open Pivotal (mass Active initial earlier origin budget)
open Pivotal (shifted)
open NativeSparse (Random Tree)
open RowColumn (rate change Flat)
open NativeHints (Label restore)

open DigitSlice (maskAt draw)
open RowColumn (branch compressed)
open BitPlane (table)

/-! ## Randomizing the upper column before taking a Walsh coefficient -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "RingK" => ZMod (modulus k)
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Draw" => Bits (dimension k) → HelperEntropy.Observation k
local notation "z" => (2:ZMod (modulus k))

variable (D : ViewObserver k) (c : Fin (count k)) (j : ℕ)

def upper (u : V) : Obs := (maskAt k c (z^(j+1) • u),0)

theorem shifted_row (s : Ks) (u : V) (v : RingK) :
    binaryEmbed s ᵥ* -(upper k c j u).1 + Pi.single c v =
      Pi.single c (v + z^(j+1) * (-(binaryEmbed s ⬝ᵥ u))) := by
  have he := DigitSlice.addAt_offset k s c (z^(j+1) • u) v
  simp only [NativeParity.offset,addAt,dotProduct_smul,smul_eq_mul] at he
  rw [vecMul_neg,add_comm,← sub_eq_add_neg,mul_neg,← sub_eq_add_neg]
  exact he

theorem rate_upper (s : Ks) (u : V) (Z : Obs) (v : RingK) :
    rate k D c s (Z + upper k c j u) v =
      rate k D c s Z (v + z^(j+1) * (-(binaryEmbed s ⬝ᵥ u))) := by
  have h := PanelBlock.affine k D s Z (-(upper k c j u).1) (Pi.single c v)
  rw [shifted_row,neg_neg] at h
  rw [RowColumn.rate,RowColumn.rate,add_comm Z]
  exact h

theorem layer_upper (s : Ks) (u : V) (Z : Obs) :
    layer k j (rate k D c s (Z + upper k c j u)) 0 =
      layer k j (rate k D c s Z) 0 := by
  have he (v : RingK) : avg k (j+1) (rate k D c s (Z + upper k c j u)) v =
      avg k (j+1) (rate k D c s Z) v := by
    let a := -(binaryEmbed s ⬝ᵥ u)
    rw [← DigitSlice.periodic k (j+1) (rate k D c s Z) v a]
    simp only [avg,rate_upper,a]
    exact Finset.expect_congr rfl fun _ _ ↦ by rw [add_right_comm]
  rw [DigitSlice.layer_half,DigitSlice.layer_half,he,he]

noncomputable def randomize (s : Ks) (Z : Obs) (x : Ks) (y : RingK) :=
  𝔼 u, branch k D c j s (Z + upper k c j u) x y

theorem exact_layer (s : Ks) (Z : Obs) :
    probe s (fun x ↦ layer k j (randomize k D c j s Z x) 0) =
      layer k j (rate k D c s Z) 0 := by
  have h (x : Ks) (a : ℕ) : avg k a (randomize k D c j s Z x) 0 =
      𝔼 u, avg k a (branch k D c j s (Z + upper k c j u) x) 0 := by
    simp only [avg,randomize]
    rw [Finset.expect_comm]
  let F (u : V) (x : Ks) := layer k j (branch k D c j s (Z + upper k c j u) x) 0
  have he (x : Ks) : layer k j (randomize k D c j s Z x) 0 = 𝔼 u, F u x := by
    simp only [layer,h,F,Finset.expect_sub_distrib]
  simp only [he,NativeDiagonal.probe,Finset.mul_expect]
  rw [Finset.expect_comm]
  refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const Finset.univ_nonempty _)
  exact fun u _ ↦ (RowColumn.exact_slice k D c j s (Z + upper k c j u)).trans
    (layer_upper k D c j s u Z)

theorem difference (Z : Draw) {ε : ℝ}
    (h : ∀ y, (𝔼 s, |probe s (fun x ↦ randomize k D c j s (Z s) x y)|) ≤ ε) :
    (𝔼 s, |layer k j (rate k D c s (Z s)) 0|) ≤ ε + ε := by
  let f := fun s ↦ randomize k D c j s (Z s)
  refine le_trans ?_ (add_le_add (RowColumn.avg_bound k (j+1) f h) (RowColumn.avg_bound k j f h))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [← exact_layer]
  simp only [layer,NativeDiagonal.probe_linear,f]
  exact abs_sub _ _

end

/-! ## Absorbing the carries of the column change under the average -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "RingK" => ZMod (modulus k)
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Draw" => Bits (dimension k) → HelperEntropy.Observation k
local notation "Sq" => Bits (dimension k) → Bits (dimension k) → ℝ
local notation "z" => (2:ZMod (modulus k))

variable (D : ViewObserver k) (c : Fin (count k)) (j : ℕ)

noncomputable def entry (X : Obs) (u : V) (x : Ks) :=
  test k D (table k c j X.1 u x,X.2)

noncomputable def board (Z : Draw) (X : Obs) (u : V) : Sq :=
  fun s x ↦ entry k D c j (X + Z s) u x

theorem change_mask (u : V) (x : Ks) :
    upper k c j u + change k c j x 0 =
      (maskAt k c (draw k j x u),0) := by
  apply Prod.ext
  · simp only [Prod.fst_add,upper,RowColumn.change,addAt,DigitSlice.draw]
    ext i l
    let a : V := z^(j+1) • u
    let b : V := z^j • binaryEmbed x
    change maskAt k c a i l + maskAt k c b i l = maskAt k c (b+a) i l
    simp only [maskAt,Pi.add_apply,Pi.single_add]
    rw [add_comm]
  simp only [Prod.snd_add,upper,RowColumn.change,addAt,Pi.single_zero,add_zero]

theorem point (Z : Draw) (X : Obs) (s x : Ks) :
    (𝔼 u, panel k D c j (fun t ↦ Z t + upper k c j u) X s x) =
      𝔼 u, board k D c j Z X u s x := by
  let a := fun i ↦ (X + Z s).1 i c
  refine Fintype.expect_equiv (Equiv.addRight (BitPlane.carry k j a x)) _ _ fun u ↦ ?_
  simp only [Equiv.coe_addRight,board,entry,BitPlane.table,a,BitPlane.shift]
  rw [RowColumn.panel,← add_assoc X (Z s),add_assoc,change_mask]
  exact congrArg (test k D) (Prod.ext rfl (add_zero _))

theorem probe_mean (s : Ks) (f : V → Ks → ℝ) :
    probe s (fun x ↦ 𝔼 u, f u x) = 𝔼 u, probe s (f u) := by
  simp only [NativeDiagonal.probe,Finset.mul_expect]
  rw [Finset.expect_comm]

theorem equivalent (Z : Draw) (X : Obs) (s : Ks) :
    (𝔼 u, probe s (panel k D c j (fun t ↦ Z t + upper k c j u) X s)) =
      𝔼 u, probe s (board k D c j Z X u s) := by
  rw [← probe_mean k s (fun u ↦ panel k D c j (fun t ↦ Z t + upper k c j u) X s),
    ← probe_mean k s (fun u ↦ board k D c j Z X u s)]
  exact congrArg (probe s) (funext fun x ↦ point k D c j Z X s x)

noncomputable def model (d : ℕ) (s : Ks) (Z : Obs) (x : Ks) (y : RingK) :=
  𝔼 u, compressed k d D c j s (Z + upper k c j u) x y

theorem recover (d : ℕ) (s : Ks) (Z : Draw) (y : RingK) :
    probe s (fun x ↦ model k D c j d s (Z s) x y) =
      expectation (BinaryAux.draw k d)
        (fun f ↦ 𝔼 u, probe s (board k D c j Z (f s + (0,Pi.single c y)) u s)) := by
  unfold model
  rw [probe_mean k s (fun u x ↦ compressed k d D c j s (Z s + upper k c j u) x y)]
  simp_rw [← equivalent k D c j Z _ s]
  have he (u : V) := RowColumn.model k d D c j s (fun t ↦ Z t + upper k c j u) y
  simp only [he,expectation,Finset.expect_sum_comm,← Finset.mul_expect]

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitPanel
