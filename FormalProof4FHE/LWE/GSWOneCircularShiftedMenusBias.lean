import FormalProof4FHE.LWE.GSWOneCircularPanelVerticesSecurity

/-! # Conditional bias of a menu at a shifted display -/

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
open NativeTag (OnMasks)
open NativeFixedBody (test)
open ResponseQuantile (cell)
open SparseSigns (high Bound)

/-! ## Mask tests at a fixed displayed response -/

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
local notation "Rows" => Finset (Fin (dimension k))
local notation "I" => Fin (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "Sgn" => Bits (dimension k) → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "L" => span k
local notation "sets" => PositiveSet.sets k
local notation "Dct" J:arg => Affine.Body k → Bits (dimension k) → J → ViewObserver k
local notation "cap" P:arg => Polynomial.eval k (NativeFixedBody.budget P)
local notation "shiftAt" a:arg s:arg A:arg => IntervalOrder.change k A (a s A)

theorem relocate (p : I) (F : offer) (s : Ks) (v x : Y) :
    residue k µ p F s 0 (x-v) x = residue k µ p F s v x x := by
  simp only [IntervalDepth.residue_eq]
  apply congrArg (expectation _)
  funext e
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  rw [show x - v - (binaryEmbed s ᵥ* A + 0 + e) =
    x - (binaryEmbed s ᵥ* A + v + e) by abel]

variable {J : Type}

/-- Only the mask computation at the chosen display is charged. -/
def Cheap (P : Polynomial ℕ) (D : Dct J) :=
  ∀ x t j, ∃ (F : offer) (u : Y), Mixture wire F (P.eval k) ∧
    centered k (D x t j) x = centered k F u

theorem of_onMasks (P : Polynomial ℕ) (F : offer) (hf : OnMasks k F (P.eval k)) :
    Cheap k P (J := J) (fun _ _ _ ↦ F) :=
  fun x _ _ ↦ hf x

variable [Fintype J] [Nonempty ↥(PositiveSet.sets k)] {P : Polynomial ℕ} {ε : ℝ}

theorem pivot (hc : Bound k (cap P) ε) (hk : FreeSet.Ready k)
    (hs : 4*m ≤ L) (hj : Fintype.card J ≤ K^m)
    (a : Sgn) (D : Dct J) (hd : Cheap k P D) (p : I) (x : Y) (tag : Ks → Rows → J) :
    (𝔼 A : ↥sets, 𝔼 s, |residue k µ p (D x (FreshSphere.flip s A.val) (tag s A.val)) s
      (sig s + shiftAt a s A.val) x x|) ≤ ε := by
  choose F u hf he using hd x
  have hu := hc (SparseSigns.budget k hk hs hj) a tag (fun _ _ ↦ 0)
    (fun t j ↦ test k p x (u t j) (F t j))
    (fun t j ↦ NativeFixedBody.gates k P _ (hf t j) p x (u t j))
  refine le_trans (le_of_eq ?_) hu
  refine Finset.expect_congr rfl fun A _ ↦ Finset.expect_congr rfl fun s _ ↦ ?_
  rw [high,add_zero,NativeFixedBody.ideal_eq]
  exact congrArg abs (IntervalDepth.change_test k µ p _ _ _ _ _ _ _ (he _ _))

theorem point (hc : Bound k (cap P) ε) (hk : FreeSet.Ready k)
    (hs : 4*m ≤ L) (hj : Fintype.card J ≤ K^m)
    (a : Sgn) (D : Dct J) (hd : Cheap k P D) (x : Y) (tag : Ks → Rows → J) :
    (𝔼 A : ↥sets, 𝔼 s, |cell k (D x (FreshSphere.flip s A.val) (tag s A.val))
      (x - (sig s + shiftAt a s A.val)) s x 0|) ≤ N * ε := by
  let cost (p : I) (A : ↥sets) (s : Ks) := |residue k µ p
    (D x (FreshSphere.flip s A.val) (tag s A.val)) s (sig s + shiftAt a s A.val) x x|
  have hh (p : I) (_ : p ∈ Finset.univ) : (𝔼 A, 𝔼 s, cost p A s) ≤ ε :=
    pivot k hc hk hs hj a D hd p x tag
  have H := Finset.sum_le_sum hh
  rw [← Finset.expect_sum_comm,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at H
  refine le_trans (Finset.expect_le_expect fun A _ ↦ ?_) H
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  have hz (p : I) (_ : p ∈ Finset.univ) : 0 ≤ cost p A s := abs_nonneg _
  unfold cell
  split
  · rename_i h
    have ho : offset s (0 : Obs) = (0 : Y) := by simp [offset]
    rw [ho,relocate]
    exact Finset.single_le_sum hz (Finset.mem_univ h.choose)
  rw [abs_zero]
  exact Finset.sum_nonneg hz

end

/-! ## Choosing a mask test after the response shift -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "m" => amount k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "Sgn" => Bits (dimension k) → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "L" => span k
local notation "sets" => PositiveSet.sets k
local notation "Dct" J:arg => Affine.Body k → Bits (dimension k) → J → ViewObserver k
local notation "cap" P:arg => Polynomial.eval k (NativeFixedBody.budget P)
local notation "shiftAt" a:arg s:arg A:arg => IntervalOrder.change k A (a s A)
local notation "loc" a:arg s:arg A:arg b:arg =>
  b + (StoredParity.signal (native k) (publicSamples k) s + IntervalOrder.change k A (a s A))

variable {J : Type}
local notation "Choose" => Affine.Body k → Bits (dimension k) → Finset (Fin (dimension k)) → J

/-- Inspect display x at the shifted law but use the original base b to
condition the masks. -/
noncomputable def visit (a : Sgn) (D : Dct J) (b : Y) (s : Ks) (A : Rows) (j : J) :=
  let x := loc a s A b
  cell k (D x (FreshSphere.flip s A) j) b s x 0

variable [Fintype J] [Nonempty ↥(PositiveSet.sets k)] {P : Polynomial ℕ} {ε : ℝ}

theorem mean (hc : Bound k (cap P) ε) (hk : FreeSet.Ready k)
    (hs : 4*m ≤ L) (hj : Fintype.card J ≤ K^m)
    (a : Sgn) (D : Dct J) (hd : Cheap k P D) (tag : Choose) :
    (𝔼 b, 𝔼 s, 𝔼 A ∈ sets, |visit k a D b s A (tag b s A)|) ≤ N * ε := by
  let v (s : Ks) (A : Rows) := sig s + shiftAt a s A
  have h (x : Y) (_ : x ∈ Finset.univ) := point k hc hk hs hj a D hd x
    (fun s A ↦ tag (x - v s A) s A)
  refine le_trans (le_of_eq ?_) (Finset.expect_le Finset.univ_nonempty h)
  rw [Finset.expect_comm]
  conv_rhs =>
    rw [Finset.expect_comm]
    enter [2,A]
    rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [Finset.expect_comm, ActiveSet.subtype_mean]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  refine Fintype.expect_equiv (Equiv.addRight (v s A.val)) _ _ fun b ↦ ?_
  simp only [visit,v,Equiv.coe_addRight,add_sub_cancel_right]

end

/-! ## Bounding the maximum conditional bias over a menu -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Ks" => Bits (dimension k)
local notation "Sgn" => Bits (dimension k) → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "L" => span k
local notation "sets" => PositiveSet.sets k
local notation "Dct" J:arg => Affine.Body k → Bits (dimension k) → J → ViewObserver k
local notation "cap" P:arg => Polynomial.eval k (NativeFixedBody.budget P)

variable {J : Type}

variable [Fintype J] [Nonempty J]
local notation "Diag" F:arg b:arg s:arg => ResponseQuantile.rare k F b s

noncomputable def peak (a : Sgn) (D : Dct J) (b : Y) (s : Ks) (A : Rows) :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |visit k a D b s A j|)

theorem le_peak (a : Sgn) (D : Dct J) (b : Y) (s : Ks) (A : Rows) (j : J) :
    |visit k a D b s A j| ≤ peak k a D b s A :=
  Finset.le_sup' (fun i ↦ |visit k a D b s A i|) (Finset.mem_univ j)

theorem peak_nn (a : Sgn) (D : Dct J) (b : Y) (s : Ks) (A : Rows) :
    0 ≤ peak k a D b s A :=
  (abs_nonneg _).trans (le_peak k a D b s A (Classical.arbitrary J))

noncomputable def gain (a : Sgn) (D : Dct J) (b : Y) (s : Ks) :=
  𝔼 A ∈ sets, peak k a D b s A

theorem gain_nn (a : Sgn) (D : Dct J) (b : Y) (s : Ks) :
    0 ≤ gain k a D b s := Finset.expect_nonneg fun A _ ↦ peak_nn k a D b s A

theorem gain_bound {P : Polynomial ℕ} {ε : ℝ} (hc : Bound k (cap P) ε)
    (hk : FreeSet.Ready k) (hs : 4*m ≤ L) (hj : Fintype.card J ≤ K^m)
    (a : Sgn) (D : Dct J) (hd : Cheap k P D) :
    (𝔼 b, 𝔼 s, gain k a D b s) ≤ N * ε := by
  have : Nonempty sets := IntervalOrder.nonempty k (PositiveSet.plenty k hk)
  choose j _ hj' using fun (b : Y) (s : Ks) (A : Rows) ↦
    Finset.exists_max_image Finset.univ (fun i ↦ |visit k a D b s A i|)
      Finset.univ_nonempty
  refine le_trans ?_ (mean k hc hk hs hj a D hd j)
  refine Finset.expect_le_expect fun b _ ↦ Finset.expect_le_expect fun s _ ↦ ?_
  refine Finset.expect_le_expect fun A _ ↦ ?_
  exact Finset.sup'_le _ _ (hj' b s A)

noncomputable def unmatched (Q : ℕ) (F : offer) (a : Sgn) (D : Dct J) (b : Y) (s : Ks) :=
  if Q * gain k a D b s < |Diag F b s| then Diag F b s else 0

noncomputable def gap (Q : ℕ) (F : offer) (a : Sgn) (D : Dct J) :=
  |𝔼 b, 𝔼 s, unmatched k Q F a D b s|

theorem discard (Q : ℕ) (F : offer) (a : Sgn) (D : Dct J) :
    |ResponseQuantile.gap k F - gap k Q F a D| ≤ (Q:ℝ) * 𝔼 b, 𝔼 s, gain k a D b s := by
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← Finset.expect_sub_distrib,Finset.mul_expect]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun b _ ↦ ?_)
  rw [← Finset.expect_sub_distrib,Finset.mul_expect]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  unfold unmatched
  split
  · rw [sub_self,abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (gain_nn k a D b s)
  rw [sub_zero]
  exact le_of_not_gt (by assumption)

end

end FormalProof4FHE.LWE.GSWOneCircular.ShiftedMenus
