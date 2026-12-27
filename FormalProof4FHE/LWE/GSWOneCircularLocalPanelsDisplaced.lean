import FormalProof4FHE.LWE.GSWOneCircularDigitPanelBound

/-! # Retaining the internal products in the response -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LocalPanels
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

open DigitPanel (entry board)
open PanelBlock (prior outside mix cut allowance marked)
open RowChoices (charge charge_nn)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "RingK" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Draw" => Bits (dimension k) → HelperEntropy.Observation k
local notation "Sq" => Bits (dimension k) → Bits (dimension k) → ℝ
local notation "Rows" => Finset (Fin (dimension k))
local notation "Order" => Equiv.Perm (Fin (count k))
local notation "testLaw" => NativeHints.translated k

local notation "offer" => ViewObserver k

noncomputable def displaced (σ : Order) (c : Col) (U : Rows) : Draw := fun s ↦
  (-outside k σ c U (record k U s),prior k σ c U s)

theorem restored (D : offer) (σ : Order) (c : Col) (U : Rows) (s : Ks) (Z : Obs) (y : RingK) :
    rate k D c s (displaced k σ c U s + Z) y =
      price k D Z (fun t ↦ earlier k σ c t + Pi.single c y) s := by
  rw [RowColumn.rate,RowColumn.price,← PanelBlock.split_earlier k σ c U s,
    add_assoc (binaryEmbed s ᵥ* _),← PanelBlock.affine]
  refine congrArg (fun X ↦ score (testLaw s X) D) ?_
  apply Prod.ext <;> simp only [displaced,Prod.fst_add,Prod.snd_add]
  abel

noncomputable def matrix (D : offer) (σ : Order) (c : Col) (U : Rows)
    (l : ℕ) (X : Obs) (u : V) (w : Ks) : Sq :=
  fun s x ↦ entry k D c l (X + (0,prior k σ c U s)) u (mix U x w)

theorem local_eq (D : offer) (σ : Order) (c : Col) (U : Rows)
    (l : ℕ) (X : Obs) (u : V) (s x w : Ks) :
    board k D c l (displaced k σ c U) X u s (mix U x w) =
      matrix k D σ c U l (X + (-outside k σ c U (record k U s),0)) u w (cut U s) x := by
  simp only [DigitPanel.board,displaced,matrix,PanelBlock.same,add_assoc,
    Prod.mk_add_mk,add_zero,zero_add]

def reserve (d : ℕ) := Nat.clog 2 (N+1)*d + 2*k

def free (d : ℕ) (U : Rows) := U.card - reserve k d

theorem account (d : ℕ) (U : Rows) (hu : reserve k d ≤ U.card) :
    Fintype.card (Label k U) * 2^free k d U = 2^(N-reserve k d) := by
  have hn : U.card ≤ N := by simpa using U.card_le_univ
  simp only [Label,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Finset.card_compl,
    Fintype.card_fin,← pow_add,free]
  congr 1
  omega

theorem price_le (d : ℕ) (hc : reserve k d ≤ N) :
    2*k ≤ N ∧ (N+1)^d*2^(N-reserve k d) ≤ 2^(N-2*k) := by
  unfold reserve at hc
  refine ⟨by omega,?_⟩
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.le_pow_clog (by decide : 1 < 2) (N+1)) d)).trans ?_
  rw [reserve,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem low (d : ℕ) (D : offer) (σ : Order) (c : Col) (U : Rows)
    (hu : reserve k d ≤ U.card) (l : ℕ)
    (h : ∀ X u w, energy (matrix k D σ c U l X u w) ≤ (2:ℝ)^free k d U) :
    DigitPanel.Low k D c l (displaced k σ c U) (2^(N-reserve k d)) := by
  intro X u
  let B := fun (z₀ : Label k U) w ↦ matrix k D σ c U l (X + (-outside k σ c U z₀,0)) u w
  refine (PanelBlock.restrict (record k U) (fun _ ↦ U) (PanelBlock.label_inj k U)
    _ B (local_eq k D σ c U l X u)).trans ?_
  refine Finset.expect_le Finset.univ_nonempty fun w _ ↦ ?_
  refine le_trans (Finset.sum_le_sum fun a _ ↦ h (X + (-outside k σ c U a,0)) u w) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← account k d U hu,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat]

end

end FormalProof4FHE.LWE.GSWOneCircular.LocalPanels
