import FormalProof4FHE.LWE.GSWOneCircularRowSwapMove
import FormalProof4FHE.LWE.GSWOneCircularPrecisionGatesDegree

/-! # Completing the transcript with a linear number of order bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowSwap
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open WordSwap (Apart side opposite)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "Pool" => Fin l × Bool ↪ Fin (dimension k)
local notation "Body" => Correction.Affine.Body k

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

/-- Use a fixed total order of row vectors only to record one bit
per pair for exact decoding. -/
noncomputable def number (v : Body) := ((Fintype.equivFin (Affine.Body k)) v).val

theorem number_injective : Function.Injective (number k) :=
  fun _ _ h ↦ (Fintype.equivFin (Affine.Body k)).injective (Fin.ext h)

noncomputable def entries (P : Pool) (X : Obs) (i : Fin l) (t : Bool) :=
  number k (row k X (P (i,t)))

noncomputable def release (P : Pool) (X : Obs) :=
  (exterior k P X,X.2,fun i ↦ WordSwap.values (entries k P X i false) (entries k P X i true))

noncomputable def tags (P : Pool) (X : Obs) : Bits l :=
  fun i ↦ decide (entries k P X i false < entries k P X i true)

theorem release_eq (P : Pool) (X Y : Obs) (m : Bits l) (h : Moves k P m X Y) :
    release k P X = release k P Y := by
  refine Prod.ext h.1 (Prod.ext h.2.1 ?_)
  funext i
  simp only [release,entries,h.2.2]
  cases m i <;> simp only [Bool.xor_false,Bool.false_xor,Bool.true_xor,Bool.not_true]
  exact WordSwap.flip _ _

theorem complete (P : Pool) (X Y : Obs) (hr : release k P X = release k P Y)
    (ht : tags k P X = tags k P Y) : X = Y := by
  obtain ⟨he,hb,hv⟩ := Prod.mk.inj hr |>.imp_right Prod.mk.inj
  refine Prod.ext ?_ hb
  apply Matrix.ext
  intro i j
  by_cases h : Control k j ∧ (∃ z, P z = i)
  · obtain ⟨hj,⟨⟨a,b⟩,rfl⟩⟩ := h
    have ha := WordSwap.ordered_values (congrFun hv a) (congrFun ht a)
    have hw : row k X (P (a,b)) = row k Y (P (a,b)) := by
      apply number_injective
      cases b
      · exact ha.1
      exact ha.2
    simpa only [row,ite_eq_left hj] using congrFun hw j
  simpa only [exterior,ite_eq_right h] using congrArg (fun Z ↦ Z.1 i j) he

theorem coded (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J : Polynomial ℕ) (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : ∀ᶠ i in atTop, ∃ (l : ℕ) (L : Fin l × Bool ↪ Fin (dimension i)),
      pairs i d ≤ l ∧ Codes i (J.eval i) L (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  refine original d hd hl P J D he ?_
  filter_upwards [hc] with i hi
  obtain ⟨l,L,hL,h⟩ := hi
  exact ⟨l,L,hL,fun a p ↦ local_of_codes i L a p (D i) h⟩

def Factors (d : ℕ → ℕ) (D : offer) :=
  ∃ (l : ℕ) (L : Fin l × Bool ↪ Fin N), pairs k d ≤ l ∧
    ∀ X Y, release k L X = release k L Y → accept (rawTest D) X = accept (rawTest D) Y

theorem unordered (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : ∀ᶠ i in atTop, Factors i d (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  refine coded d hd hl P 1 D he ?_
  filter_upwards [hc] with i hi
  obtain ⟨l,L,hL,h⟩ := hi
  refine ⟨l,L,hL,?_⟩
  rw [Polynomial.eval_one]
  exact fun _ ↦ ⟨fun _ ↦ 0,fun _ _ _ X Y _ hm ↦ h X Y (release_eq i L X Y _ hm)⟩

/-- There are enough rows even at the native binary LWE dimension. -/
theorem available (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) :
    ∀ᶠ i in atTop, Nonempty (Fin (pairs i d) × Bool ↪ Fin (dimension i)) := by
  filter_upwards [smaller,eventually_ge_atTop 22] with i hs hi
  have hq := PrecisionGates.at_root i (by omega)
  have hx : d (atRoot i) ≤ 162*(i+1)^3 := by
    refine (hd _).trans ?_
    rw [dim_formula]
    calc
      _ = 2*((atRoot i+1)^2)^2*(atRoot i+1) := by ring
      _ ≤ 2*(9*(i+1))^2*(i+1) := by gcongr
      _ = _ := by ring
  have hm : pairs i d ≤ (i+1)^5 := by
    calc
      _ ≤ 489*(i+1)^3 := by
        have hi' := Nat.le_self_pow (show (3:ℕ) ≠ 0 by decide) (i+1)
        unfold pairs
        omega
      _ ≤ (i+1)^2*(i+1)^3 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_fin,dim_formula,mul_comm]
  exact Nat.mul_le_mul_left _ hm

open PrecisionGates (twoWidths twoWidths_fits)

theorem linear (hk : 625 ≤ k) : pairs k twoWidths ≤ 30*k := by
  have hs : 25 ≤ Nat.sqrt k := Nat.le_sqrt.mpr hk
  have hq := Nat.le_sqrt.mp (le_refl (Nat.sqrt k))
  unfold pairs twoWidths atRoot
  nlinarith [Nat.mul_le_mul_right (Nat.sqrt k) hs]

/-- One order bit per pair suffices to recover the original batch.
The remaining release has negligible real versus zero advantage. -/
theorem projected (hl : Hard twoWidths) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : ∀ᶠ i in atTop, ∃ L : Fin (30*i) × Bool ↪ Fin (dimension i),
      ∀ X Y, release i L X = release i L Y →
        accept (liftObserver (native i) (dimension i) (publicSamples i) (D i)) X =
        accept (liftObserver (native i) (dimension i) (publicSamples i) (D i)) Y) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply unordered twoWidths twoWidths_fits hl P D he
  filter_upwards [hc,eventually_ge_atTop 625] with i hi hk
  obtain ⟨L,h⟩ := hi
  exact ⟨_,L,linear i hk,h⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.RowSwap
