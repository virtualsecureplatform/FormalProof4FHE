import FormalProof4FHE.LWE.GSWOneCircularPanelBlockDigits

/-! # Fresh GSW security with a separate coordinate block at each digit -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PanelBlock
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

open Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem negligible_fee {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal ((count i:ℝ) * fee i (ε i))) := by
  have ha := scaled ((Polynomial.X+1)^2) (RowChoices.negligible_charge he)
  refine negligible_of_le ?_ (negligible_ofReal_add ha ha)
  intro i
  rw [fee,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_add,mul_left_comm (count i:ℝ)]
  exact le_rfl

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (h : ∀ᶠ i in atTop, ∃ σ, Allows i (D i) σ) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  have ht : ∀ᶠ i in atTop, NativeHints.reserve i ≤
      (Finset.univ : Finset (Fin (dimension i))).card :=
    RelativeMask.all.mono fun i hi ↦ RelativeMask.reserve_le i _ hi
  rw [NativeHints.iff_internal hl P D hD (fun _ ↦ Finset.univ) ht]
  obtain ⟨ε,he,ha⟩ := BinaryAux.transfer dimension (fun _ ↦ le_rfl) hl P
  refine negligible_of_eventuallyLE ?_ (negligible_fee he)
  filter_upwards [ha,h,Pivotal.full_rate 1] with i hi hb hc
  obtain ⟨σ,hs⟩ := hb
  rw [one_mul] at hc
  exact ENNReal.ofReal_le_ofReal (finite i (D i) σ (hi _ (hD i)) hs hc)

end

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k

local notation "Order" => Equiv.Perm (Fin (count k))

def Ranked (D : offer) (σ : Order) :=
  Local k D σ (fun a F ↦ (Matrix.of F).rank ≤ 2^a)

def Interactive (D : offer) (σ : Order) :=
  Local k D σ (Random 1)

theorem rank (D : offer) (σ : Order) (h : Ranked k D σ) : Allows k D σ := by
  intro c i j b ha l hl hw
  obtain ⟨P,hP,hp⟩ := h c i j b ha l hl hw
  refine ⟨P,hP,fun p ht ↦ ?_⟩
  obtain ⟨U,hu,hF⟩ := hp p ht
  refine ⟨U,hu,fun X w ↦ ?_⟩
  have hb (s x : Ks) : |board k D σ c p U l X w s x| ≤ 1 :=
    RowColumn.unit k D c l (row k p (prior k σ c U)) X s (mix U x w)
  refine (NativeDiagonal.energy_rank _ hb).trans ?_
  exact_mod_cast hF X w

theorem random (D : offer) (σ : Order) (h : Interactive k D σ) : Allows k D σ := by
  intro c i j b ha l hl hw
  obtain ⟨P,hP,hp⟩ := h c i j b ha l hl hw
  refine ⟨P,hP,fun p ht ↦ ?_⟩
  obtain ⟨U,hu,hF⟩ := hp p ht
  exact ⟨U,hu,fun X w ↦ NativeDiagonal.random_energy (hF X w)⟩

end

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem by_rank (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (h : ∀ᶠ i in atTop, ∃ σ, Ranked i (D i) σ) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine original hl P D hD ?_
  filter_upwards [h] with i hi
  obtain ⟨σ,hσ⟩ := hi
  exact ⟨σ,rank i _ σ hσ⟩

theorem interactive (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (h : ∀ᶠ i in atTop, ∃ σ, Interactive i (D i) σ) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine original hl P D hD ?_
  filter_upwards [h] with i hi
  obtain ⟨σ,hσ⟩ := hi
  exact ⟨σ,random i _ σ hσ⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PanelBlock
