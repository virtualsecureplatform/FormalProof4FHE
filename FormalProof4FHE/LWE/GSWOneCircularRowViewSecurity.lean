import FormalProof4FHE.LWE.GSWOneCircularRowViewSplit

/-! # Security under an independent communication bound for each selected row -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RowView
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

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k

local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k
local notation "t" => Nat.nthRoot 16 k

local notation "Sq" => Bits (dimension k) → Bits (dimension k) → ℝ

local notation "Order" => Equiv.Perm (Fin (count k))

local notation "Rows" => Finset (Fin (dimension k))

def bits := N - Pivotal.cost k - 1

def Enough (D : offer) (R : (Y → Mask → ℝ) → Prop) :=
  ∃ P : Rows, RowChoices.number k ≤ P.card ∧ ∀ p ∈ P, Fits k D p R

def Interactive (D : offer) :=
  Enough k D (Random 1 (bits k))

def Ranked (D : offer) :=
  Enough k D (fun F ↦ (Matrix.of F).rank ≤ 2^bits k)

def Encoded (D : offer) :=
  Enough k D (fun F ↦ ∃ (e : Y → Bits (bits k)) (g : Bits (bits k) → Mask → ℝ),
    F = fun y A ↦ g (e y) A)

theorem encoded_rank {D : offer} (h : Encoded k D) : Ranked k D := by
  obtain ⟨P,hP,he⟩ := h
  refine ⟨P,hP,fun p hp X ↦ ?_⟩
  obtain ⟨F,⟨e,g,rfl⟩,hf⟩ := he p hp X
  refine ⟨fun y A ↦ g (e y) A,?_,hf⟩
  simpa [Bits,Fintype.card_fun] using encode_rank e g

theorem transport {R : (Y → Mask → ℝ) → Prop} {Q : (Sq) → Prop}
    (σ : Order) {D : offer} (h : Enough k D R)
    (hQ : ∀ F, R F → ∀ (u : Ks → Bool → Y) (v : Ks → Mask) (t' : Ks → Bool),
      Q (fun s x ↦ F (u s (t' x)) (v x))) : RowChoices.Local k D σ Q := by
  obtain ⟨P,hP,hr⟩ := h
  intro c i j b hc
  refine ⟨P,hP,?_⟩
  intro p hp l _ _ X
  obtain ⟨F,hF,he⟩ := split_view k σ p c l X ⟨i,j,b,hc⟩ (hr p hp)
  rw [he]
  exact hQ F hF _ _ (fun x ↦ x p)

theorem enough_bits : ∀ᶠ i in atTop, bits i + 1 = dimension i - Pivotal.cost i := by
  filter_upwards [Pivotal.full_rate 2,eventually_ge_atTop 1] with i hi hk
  unfold bits Pivotal.cost at *
  omega

theorem to_protocol {D : offer} (h : Interactive k D) (hb : bits k + 1 = N-Pivotal.cost k)
    (σ : Order) : RowChoices.Interactive k D σ := by
  unfold RowChoices.Interactive
  rw [← hb]
  exact transport k σ h fun _ hF ↦ send_random hF

theorem to_rank {D : offer} (h : Ranked k D) (hb : bits k + 1 = N-Pivotal.cost k)
    (σ : Order) : RowChoices.Ranked k D σ := by
  unfold RowChoices.Ranked Pivotal.budget
  rw [← hb]
  exact transport k σ h fun _ hF ↦ send_rank hF

end

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D

theorem interactive (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (h : ∀ᶠ i in atTop, Interactive i (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine RowChoices.interactive hl P D hD ?_
  filter_upwards [h,enough_bits] with i hi hb
  exact ⟨_,to_protocol i hi hb (Equiv.refl _)⟩

theorem by_rank (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (h : ∀ᶠ i in atTop, Ranked i (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine RowChoices.by_rank hl P D hD ?_
  filter_upwards [h,enough_bits] with i hi hb
  exact ⟨_,to_rank i hi hb (Equiv.refl _)⟩

theorem encoded (hl : Hard dimension) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (h : ∀ᶠ i in atTop, Encoded i (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) :=
  by_rank hl P D hD (h.mono fun i hi ↦ encoded_rank i hi)

end

end FormalProof4FHE.LWE.GSWOneCircular.RowView
