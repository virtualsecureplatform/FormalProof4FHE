import FormalProof4FHE.LWE.GSWOneCircularActiveSetSecurity
import FormalProof4FHE.LWE.GSWOneCircularIntervalBitsSecurity

/-! # Products in the top gadget levels of a random set of active positions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ActiveProducts
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open NativeParity (offset)
open NativePatch (patch patch_offset mask_slot public_slot body_slot)
open NativeHints (address_pair address_body address_public)
open ActiveSet (remove sample gap Full)
open IntervalDepth (observe)
open OuterLWE (value)
open IntervalCover (noise)
open FreeSet (aux amount)
open DigitSlice (Observers)
open IntervalBits (high low Live loss)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Keeping the low levels of every selected product -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "q" => modulus k
local notation "I" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "signal" => StoredParity.signal (native k) (publicSamples k)
local notation "µ" => noise k

local notation "w" => width (FreeSet.index k)
local notation "allOne" => (fun _ : Fin (dimension k) ↦ true)
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))

noncomputable def correction (A : Rows) : Y := high k A w allOne

theorem split (A : Rows) : remove k A = offset allOne (patch k A (binaryEmbed allOne)) := by
  funext c
  refine NativePad.columns k (P := fun c ↦ remove k A c =
    offset allOne (patch k A (binaryEmbed allOne)) c) ?_ ?_ c
  · intro i
    simp [ActiveSet.public_row,patch_offset,public_slot]
  intro i r l
  cases r using Fin.cases with
  | zero =>
    erw [ActiveSet.direct,patch_offset,body_slot]
    simp
  | succ j =>
    rw [ActiveSet.pair,IntervalBits.at_product]
    simp only [Live,and_true]
    simp only [and_comm,and_left_comm]

theorem pair (A : Rows) (i j : I) (l : Level) :
    correction k A (levelRow k (i,j.succ) l) =
      if (i ∈ A ∧ j ∈ A ∧ i ≠ j) ∧ W-w ≤ l.val then -((2:ZMod q)^l.val) else 0 := by
  simp [correction,high,address_pair,Live]

theorem erase (F : offer) (s : Ks) (A : Rows) :
    |value k µ F s (0,signal s - correction k A) -
      value k µ F s (0,signal s - remove k A)| ≤ loss k w := by
  have h : signal s - correction k A = signal s - remove k A + low k A w allOne := by
    rw [low,← split,correction]
    abel
  rw [h]
  have he (v : Y) : |observe k µ F s (v + low k A w allOne) -
      observe k µ F s v| ≤ loss k w := by
    rw [IntervalBits.formula,IntervalBits.formula]
    apply PlantedMasks.uniform_bound
    intro X
    unfold IntervalBits.trial
    rw [← add_assoc (binaryEmbed s ᵥ* X)]
    exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
      (Affine.Lossy.flood _ _ _ _ _ (IntervalBits.low_bound k A w allOne)
        (fun b ↦ F (storeTranscript g (n := N) (p := pub) (X,b))))
  exact he _

theorem distance (F : offer) :
    |score (sample k (correction k)) F - score (sample k (remove k)) F| ≤ loss k w := by
  rw [ActiveSet.sample_score,ActiveSet.sample_score]
  exact NativeBias.uniform_average _ _ fun s ↦
    NativeBias.iid_average _ _ _ fun A _ ↦ erase k F s A

end

/-! ## How many product columns have to change -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "q" => modulus k
local notation "I" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "Col" => Fin (count k)

local notation "m" => FreeSet.amount k

local notation "w" => width (FreeSet.index k)

noncomputable def affected (A : Rows) : Finset (Fin (count k)) :=
  Finset.univ.filter fun c ↦ correction k A c ≠ 0

theorem covers (A : Rows) (c : Col) (h : c ∈ affected k A) :
    ∃ (i j : I) (l : Fin W), i ∈ A ∧ j ∈ A ∧ i ≠ j ∧ W-w ≤ l.val ∧
      c = levelRow k (i,j.succ) l ∧ correction k A c = -((2:ZMod q)^l.val) := by
  have hv := (Finset.mem_filter.mp h).2
  revert hv
  refine NativePad.columns k (P := fun c ↦ correction k A c ≠ 0 →
    ∃ (i j : I) (l : Fin W), i ∈ A ∧ j ∈ A ∧ i ≠ j ∧ W-w ≤ l.val ∧
      c = levelRow k (i,j.succ) l ∧ correction k A c = -((2:ZMod q)^l.val)) ?_ ?_ c
  · intro j
    simp [correction,high,address_public]
  intro i r l
  cases r using Fin.cases with
  | zero => simp [correction,high,address_body]
  | succ j =>
    rw [pair]
    split
    next he =>
      obtain ⟨⟨hi,hj,hn⟩,hl⟩ := he
      exact fun _ ↦ ⟨i,j,l,hi,hj,hn,hl,rfl,rfl⟩
    simp

theorem size (A : Rows) : (affected k A).card ≤ A.card^2*w := by
  let B := (A ×ˢ A) ×ˢ IntervalBits.top k w
  let f := fun z : (Fin N × Fin N) × Fin W ↦ levelRow k (z.1.1,z.1.2.succ) z.2
  have hh : affected k A ⊆ B.image f := by
    intro c hc
    obtain ⟨i,j,l,hi,hj,_,hl,rfl,_⟩ := covers k A c hc
    exact Finset.mem_image.mpr ⟨((i,j),l),by simp [B,hi,hj,IntervalBits.top]; omega,rfl⟩
  refine (Finset.card_le_card hh).trans (Finset.card_image_le.trans ?_)
  unfold B
  rw [Finset.card_product,Finset.card_product,pow_two]
  exact Nat.mul_le_mul_left _ (IntervalBits.top_card k w)

theorem bound (s : Ks) {A : Rows} (ha : A ∈ support (ActiveSet.choose k s)) :
    (affected k A).card ≤ m^2*w := by
  refine (size k A).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ?_ _))
  rcases ActiveSet.belongs k s ha with rfl|hh
  · simp
  exact (Finset.mem_powersetCard.mp hh).2.le

end

end FormalProof4FHE.LWE.GSWOneCircular.ActiveProducts
