import FormalProof4FHE.LWE.GSWOneCircularEntrySwapErase

/-! # Isolating a response difference on one fixed secret pattern -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.EntrySwap
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open Extrapolate (score)
open NativeBias (uniform_average)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativePublic (run rowMask)
open NativeShift (shifted shifted_gates shift_ideal)
open NativeHints (observeBody)
open NativeMirror (MapPos MapCol top single shift_save)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeXor (Fits)
open GSWBinaryRandomization (Monomial monomialValue)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-! ## Exchanging the highest bit of any mask entry -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "Col" => Fin (count k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "Body" => Correction.Affine.Body k
local notation "Fee" => (1/2:ℝ)^k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

local notation "Pos" => Fin (dimension k)
local notation "readRaw" => unpack (native k) (publicSamples k) (n := N)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub

def applyMap (τ : Obs → Obs) (D : offer) : offer := fun X ↦ D (save (τ (readRaw X)))

theorem apply_save (τ : Obs → Obs) (D : offer) (X : Obs) :
    applyMap k τ D (save X) = D (save (τ X)) := by
  simp only [applyMap,unpack,readView_storeTranscript]

structure Exchange (i j : Pos) (c : Col) (τ : Obs → Obs) : Prop where
  bijective : Function.Bijective τ
  cost : ∀ {r} (D : offer), Mixture S D r → Mixture S (applyMap k τ D) r
  away : ∀ X v, v c = 0 → τ (X + addRow k j v) = τ X + addRow k j v
  send : ∀ X, τ (X + single k j c) = τ X + single k i c

variable {i j : Fin (dimension k)} {c : Fin (count k)}
variable {τ : HelperEntropy.Observation k → HelperEntropy.Observation k}

theorem ideal_map (h : Exchange k i j c τ) (D : offer) :
    score idealView (applyMap k τ D) = score idealView D := by
  rw [NativePublic.ideal_eq,NativePublic.ideal_eq]
  simp only [score,PartialSearch.event,liftObserver,apply_save,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (Equiv.ofBijective _ h.bijective) _ _ fun _ ↦ rfl

theorem commute (h : Exchange k i j c τ) (D : offer) (v : Body) :
    omitAt k j c v (applyMap k τ D) = applyMap k τ (omitAt k j c v D) := by
  funext X
  have hv : outside k c v c = 0 := by simp [outside]
  simp only [omitAt,NativeShift.shifted,applyMap,unpack,readView_storeTranscript,h.away _ _ hv]

theorem transfer (h : Exchange k i j c τ) (D : offer) :
    applyMap k τ (shifted k D (single k i c)) =
      shifted k (applyMap k τ D) (single k j c) := by
  funext X
  simp only [NativeShift.shifted,applyMap,unpack,readView_storeTranscript,h.send]

noncomputable def gap (τ : Obs → Obs) (D : offer) :=
  |score realView (applyMap k τ D) - score realView D|

noncomputable def part (j : Pos) (τ : Obs → Obs) (D : offer) :=
  |retained k j (applyMap k τ D) - retained k j D|

theorem estimate_le (j : Pos) (c : Col) (v : Body) (D : offer) :
    |estimate k j c v D - score realView (omitAt k j c v D)| ≤ Fee + Fee := by
  have h := sketch k j c 0 D
  have hz : addRow k j 0 = 0 := by
    refine Prod.ext ?_ rfl
    ext i a
    simp [addRow,rowMask]
  rw [hz,← NativeMirror.value,NativeMirror.value_zero] at h
  rw [estimate,show ∀ x y z : ℝ, x-y+z-x = z-y by intros; ring]
  exact (abs_sub_le _ (score idealView D) _).trans
    (add_le_add (sketch k j c v D) ((abs_sub_comm _ _).le.trans h))

theorem price (h : Exchange k i j c τ) (D : offer) :
    ∃ v, part k j τ D ≤ (Fee + Fee) + gap k τ (omitAt k j c v D) + (Fee + Fee) := by
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image Finset.univ
    (fun v ↦ |estimate k j c v (applyMap k τ D) - estimate k j c v D|)
    Finset.univ_nonempty
  have hh := uniform_average _ _ (fun x ↦ hv x (Finset.mem_univ _))
  rw [retained_eq,retained_eq,ideal_map k h,add_sub_add_right_eq_sub] at hh
  refine ⟨v,hh.trans ?_⟩
  rw [gap,← commute k h]
  let B := fun F ↦ score realView (omitAt k j c v F)
  rw [add_assoc]
  exact (abs_sub_le _ (B (applyMap k τ D)) _).trans
    (add_le_add (estimate_le k _ _ _ _) ((abs_sub_le _ (B D) _).trans
      (add_le_add le_rfl ((abs_sub_comm _ _).le.trans (estimate_le k _ _ _ _)))))

end

/-! ## Transport from an inactive mask to an active mask -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "Col" => Fin (count k)

local notation "Pos" => Fin (dimension k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)

def On (i j : Pos) (s : Ks) := s i = true ∧ s j = false

noncomputable def delta (s : Ks) (c : Col) (D : offer) :=
  observeBody k D s (Q s - top k c) - observeBody k D s (Q s)

noncomputable def pinned (i j : Pos) (c : Col) (D : offer) :=
  𝔼 s : Ks, if On k i j s then delta k s c D else 0

theorem inactive (j : Pos) (c : Col) (D : offer) :
    retained k j (shifted k D (single k j c)) = retained k j D := by
  change retained k j (shifted k D (addRow k j (top k c))) = _
  unfold retained
  apply Finset.expect_congr rfl
  intro s _
  cases hs : s j <;> simp [hit,hs]

theorem pin_eq (i j : Pos) (c : Col) (D : offer) :
    pinned k i j c D = retained k j (shifted k D (single k i c)) - retained k j D := by
  change _ = retained k j (shifted k D (addRow k i (top k c))) - _
  rw [pinned,retained,retained,← Finset.expect_sub_distrib]
  apply Finset.expect_congr rfl
  intro s _
  cases hx : s i <;> cases hj : s j <;> simp [On,delta,hit,hx,hj]

theorem pinned_le (i j : Pos) (c : Col) (τ : Obs → Obs)
    (h : Exchange k i j c τ) (D : offer) :
    |pinned k i j c D| ≤ part k j τ (shifted k D (single k i c)) + part k j τ D := by
  rw [pin_eq,part,part,transfer k h,inactive,abs_sub_comm (retained k j (applyMap k τ D))]
  exact abs_sub_le _ _ _

end

abbrev Maps := ∀ i, HelperEntropy.Observation i → HelperEntropy.Observation i

def Secure (τ : Maps) :=
  ∀ P (D : ∀ i, ViewObserver i), Small D P →
    negligible (fun i ↦ ENNReal.ofReal (gap i (τ i) (D i)))

def Good (c : MapCol) (i j : MapPos) (τ : Maps) :=
  ∀ l, Exchange l (i l) (j l) (c l) (τ l)

variable {c : MapCol} {i j : MapPos} {τ : Maps}
local notation "F" D:arg => (fun k ↦ applyMap k (τ k) (D k))

theorem from_random (hc : Pseudorandom) (h : Good c i j τ) :
    Secure τ := by
  intro P D hd
  have hu (E : ∀ k, ViewObserver k) (he : Small E P) :
      negligible (fun k ↦ ENNReal.ofReal
        |score (real (native k) (dimension k) (publicSamples k) (fresh k)) (E k) -
          score (GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)) (E k)|) :=
    hc P E he
  refine negligible_of_le ?_ (negligible_ofReal_add
    (hu (F D) (fun k ↦ (h k).cost _ (hd k))) (hu D hd))
  intro k
  apply ENNReal.ofReal_le_ofReal
  rw [gap,ideal_map k (h k),abs_sub_comm (score _ (D k)) (score (ideal _ _ _) _)]
  exact abs_sub_le _ _ _

theorem part_small (h : Good c i j τ) (hh : Secure τ)
    (P : Polynomial ℕ) (D : ∀ k, ViewObserver k) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal (part k (j k) (τ k) (D k))) := by
  choose v hv using fun k ↦ price k (h k) (D k)
  have he := DiscreteGaussianTail.half_pow_negligible
  have ht := negligible_ofReal_add he he
  have hc := hh (queryPoly P) (fun k ↦ omitAt k (j k) (c k) (v k) (D k))
    (fun k ↦ shifted_gates k P _ (hd k) _)
  exact negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal (hv k))
    (negligible_ofReal_add (negligible_ofReal_add ht hc) ht)

theorem pinned_small (h : Good c i j τ) (hh : Secure τ)
    (P : Polynomial ℕ) (D : ∀ k, ViewObserver k) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal |pinned k (i k) (j k) (c k) (D k)|) := by
  have ht := part_small h hh (queryPoly P)
    (fun k ↦ shifted k (D k) (single k (i k) (c k)))
    (fun k ↦ shifted_gates k P _ (hd k) _)
  exact negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal (pinned_le k _ _ _ _ (h k) (D k)))
    (negligible_ofReal_add ht (part_small h hh P D hd))

end FormalProof4FHE.LWE.GSWOneCircular.EntrySwap
