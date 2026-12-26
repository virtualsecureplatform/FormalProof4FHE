import FormalProof4FHE.LWE.GSWOneCircularSecretCubePairs

/-! # Averaging over the order of groups within control masks -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SecretCube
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
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

/-! ## Independent grouped switches with the public columns kept fixed -/

section

variable (k : ℕ) {u l : ℕ}
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "q" => modulus k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "Body" => Correction.Affine.Body k
local notation "Tickets" => Bits u
local notation "Test" => HelperEntropy.Observation k → ProbComp Bool

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

local notation "fair" => ($ᵗ (HelperEntropy.Observation k))
variable {r b : ℕ} {δ : ℝ}

open RowSwap (active two_stages mix_same mix_zero)
local notation "blockTest" D:arg y:arg => combined k (active k) D y

variable (L : Fin u × Fin l × Bool ↪ Fin (dimension k))
/-- Reorder the mask rows in the control columns only. -/
noncomputable def act (x : Tickets) (X : Obs) : Obs :=
  (fun i j ↦ if Control k j then X.1 (move L x i) j else X.1 i j,X.2)

theorem act_mul (x y : Tickets) (X : Obs) :
    act k L x (act k L y X) = act k L (Parity.combine x y) X := by
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) rfl
  by_cases hj : Control k j <;> simp [act,hj,move_mul,
    show Parity.combine y x = Parity.combine x y by funext a; simp [Parity.combine,Bool.xor_comm]]

theorem act_zero (X : Obs) : act k L (fun _ ↦ false) X = X := by
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) rfl
  simp [act,move_zero]

theorem undo (x : Tickets) (X : Obs) : act k L x (act k L x X) = X := by
  rw [act_mul,show Parity.combine x x = (fun _ ↦ false) by funext i; simp [Parity.combine],
    act_zero]

theorem selected (x : Tickets) (X Y : Obs) :
    Affine.Digits.Splice.select k (active k) (reorder L x X) Y =
      act k L x (Affine.Digits.Splice.select k (active k) X Y) := by
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) rfl
  by_cases hj : Control k j
  · simp [act,Affine.Digits.Splice.select,active,hj]
    rfl
  simp [act,Affine.Digits.Splice.select,active,hj]

theorem together (x : Tickets) (D : offer) (Y : O) (X : Obs) :
    accept (rawTest (blockTest D Y)) (reorder L x X) =
      accept (rawTest D) (act k L x (Affine.Digits.Splice.select k (active k) X (unpack g pub Y))) := by
  simp only [NativeParity.accept,liftObserver,combined,NativeAux.combine,unpack,
    readView_storeTranscript,selected]

noncomputable def study (x : Tickets) (D : offer) : Test :=
  fun X ↦ (rawTest D) (act k L x X)

end

section

variable {n m u q w : ℕ}
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Body" => Fin m → ZMod q
local notation "Test" => BatchTranscript (ZMod q) n m → ProbComp Bool
local notation "Tickets" => Bits u
variable {l : ℕ}
variable (P : Fin u × Fin l × Bool ↪ Fin n)

theorem pull_mean [NeZero q] (χ : ProbComp Q) (s : K) (v : Body)
    (F : Test) (c : ℝ) (C : Chart n m u q) (hk : C.key = rotated P s)
    (hv : C.shift = fun _ ↦ v) :
    (𝔼 x : Tickets, |run χ s (0,v) (F ∘ reorder P x) - c|) =
      𝔼 x, |run χ (C.key x) (0,C.shift x) F - c| := by
  rw [hk,hv]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  exact congrArg (fun t ↦ |t-c|) (fixed P χ s x v (F ∘ reorder P x) F (fun _ ↦ rfl)).symm

end

section

variable (k : ℕ) {u l : ℕ}
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "Body" => Correction.Affine.Body k
local notation "Tickets" => Bits u

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

local notation "fair" => ($ᵗ (HelperEntropy.Observation k))
variable {r b : ℕ} {δ : ℝ}

open RowSwap (active two_stages mix_same mix_zero)

variable (L : Fin u × Fin l × Bool ↪ Fin (dimension k))

theorem mean (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) 1 δ)
    (s : Ks) (hs : Ready L s) (v : Body) (D : offer) (hd : Mixture S D (P.eval k)) :
    (𝔼 x : Tickets, |run (fresh k) s (0,v) ((rawTest D) ∘ reorder L x) -
      score fair (rawTest D)|) ≤ δ := by
  obtain ⟨C,hk,hv⟩ := chart L s hs v
  exact (pull_mean L (fresh k) s v (rawTest D) _ C hk hv).trans_le
    (compare_one k P hp C D hd)

end

/-! ## Bounding the average absolute conditional gap over the hidden orders -/

section

theorem average {α β : Type} [Fintype α] [Fintype β] [SampleableType β]
    (p : ProbComp α) (f g : α → β → ℝ) {δ : ℝ}
    (h : ∀ a, (𝔼 x, |f a x - g a x|) ≤ δ) :
    (𝔼 x, |expectation p (fun a ↦ f a x) - expectation p (fun a ↦ g a x)|) ≤ δ := by
  refine (Finset.expect_le_expect (fun x _ ↦ NativeAux.abs_average _ _ _)).trans ?_
  rw [← HelperEntropy.exchange]
  refine le_trans ?_ (expectation_const p δ).le
  exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg

section

variable (k : ℕ) {u l : ℕ}
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "Body" => Correction.Affine.Body k
local notation "Tickets" => Bits u

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

local notation "fair" => ($ᵗ (HelperEntropy.Observation k))
variable {r b : ℕ} {δ : ℝ}

open RowSwap (active two_stages mix_same mix_zero)
local notation "blockTest" D:arg y:arg => combined k (active k) D y
local notation "publicData" s:arg => translated k s (0,0)

variable (L : Fin u × Fin l × Bool ↪ Fin (dimension k))
local notation "pullBack" x:arg D:arg Y:arg =>
  (rawTest (blockTest D Y)) ∘ reorder L x

theorem staged (x : Tickets) (s : Ks) (v : Body) (D : offer) :
    run (fresh k) s (0,mix k (active k) v 0) (study k L x D) =
      expectation (publicData s) (fun y ↦ run (fresh k) s (0,v) (pullBack x D y)) := by
  let E : offer := EntrySwap.applyMap k (act k L x) D
  have he : (rawTest E) = study k L x D := by
    funext Y
    exact EntrySwap.apply_save _ _ _ _
  have ht (y : O) : (rawTest (blockTest E y)) = ((rawTest (blockTest D y)) ∘ reorder L x) := by
    funext X
    simp only [Function.comp_apply,liftObserver,combined,NativeAux.combine,unpack,
      readView_storeTranscript,E,EntrySwap.apply_save,selected]
  simpa only [he,ht] using two_stages k E s v

noncomputable def localGap (s : Ks) (D : offer) (x : Tickets) : ℝ :=
  |run (fresh k) s (mark s) (study k L x D) - run (fresh k) s 0 (study k L x D)|

theorem per_key (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) 1 δ)
    (s : Ks) (hs : Ready L s) (D : offer) (hd : Mixture S D (P.eval k)) :
    (𝔼 x, localGap k L s D x) ≤ δ + δ := by
  have hz : (0 : Obs) = (0,mix k (active k) 0 0) := by rw [mix_zero]; rfl
  let f := fun v (Y : O) (x : Tickets) ↦ run (fresh k) s (0,v) (pullBack x D Y)
  have he (x : Tickets) : localGap k L s D x =
      |expectation (publicData s) (fun Y ↦ f (offset s (mark s)) Y x) -
        expectation (publicData s) (fun Y ↦ f 0 Y x)| := by
    rw [localGap,NativeParity.offset_run (fresh k) s (mark s),← mix_same k s,staged,hz,staged,mix_same]
  simp only [he]
  refine average _ (f _) (f 0) ?_
  intro y
  let F := (blockTest D y)
  have hy := (NativeAux.combined_small k (active k) D hd).1 y
  let c := score fair (rawTest F)
  have hu (v : Body) : (𝔼 x, |f v y x - c|) ≤ δ := mean k L P hp s hs v F hy
  refine (Finset.expect_le_expect (fun x _ ↦ abs_sub_le _ c _)).trans ?_
  rw [Finset.expect_add_distrib]
  exact add_le_add (hu _) (by simpa only [abs_sub_comm c] using hu 0)

theorem finite (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) 1 δ)
    (hδ : 0 ≤ δ) (D : Ks → offer) (hd : ∀ s, Mixture S (D s) (P.eval k)) :
    (𝔼 s, 𝔼 x, localGap k L s (D s) x) ≤ δ + δ + u * (1/2:ℝ)^l := by
  have he (s : Ks) : (𝔼 x, localGap k L s (D s) x) ≤ δ + δ + penalty L s := by
    by_cases hs : Ready L s
    · exact le_add_of_le_of_nonneg (per_key k L P hp s hs (D s) (hd s)) (penalty_nonneg L s)
    refine le_trans ?_ (le_add_of_nonneg_of_le (add_nonneg hδ hδ) (penalty_one L s hs))
    apply Finset.expect_le Finset.univ_nonempty
    intro x _
    have ha := NativeParity.run_range (fresh k) s (mark s) (study k L x (D s))
    have hb := NativeParity.run_range (fresh k) s 0 (study k L x (D s))
    exact abs_sub_le_iff.mpr ⟨by linarith [ha.2,hb.1],by linarith [hb.2,ha.1]⟩
  refine (Finset.expect_le_expect (fun s _ ↦ he s)).trans_eq ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,mean_penalty]

end

end

end FormalProof4FHE.LWE.GSWOneCircular.SecretCube
