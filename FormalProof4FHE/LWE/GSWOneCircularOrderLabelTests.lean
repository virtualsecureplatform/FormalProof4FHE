import FormalProof4FHE.LWE.GSWOneCircularOrderLabelRecovery

/-! # One binary LWE test for each class of orders -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OrderLabel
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

open SecretCube (Chart rotated move reorder act localGap fill build test Ready penalty)

/-! ## Choosing a representative after fixing the visible masks -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "q" => modulus k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "Mask" => PlantedMasks.Mask k
local notation "Tickets" => Bits u
local notation "smallGate" => batch (modulus k) u (count k) (width k)
local notation "SmallTest" => BatchTranscript (ZMod (modulus k)) u (count k) → ProbComp Bool
local notation "save" => storeTranscript (native k) (n := N) (p := pub)

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

local notation "Patch" => Chart (dimension k) (count k) u (modulus k)

open RowSwap (active two_stages mix_same mix_zero)
local notation "blockTest" D:arg y:arg => combined k (active k) D y

variable (L : Fin u × Fin (l+1) × Bool ↪ Fin (dimension k))
open SecretCube (release tags piece)
local notation "select" X:arg Y:arg => Affine.Digits.Splice.select k (active k) X Y
local notation "readRaw" => unpack (native k) (publicSamples k) (n := N)

noncomputable def tryAt (C : Patch) (A : Mask) (D : offer) (x : Tickets) : SmallTest :=
  test C A ((rawTest D) ∘ reorder L x)

theorem compile (P : Polynomial ℕ) (D : offer) (hd : Mixture S D (P.eval k))
    (C : Patch) (A : Mask) (x : Tickets) :
    Mixture smallGate (tryAt k L C A D x) ((queryPoly P).eval k) := by
  let f := reorder L x ∘ build C A
  let G := fun Y ↦ save (f Y)
  have hp : pull G S = pull f (batch q N M W) := by
    unfold StoredParity.Circuit.wires stored pull G
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  obtain ⟨I,hI,p,F,ha,hb,hc,he⟩ := hd
  refine ⟨I,hI,p,fun i ↦ F i ∘ G,ha,hb,?_,fun _ ↦ he _⟩
  intro i
  have hg := (hc i).subst G
  rw [hp,show pull G {F i} = {F i ∘ G} from Set.image_singleton] at hg
  have hq : q = 2^W := by unfold modulus; rfl
  rw [IntervalCover.Circuit.Gates.Decode.query_eval]
  exact ((bundle (build_size L hq C A x)).series hg).budget (Nat.le_succ _)

def Classes (b : ℕ) (C : Patch) (A : Mask) (D : offer) :=
  ∃ z : Tickets → Fin b, ∀ x y, z x = z y →
    ∀ Z, accept (tryAt k L C A D x) Z = accept (tryAt k L C A D y) Z

theorem classes (C : Patch) (h : ∀ i, C.slots i ∈ Set.range (tail L))
    (A : Mask) (ha : Clear k L A) (D : offer) (hd : Reads k L b D) (Y : O) :
    Classes k L b C A (blockTest D Y) := by
  obtain ⟨H,hH⟩ := hd
  let seen := visible k L (select (A,0) (readRaw Y))
  let z := fun x : Tickets ↦ H (act k L x seen)
    (fun i ↦ decide (markAt k L A i (false ^^ x i) < markAt k L A i (true ^^ x i)))
  refine ⟨z,?_⟩
  intro x y hz Z
  change accept (rawTest (blockTest D Y)) (reorder L x (build C A Z)) =
    accept (rawTest (blockTest D Y)) (reorder L y (build C A Z))
  rw [SecretCube.together,SecretCube.together]
  apply hH
  · rw [SecretCube.release_act,SecretCube.release_act]
  simp only [visible_act,known k L C h,flex k L C h A ha]
  exact hz

end

/-! ## One labeled binary LWE comparison with all orders represented -/

section

variable (k : ℕ) {u l : ℕ}
local notation "offer" => ViewObserver k
local notation "q" => modulus k
local notation "S" => StoredParity.Circuit.wires k
local notation "O" => StoredParity.Circuit.View k
local notation "Mask" => PlantedMasks.Mask k
local notation "Tickets" => Bits u
local notation "SmallBatch" => BatchTranscript (ZMod (modulus k)) u (count k)

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

local notation "smallFair" => ($ᵗ (BatchTranscript (ZMod (modulus k)) u (count k)))
local notation "sample" => Tangent.Twin.fixed (fresh k) (count k)
variable {r b : ℕ} {δ : ℝ}

local notation "Patch" => Chart (dimension k) (count k) u (modulus k)

open RowSwap (active two_stages mix_same mix_zero)
local notation "blockTest" D:arg y:arg => combined k (active k) D y

variable (L : Fin u × Fin (l+1) × Bool ↪ Fin (dimension k))
open SecretCube (release tags piece)

noncomputable def distance (C : Patch) (A : Mask) (D : offer) (x : Tickets) :=
  |score (sample x) (tryAt k L C A D x) - score smallFair (tryAt k L C A D x)|

theorem range (C : Patch) (A : Mask) (D : offer) (x : Tickets) :
    distance k L C A D x ≤ 1 := by
  have h (μ : ProbComp (SmallBatch)) :
      score μ (tryAt k L C A D x) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩
  have ha := h (sample x)
  have hb := h smallFair
  exact abs_sub_le_iff.mpr ⟨by linarith [ha.2,hb.1],by linarith [hb.2,ha.1]⟩

theorem by_mask (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) b δ)
    (C : Patch) (A : Mask) (D : offer) (hd : Mixture S D (P.eval k))
    (hc : Classes k L b C A D) : (𝔼 x, distance k L C A D x) ≤ δ := by
  obtain ⟨z,hz⟩ := hc
  let p := Function.invFun z
  have ha := hp z (fun i ↦ tryAt k L C A D (p i))
    (fun i ↦ compile k L P D hd C A (p i))
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_)) ha
  intro x _
  have he := hz x (p (z x)) (Function.invFun_eq (f := z) ⟨x,rfl⟩).symm
  unfold NativeParity.accept at he
  simp only [distance,score,PartialSearch.event,he]

theorem uniform (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) b δ)
    (hδ : 0 ≤ δ) (C : Patch) (h : ∀ i, C.slots i ∈ Set.range (tail L))
    (D : offer) (hd : Mixture S D (P.eval k)) (hc : Reads k L b D) (Y : O) :
    (𝔼 x, 𝔼 A, distance k L C A (blockTest D Y) x) ≤ δ + u * ((1:ℝ)/q) := by
  have hy := (NativeAux.combined_small k (active k) D hd).1 Y
  have hh (A : Mask) :
      (𝔼 x, distance k L C A (blockTest D Y) x) ≤ δ + toll k L A := by
    by_cases ha : Clear k L A
    · exact le_add_of_le_of_nonneg (by_mask k L P hp C A _ hy (classes k L C h A ha D hc Y))
        (toll_nn k L A)
    exact le_add_of_nonneg_of_le hδ ((Finset.expect_le Finset.univ_nonempty
      (fun x _ ↦ range k L C A _ x)).trans (toll_one k L A ha))
  rw [Finset.expect_comm]
  refine (Finset.expect_le_expect (fun A _ ↦ hh A)).trans_eq ?_
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,toll_mean]

end

end FormalProof4FHE.LWE.GSWOneCircular.OrderLabel
