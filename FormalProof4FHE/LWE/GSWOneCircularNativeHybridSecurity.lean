import FormalProof4FHE.LWE.GSWOneCircularNativeHybridProtocol

/-! # Combining adaptive polynomial tests, low rank and exceptions -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeHybrid
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

section

open LeftoverHash (binarySubsetSum)
variable {G : Type} [AddCommGroup G] {n : ℕ}

def negate (t : Bits n) (T : Fin n → G) : Fin n → G :=
  fun i ↦ if t i then -T i else T i

theorem cancel_negate (t : Bits n) (T : Fin n → G) : negate t (negate t T) = T := by
  funext i
  cases he : t i <;> simp [negate,he]

def relabel (t : Bits n) : Equiv.Perm (Fin n → G) :=
  ⟨negate t,negate t,cancel_negate t,cancel_negate t⟩

theorem subset_shift (t s : Bits n) (T : Fin n → G) :
    binarySubsetSum (negate t T) (Parity.combine t s) + binarySubsetSum T t =
      binarySubsetSum T s := by
  unfold binarySubsetSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases ht : t i <;> cases hs : s i <;> simp [Parity.combine,negate,ht,hs]

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "im" => HelperEntropy.Image k

open Mini.Remix (square_bound index_negligible poly_mono)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "Tmat" => Fin N → HelperEntropy.Image k

open IntervalCover.Circuit.Gates.Decode (queryPoly)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ

local notation "Observers" => Finset (Fin (dimension k)) → ViewObserver k
open NativeProtocol (atMessage orbit disclosed disclosed_le Efficient undo)
open Tangent.Clique (guessAt)

open NativeBias (dither dither_bound simulate shiftedView takeRows uniform_average
  iid_average pay payoff correlated independentMean mean_law mean_uniform)
open TFHE.NoiseBounds

open NativeCube (Room Enough lowBits)
variable {r b a : ℕ}
open NativeBias (Transfer)

local notation "MapX" => (Fin N → HelperEntropy.Image k) → HelperEntropy.Image k →
  HelperEntropy.Observation k
open NativeProtocol (pull_rank Robust Approx)

open NativeCube (depend lift_bound)

def transform (Y : MapX) (t : Ks) (T : Tmat) (z : im) :=
  Y (negate t T) (z + binarySubsetSum (negate t T) t)

theorem accurate_translate {h : ℕ} {F : Scores} {α : ℝ} (hf : Accurate k h F α) (t : Ks) :
    Accurate k h (fun X s ↦ F X (Parity.combine t s)) α := by
  intro Y
  refine le_trans ?_ (hf (transform k Y t))
  apply le_of_eq
  unfold error
  apply Fintype.expect_equiv (Parity.flipBy t)
  intro s
  apply congrArg abs
  apply congrArg₂ (· - ·)
  · unfold correlated
    apply Fintype.expect_equiv (relabel (G := im) t)
    intro T
    apply Finset.expect_congr rfl
    intro v _
    change _ = F (transform k Y t (negate t T)
      (binarySubsetSum (negate t T) (Parity.combine t s) + lowBits k h v)) (Parity.combine t s)
    rw [transform,cancel_negate,add_right_comm,subset_shift]
  · unfold independentMean
    apply Fintype.expect_equiv (relabel (G := im) t)
    intro T
    symm
    apply Fintype.expect_equiv (Equiv.addRight (binarySubsetSum T t))
    intro z
    simp only [transform,relabel,Equiv.coe_fn_mk,cancel_negate,Equiv.coe_addRight]
    rfl

theorem accurate_pull {h : ℕ} {E : Observers} {α : ℝ}
    (he : Accurate k h (NativeBias.orbitBits k E) α) (t : Ks) :
    Accurate k h (pay k (atMessage k E t)) α := by
  have hx : pay k (atMessage k E t) =
      fun X s ↦ NativeBias.orbitBits k E X (Parity.combine t s) := by
    funext X s
    rw [pay,atMessage,NativeProtocol.guess_swap]
    rfl
  rw [hx]
  exact accurate_translate k he t

end

/-! ## Combining adaptive polynomial tests, low rank and exceptions in one observer -/

section

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k

open Mini.Remix (square_bound index_negligible poly_mono)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open IntervalCover.Circuit.Gates.Decode (queryPoly)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ
local notation "Half" => (1/2:ℝ)^k

local notation "Observers" => Finset (Fin (dimension k)) → ViewObserver k
open NativeProtocol (atMessage orbit disclosed disclosed_le Efficient undo)
open Tangent.Clique (guessAt)

open NativeBias (dither dither_bound simulate shiftedView takeRows uniform_average
  iid_average pay payoff correlated independentMean mean_law mean_uniform)
open TFHE.NoiseBounds

open NativeCube (Room Enough lowBits)
variable {r b a : ℕ}
open NativeBias (Transfer)

local notation "cost" => NativeHints.loss k
local notation "Wide" => ((k+1)^5 ≤ remaining k)

local notation "Budget" => NativeHints.budget k
open NativeProtocol (pull_rank Robust Approx)

open NativeCube (depend lift_bound)

def Certified (E : Observers) (α : ℝ) :=
  ∃ h, Enough k h ∧ Accurate k h (NativeBias.orbitBits k E) α

theorem disclosure_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (E : ∀ i, Finset (Fin (dimension i)) → ViewObserver i)
    (he : ∀ i, Efficient i (E i) (P.eval i)) (α : ℕ → ℝ)
    (hα : negligible (fun i ↦ ENNReal.ofReal (α i)))
    (h : ∀ᶠ i in atTop, Certified i (E i) (α i)) :
    negligible (fun i ↦ ENNReal.ofReal (disclosed i (E i))) := by
  obtain ⟨δ,hδ,hu⟩ := family_bound hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add NativeFlip.retry_small
    (negligible_ofReal_add hδ hα))
  filter_upwards [hu,h] with i hi ha
  obtain ⟨m,hm,hf⟩ := ha
  apply ENNReal.ofReal_le_ofReal
  exact (disclosed_le i _).trans (add_le_add le_rfl (Finset.expect_le Finset.univ_nonempty
    fun t _ ↦ hi m hm (atMessage i _ t) (fun _ ↦ he i _) (α i) (accurate_pull i hf t) t))

theorem original_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (α : ℕ → ℝ)
    (hα : negligible (fun i ↦ ENNReal.ofReal (α i)))
    (h : ∀ᶠ i in atTop, Certified i (undo i (d i)) (α i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  have he := disclosure_secure hl (NativeFlip.cost P) (fun i ↦ undo i (d i))
    (fun i T ↦ NativeFlip.public_gates i P _ (hd i) T) α hα h
  simp_rw [NativeProtocol.undo_gap] at he
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (NativeProtocol.original_gap i (d i)))
    (negligible_ofReal_add he (NativeFlip.zero_to_ideal hl P d hd))

def Combined (E : Observers) (η : ℝ) :=
  ∃ r b, Room N (r+1) (NativeAux.bits k) b k ∧ Enough k (r+1) ∧
    ∃ F : Scores, (∀ X, NativeCube.Dual r (2^b) (F X)) ∧
      Robust (NativeBias.orbitBits k E - F) Budget η

noncomputable def overhead (i : ℕ) (η : ℝ) :=
  NativeHints.loss i + NativeHints.loss i + (η + η + NativeHints.loss i) + (1/2:ℝ)^i

theorem combined_bound (hs : Wide) {E : Observers} {η : ℝ} (h : Combined k E η) :
    Certified k E (overhead k η) := by
  obtain ⟨r,b,hr,hh,F,hF,he⟩ := h
  refine ⟨r+1,hh,fun Y ↦ ?_⟩
  let ψ := lowBits k (r+1)
  let B := fun T z ↦ F (Y T z)
  have hb : error k ψ B ≤ Half := NativeCube.compare k hr B (fun T z ↦ hF (Y T z))
  have ha := robust_cost k hs ψ Y (NativeBias.orbitBits k E - F) he
  refine (difference_bound k ψ _ B).trans (add_le_add ?_ hb)
  exact ha

theorem overhead_small (η : ℕ → ℝ) (hη : negligible (fun i ↦ ENNReal.ofReal (η i))) :
    negligible (fun i ↦ ENNReal.ofReal (overhead i (η i))) :=
  negligible_ofReal_add (negligible_ofReal_add
    (negligible_ofReal_add NativeHints.loss_small NativeHints.loss_small)
    (negligible_ofReal_add (negligible_ofReal_add hη hη) NativeHints.loss_small))
    DiscreteGaussianTail.half_pow_negligible

theorem combined_original (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (η : ℕ → ℝ)
    (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, Combined i (undo i (d i)) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  apply original_secure hl P d hd _ (overhead_small η hη)
  filter_upwards [h,HelperEntropy.space] with i hi hs
  exact combined_bound i hs hi

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeHybrid
