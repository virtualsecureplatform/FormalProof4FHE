import FormalProof4FHE.LWE.GSWOneCircularNativeProtocolDisclose

/-! # Revealing the entire pattern is equivalent to the original game -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeProtocol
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

open NativeSpan (fluctuation processed profile discrepancy Factored)
open Extrapolate (score)
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

local notation "cardS" => (Fintype.card (Bits (dimension k)) : ℝ)
local notation "cardI" => (Fintype.card (HelperEntropy.Image k) : ℝ)
local notation "Kernel" => Bits (dimension k) → Bits (dimension k) → ℝ

open Switch.Slice (coefficient)
local notation "Sets" => Bits (dimension k) → Finset (Bits (dimension k))

local notation "uniformView" => GSWOneCircular.ideal (native k) N pub

local notation "O" => StoredParity.Circuit.View k
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ

open Tangent.Clique (guessAt)
open Tangent.Clique.Direct.Complement (applyTo publicMap flipRaw negateRows indicator)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe_mark)
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "GroupN" => Finset (Fin (dimension k))
local notation "Observers" => Finset (Fin (dimension k)) → ViewObserver k

local notation "zeroView" => GSWOneCircular.zero (native k) N pub (fresh k)

theorem invertible (T : GroupN) : Function.Involutive (flipRaw g pub T) := by
  have hu (X : Obs) : negateRows g pub T (negateRows g pub T X) = X := by
    have hz (a : Option (Fin N × ZMod (modulus k))) (x : ZMod (modulus k)) :
        Tangent.Clique.Direct.Flip.reflect a (Tangent.Clique.Direct.Flip.reflect a x) = x := by
      cases a <;> simp [Tangent.Clique.Direct.Flip.reflect]
    exact Prod.ext (funext fun _ ↦ funext fun _ ↦ hz _ _) (funext fun _ ↦ hz _ _)
  have he : guessAt (indicator T) T = indicator ∅ := by
    rw [NativeFlip.guess_eq]
    funext i
    by_cases h : i ∈ T <;> simp [NativeSpan.flipAt,indicator,h]
  have hz : stamp g pub (indicator (∅ : GroupN)) = 0 := by
    have h := Tangent.Clique.Direct.Complement.Single.empty g pub (0 : Obs)
    simp only [flipRaw] at h
    have hn : negateRows g pub (∅ : GroupN) (0 : Obs) = 0 := by
      have hf (c : Fin M) : Tangent.Clique.Direct.Flip.reflect
          (Tangent.Clique.Direct.Complement.flag g pub (∅ : GroupN) c) (0 : ZMod (modulus k)) =
          0 := by simp [Tangent.Clique.Direct.Flip.reflect]
      exact Prod.ext (funext fun _ ↦ funext fun _ ↦ hf _) (funext fun _ ↦ hf _)
    rwa [hn,zero_add] at h
  intro X
  change flipRaw g pub T (negateRows g pub T X + stamp g pub (indicator T)) = _
  rw [Tangent.Clique.Direct.Complement.transform,hu,he,hz,add_zero]

def undo (d : offer) (T : GroupN) := applyTo g pub d T

theorem undo_real (d : offer) (T : GroupN) :
    score realView (applyTo g pub (undo k d T) T) = score realView d := by
  rw [Tangent.Clique.Direct.Complement.real_score,Tangent.Clique.Direct.Complement.real_score]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  apply congrArg (Extrapolate.score (Tangent.Twin.fixed (fresh k) M s))
  funext X
  simp only [Tangent.Clique.Direct.Complement.mark,applyTo,undo,publicMap,liftObserver,
    readView_storeTranscript,invertible k T _]

noncomputable def realGap (d : offer) := |score realView d - score uniformView d|

theorem undo_gap (d : offer) : disclosed k (undo k d) = realGap k d := by
  simp only [disclosed,after,undo_real]
  simp only [undo,NativeFlip.ideal_apply,Finset.expect_const Finset.univ_nonempty,realGap]

theorem original_gap (d : offer) :
    advantage g N pub (fresh k) d ≤ realGap k d + |score zeroView d - score uniformView d| := by
  rw [abs_sub_comm (score zeroView d)]
  exact abs_sub_le _ _ _

def Full : Prop :=
  ∀ (P : Polynomial ℕ) (D : ∀ i, Finset (Fin (dimension i)) → ViewObserver i),
    (∀ i, Efficient i (D i) (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal (disclosed i (D i)))

theorem full_of_circular (hl : Hard dimension) (hc : Circular) : Full := by
  intro P D hd
  have he (i : ℕ) : ∃ T, disclosed i (D i) ≤
      realGap i (applyTo (native i) (publicSamples i) (D i T) T) := by
    obtain ⟨T,_,ht⟩ := Finset.exists_max_image Finset.univ
      (fun T ↦ |after i (D i) T|) Finset.univ_nonempty
    refine ⟨T,(Finset.expect_le Finset.univ_nonempty ht).trans_eq ?_⟩
    rw [realGap,NativeFlip.ideal_apply]
    rfl
  choose T hT using he
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (hT i))
    (NativeFlip.real_to_ideal hl hc (NativeFlip.cost P) _ (fun i ↦
      NativeFlip.public_gates i P _ (hd i (T i)) (T i)))

theorem circular_of_full (hl : Hard dimension) (h : Full) : Circular := by
  intro P d hd
  have he := h (NativeFlip.cost P) (fun i ↦ undo i (d i)) (fun i T ↦
    NativeFlip.public_gates i P _ (hd i) T)
  simp_rw [undo_gap] at he
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (original_gap i (d i)))
    (negligible_ofReal_add he (NativeFlip.zero_to_ideal hl P d hd))

theorem circular_iff_full (hl : Hard dimension) : Circular ↔ Full :=
  ⟨full_of_circular hl,circular_of_full hl⟩

end FormalProof4FHE.LWE.GSWOneCircular.NativeProtocol
