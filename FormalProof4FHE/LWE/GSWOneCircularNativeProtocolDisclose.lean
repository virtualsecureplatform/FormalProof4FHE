import FormalProof4FHE.LWE.GSWOneCircularNativeProtocolBlend

/-! # Revealing information about a random complement of the genuine key -/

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

/-- First draw an actual fresh key, then subtract the controls in T
from the gadget. The test can also use the whole pattern T. -/
noncomputable def after (D : Observers) (T : GroupN) :=
  score realView (applyTo g pub (D T) T) - score uniformView (D T)

/-- Absolute differences are averaged over uniform complement patterns. -/
noncomputable def disclosed (D : Observers) := 𝔼 T, |after k D T|

noncomputable def orbit (D : Observers) (X : Obs) (T : GroupN) :=
  Pr[= true | D T (save X)].toReal

def Efficient (D : Observers) (m : ℕ) := ∀ T, Mixture S (D T) m

def atMessage (D : Observers) (t s : Ks) := D ((guessAt s).symm t)

theorem flipped (D : Observers) (T : GroupN) :
    |after k D T - 𝔼 s, difference k (atMessage k D (guessAt s T)) (guessAt s T) s| ≤
      NativeFlip.retryCost k := by
  have he := Tangent.Clique.Direct.Complement.transfer g pub (D T)
    (wideRadius k) (retries k) T
  change |Tangent.Clique.Direct.Complement.publicGap (fresh k) g pub (D T) T -
    Tangent.Clique.Direct.Complement.response (fresh k) g pub (D T) T| ≤ _ at he
  simp only [Tangent.Clique.Direct.Complement.publicGap,
    Tangent.Clique.Direct.Complement.response,Tangent.Clique.Direct.Complement.gap,
    Tangent.Clique.Direct.Complement.zero_score,Finset.expect_sub_distrib] at he
  simp only [after,difference,atMessage,Equiv.symm_apply_apply,observe_mark,
    Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  rwa [sub_sub_sub_cancel_right,← sub_sub_sub_cancel_right _ _
    (𝔼 s, score (Tangent.Twin.fixed (fresh k) M s) (liftObserver g N pub (D T)))]

theorem disclosed_le (D : Observers) :
    disclosed k D ≤ NativeFlip.retryCost k + 𝔼 t, gap k (atMessage k D t) t := by
  let G := fun s t ↦ difference k (atMessage k D t) t s
  have he : (𝔼 t, gap k (atMessage k D t) t) = 𝔼 T, 𝔼 s, |G s (guessAt s T)| := by
    unfold gap
    rw [Finset.expect_comm,Finset.expect_comm (f := fun T s ↦ |G s (guessAt s T)|)]
    exact Finset.expect_congr rfl fun s _ ↦
      (Fintype.expect_equiv (guessAt s) _ _ fun _ ↦ rfl).symm
  rw [he,← Finset.expect_const (s := Finset.univ (α := GroupN)) Finset.univ_nonempty
    (NativeFlip.retryCost k),← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun T _ ↦ ?_
  have hu := abs_sub_le (after k D T) (𝔼 s, G s (guessAt s T)) 0
  simp only [sub_zero] at hu
  exact hu.trans (add_le_add (flipped k D T) (Finset.abs_expect_le _ _))

theorem disclosure_bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ D : Finset (Fin (dimension i)) → ViewObserver i,
        Efficient i D (P.eval i) → ∀ η, Approx (orbit i D) (NativeHints.budget i) η →
          disclosed i D ≤ ε i + (η + η) := by
  obtain ⟨δ,hδ,hu⟩ := uniform hl P
  refine ⟨_,negligible_ofReal_add NativeFlip.retry_small hδ,?_⟩
  filter_upwards [hu] with i hi
  intro D hd η he
  rw [add_assoc]
  refine (disclosed_le i D).trans (add_le_add le_rfl (Finset.expect_le Finset.univ_nonempty ?_))
  intro t _
  exact hi (atMessage i D t) (fun _ ↦ hd _) η
    (pull_approx he id (fun s ↦ (guessAt s).symm t)) t

theorem disclosure_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, Finset (Fin (dimension i)) → ViewObserver i)
    (hd : ∀ i, Efficient i (D i) (P.eval i)) (η : ℕ → ℝ)
    (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, Approx (orbit i (D i)) (NativeHints.budget i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (disclosed i (D i))) := by
  obtain ⟨ε,he,hu⟩ := disclosure_bound hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add he (negligible_ofReal_add hη hη))
  filter_upwards [hu,h] with i hi hf
  exact ENNReal.ofReal_le_ofReal (hi _ (hd i) _ hf)

end FormalProof4FHE.LWE.GSWOneCircular.NativeProtocol
