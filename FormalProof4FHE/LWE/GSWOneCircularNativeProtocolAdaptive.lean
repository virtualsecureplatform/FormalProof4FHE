import FormalProof4FHE.LWE.GSWOneCircularNativeProtocolUndo

/-! # Adaptive questions about the complement pattern -/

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

theorem orbit_bound (D : Observers) (X : Obs) (T : GroupN) : |orbit k D X T| ≤ 1 := by
  unfold orbit
  rw [abs_of_nonneg ENNReal.toReal_nonneg]
  simpa only [ENNReal.toReal_one] using (ENNReal.toReal_mono ENNReal.one_ne_top
    (show Pr[= true | D T (save X)] ≤ 1 from probOutput_le_one))

theorem protocol_security (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, Finset (Fin (dimension i)) → ViewObserver i)
    (hd : ∀ i, Efficient i (D i) (P.eval i))
    (h : ∀ᶠ i in atTop, ∃ l ≤ NativeHints.budget i, Mask.Protocol l (orbit i (D i))) :
    negligible (fun i ↦ ENNReal.ofReal (disclosed i (D i))) := by
  apply disclosure_secure hl P D hd (fun _ ↦ 0) (by simp only [ENNReal.ofReal_zero]; exact negligible_zero)
  filter_upwards [h] with i hi
  obtain ⟨l,hl,hp⟩ := hi
  exact rank_approx ((protocol_rank hp).trans hl) (orbit_bound _ _)

/-- The question is chosen after the entire complemented key is visible.
For each question the answer is an arbitrary function of the pattern. -/
def Adaptive (D : Observers) :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
    (ask : (Obs) → A) (reply : A → (GroupN) → B) (readout : (Obs) → B → ℝ),
      Fintype.card A * Fintype.card B ≤ NativeHints.budget k ∧
      ∀ X T, orbit k D X T = readout X (reply (ask X) T)

theorem adaptive_rank (D : Observers) (h : Adaptive k D) :
    (Matrix.of (orbit k D)).rank ≤ NativeHints.budget k := by
  obtain ⟨A,B,hA,hB,ask,reply,readout,hm,he⟩ := h
  rw [← Fintype.card_prod] at hm
  refine le_trans ?_ hm
  let a := fun (X : Obs) (z : A × B) ↦ if ask X = z.1 then readout X z.2 else 0
  let b := fun (z : A × B) (T : GroupN) ↦ if reply z.1 T = z.2 then (1:ℝ) else 0
  apply factor_rank _ a b
  intro X T
  simp [a,b,Fintype.sum_prod_type,mul_ite,he]

theorem adaptive_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, Finset (Fin (dimension i)) → ViewObserver i)
    (hd : ∀ i, Efficient i (D i) (P.eval i))
    (h : ∀ᶠ i in atTop, Adaptive i (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (disclosed i (D i))) := by
  apply disclosure_secure hl P D hd (fun _ ↦ 0) (by simp only [ENNReal.ofReal_zero]; exact negligible_zero)
  exact h.mono fun i hi ↦ rank_approx (adaptive_rank i _ hi) (orbit_bound _ _)

theorem label_secure (hl : Hard dimension) (P : Polynomial ℕ) (L : ℕ → Type)
    [∀ i, Fintype (L i)] (label : ∀ i, Finset (Fin (dimension i)) → L i)
    (D : ∀ i, L i → ViewObserver i)
    (hd : ∀ i l, Mixture (StoredParity.Circuit.wires i) (D i l) (P.eval i))
    (h : ∀ᶠ i in atTop, Fintype.card (L i) ≤ NativeHints.budget i) :
    negligible (fun i ↦ ENNReal.ofReal (disclosed i fun T ↦ D i (label i T))) := by
  refine adaptive_secure hl P _ (fun i _ ↦ hd i _) ?_
  filter_upwards [h] with i hi
  exact ⟨Unit,L i,inferInstance,inferInstance,fun _ ↦ (),fun _ ↦ label i,
    fun X b ↦ Pr[= true | D i b (storeTranscript (native i) X)].toReal,
    by simpa only [Fintype.card_unit,one_mul] using hi,fun _ _ ↦ rfl⟩

theorem original_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P) (η : ℕ → ℝ)
    (hη : negligible (fun i ↦ ENNReal.ofReal (η i)))
    (h : ∀ᶠ i in atTop, Approx (orbit i (undo i (d i))) (NativeHints.budget i) (η i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  have he := disclosure_secure hl (NativeFlip.cost P) (fun i ↦ undo i (d i))
    (fun i T ↦ NativeFlip.public_gates i P _ (hd i) T) η hη h
  simp_rw [undo_gap] at he
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (original_gap i (d i)))
    (negligible_ofReal_add he (NativeFlip.zero_to_ideal hl P d hd))

end FormalProof4FHE.LWE.GSWOneCircular.NativeProtocol
