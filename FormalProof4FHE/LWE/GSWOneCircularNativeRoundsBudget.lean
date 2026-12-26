import FormalProof4FHE.LWE.GSWOneCircularNativeAuxSecurity

/-! # Affine descriptions of successive parts of one stored key -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeRounds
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

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open IntervalCover.Circuit.Gates.Decode (queryPoly unpack)
variable (k : ℕ)
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "Mask" => PlantedMasks.Mask k
local notation "Y" => Affine.Body k

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank difference)

open Mini.Remix.Roll.Wet (supported)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (message gadgetBlock)
local notation "Q" => StoredParity.signal (native k) pub

/-- Columns marked true are left for the next stage. The other columns
have an affine replacement indexed by a short label of the secret. -/
structure Stage where
  later : Fin M → Bool
  labels : Type
  finite : Fintype labels
  tag : Ks → labels
  coeff : labels → Mask
  offset : labels → Y

instance (c : Stage k) : Fintype c.labels := c.finite

def charge (c : Stage k) := Fintype.card c.labels

def phase (c : Stage k) (s : Ks) : Y :=
  binaryEmbed s ᵥ* c.coeff (c.tag s) + c.offset (c.tag s)

def base (c : Stage k) (s : Ks) : Obs :=
  (-c.coeff (c.tag s),c.offset (c.tag s))

def rest (c : Stage k) (d : ViewObserver k) : NativeAux.Observer k :=
  combined k c.later d

def Valid (c : Stage k) (d : ViewObserver k) :=
  ∀ s, |observe k d s s - observeBody k d s (NativeAux.mix k c.later (Q s) (phase k c s))| ≤
    penalty k

def Leaf (b : ℕ) (d : ViewObserver k) :=
  ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ b ∧
    ∃ (a : Ks → L) (A : L → Mask) (v : L → Y), ∀ s,
      |observe k d s s - observeBody k d s (binaryEmbed s ᵥ* A (a s) + v (a s))| ≤
        penalty k

/-- The budget b bounds the product of label counts along any path.
Each intermediate observation costs a further factor of 2^bits. -/
def Rounds : ℕ → ℕ → ViewObserver k → Prop
  | 0, b, d => Leaf k b d
  | r+1, b, d => ∃ (c : Stage k) (t : ℕ), 0 < t ∧
      charge k c * 2^bits k * t ≤ b ∧ Valid k c d ∧ ∀ y, Rounds r t (rest k c d y)

theorem described_leaf (d : ViewObserver k) (b : ℕ)
    (h : DescribedAt k d (remaining k - (b+1))) (hb : b + 1 ≤ remaining k) :
    Leaf k (2^b) d := by
  obtain ⟨L,inst,hc,a,A,v,ha⟩ := approximation k d h
  refine ⟨L,inst,?_,a,A,v,ha⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * 2^(remaining k - (b+1)) by positivity)
  rw [mul_assoc,mul_assoc,← pow_add,← pow_succ',show remaining k - (b+1) + b + 1 =
    remaining k by omega]
  exact hc

noncomputable def pending (c : Stage k) (d : ViewObserver k) (s t : Ks) :=
  Extrapolate.score (NativeHints.translated k s (base k c s)) (second k (rest k c d) s t)

theorem pending_self (c : Stage k) (d : ViewObserver k) (s : Ks) :
    pending k c d s s = observeBody k d s (NativeAux.mix k c.later (Q s) (phase k c s)) := by
  rw [pending,base,rest,← translate_body,spliced,
    show gadgetBlock k *ᵥ message k s s = Q s from Worst.PublicRelation.Lifted.signal_product k s]
  rfl

theorem pending_blank (c : Stage k) (d : ViewObserver k) (s : Ks) :
    pending k c d s (blank k) =
      observeBody k d s (binaryEmbed s ᵥ* affineColumns k c.later (c.coeff (c.tag s)) +
        NativeAux.mix k c.later 0 (c.offset (c.tag s))) := by
  rw [pending,base,rest,← translate_body,spliced,← select_blank]
  apply congrArg (observeBody k d s)
  have hm : message k (blank k) s = 0 := by
    funext i
    simp [message,blank]
  rw [hm,mulVec_zero]
  funext j
  cases hj : c.later j <;> simp [NativeAux.mix,hj]

/-! ## Sharing a bound across differently sized branches -/

section

variable {J : Type} [Fintype J]
/-- A polynomial budget for the individual circuits suffices.
The family of choices is counted only in the statistical step. -/
def Comparison (m : ℕ) (δ : ℝ) :=
  ∀ (L : Type) [Fintype L], 2 * Fintype.card L ≤ NativeHints.budget k →
    ∀ (a : Ks → L) (A : L → Mask) (b : L → Y) (d : L → ViewObserver k),
    (∀ l, Mixture S (d l) m) →
    (𝔼 s, |observeBody k (d (a s)) s (binaryEmbed s ᵥ* A (a s) + b (a s)) -
      observe k (d (a s)) s (blank k)|) ≤ δ

def Transfer (hk : atRoot k ≤ k) (m : ℕ) (ε : ℝ) :=
  ∀ (z : Ks → Obs) (d : Ks → ViewObserver k), (∀ s, Mixture S (d s) m) →
    (𝔼 s, |Extrapolate.score (NativeHints.translated k s (z s)) (d s) -
      Extrapolate.score (compressedView k hk s (z s)) (d s)|) ≤ ε

def Fits (b : J → ℕ) := 2 * (∑ j, b j) ≤ NativeHints.budget k

abbrev Paths (c : J → Stage k) := Σ j, (c j).labels × HelperEntropy.Image k

theorem append_budget (c : J → Stage k) (b t : J → ℕ) (hb : Fits k b)
    (ht : ∀ j, charge k (c j) * 2^bits k * t j ≤ b j) :
    Fits k (fun z : Paths k c ↦ t z.1) := by
  refine le_trans (Nat.mul_le_mul_left _ ?_) hb
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro j _
  simpa only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Fintype.card_prod,image_card,
    charge] using ht j

theorem tag_budget (c : J → Stage k) (b t : J → ℕ) (hb : Fits k b)
    (ht : ∀ j, charge k (c j) * 2^bits k * t j ≤ b j) (hp : ∀ j, 0 < t j) :
    2 * Fintype.card (Σ j, (c j).labels) ≤ NativeHints.budget k := by
  refine le_trans (Nat.mul_le_mul_left _ ?_) hb
  rw [Fintype.card_sigma]
  apply Finset.sum_le_sum
  intro j _
  exact le_trans ((Nat.le_mul_of_pos_right _ (show 0 < 2^bits k by positivity)).trans
    (Nat.le_mul_of_pos_right _ (hp j))) (ht j)

theorem leaf_bound {m : ℕ} {δ : ℝ} (hm : Comparison k m δ)
    (b : J → ℕ) (hb : Fits k b) (a : Ks → J) (d : J → ViewObserver k)
    (hd : ∀ j, Mixture S (d j) m) (ht : ∀ j, Leaf k (b j) (d j)) :
    (𝔼 s, difference k (d (a s)) s s) ≤ penalty k + δ := by
  unfold Leaf at ht
  choose L inst hc u A v ha using ht
  let _ : ∀ j, Fintype (L j) := inst
  have hw : 2 * Fintype.card (Σ j, L j) ≤ NativeHints.budget k := by
    rw [Fintype.card_sigma]
    exact le_trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun j _ ↦ hc j)) hb
  let r := fun s ↦ (⟨a s,u (a s) s⟩ : Σ j, L j)
  have hu := hm _ hw r (fun z ↦ A z.1 z.2) (fun z ↦ v z.1 z.2)
    (fun z ↦ d z.1) (fun z ↦ hd z.1)
  refine le_trans ?_ (add_le_add le_rfl hu)
  conv_rhs => lhs; rw [← Finset.expect_const (s := Finset.univ (α := Ks))
    Finset.univ_nonempty (penalty k)]
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun s _ ↦
    (abs_sub_le _ _ _).trans (add_le_add (ha (a s) s) le_rfl)

theorem blank_bound {m : ℕ} {δ : ℝ} (hm : Comparison k m δ)
    (c : J → Stage k) (ht : 2 * Fintype.card (Σ j, (c j).labels) ≤ NativeHints.budget k)
    (a : Ks → J) (d : J → ViewObserver k) (hd : ∀ j, Mixture S (d j) m) :
    (𝔼 s, |pending k (c (a s)) (d (a s)) s (blank k) -
      observe k (d (a s)) s (blank k)|) ≤ δ := by
  simp only [pending_blank]
  let r := fun s ↦ (⟨a s,(c (a s)).tag s⟩ : Σ j, (c j).labels)
  exact hm _ ht r
    (fun z ↦ affineColumns k (c z.1).later ((c z.1).coeff z.2))
    (fun z ↦ NativeAux.mix k (c z.1).later 0 ((c z.1).offset z.2))
    (fun z ↦ d z.1) (fun z ↦ hd z.1)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeRounds
