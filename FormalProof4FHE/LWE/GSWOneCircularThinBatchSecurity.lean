import FormalProof4FHE.LWE.GSWOneCircularThinBatchCircuit
import FormalProof4FHE.LWE.GSWOneCircularTwoStageSecurity

/-! # Smaller gate charges for the same two finite GSW games -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ThinBatch
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open GSWAccumulator GSWMasking GSWPublicKey
open GSWQuadraticPreimageGSW (StoredAdversary)
open Switch.Slice.Partial.Graph.Gates.Unread (loss)
open FiniteBlock (Ordinary work masking bias)
open Finset
open NativeBlock (pad pad_real pad_fair Apart)
open NativeResize (query query_fair)
open Restriction (join Masks)
open IntervalDepth (law real_law zero_law)
open NativeInterior (outside outside_fixed)
open PublicChallenge (candidates feed)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "q" => modulus k
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "Move" => Bits (dimension k) → HelperEntropy.Observation k
local notation "view" => StoredParity.Circuit.View k
local notation "idealView" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
variable (χ : ProbComp (ZMod (modulus k)))
local notation "realView" => GSWOneCircular.real (native k) (dimension k) (publicSamples k) χ
local notation "pureD" f:arg => fun X ↦ (pure (f X) : ProbComp Bool)
local notation "M" => count k
variable {d : ℕ}
local notation "SG" => batch (modulus k) d (count k) (width k)
local notation "Exterior" => Masks (modulus k) (dimension k-d) (count k)
local notation "Layout" => (Fin d ⊕ Fin (dimension k-d) ≃ Fin (dimension k))
local notation "trial" => Tangent.Twin.fixed χ (count k)
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "S" => StoredParity.Circuit.wires k
local notation "offer" => ViewObserver k
local notation "Attack" => StoredAdversary (native k) (dimension k) (publicSamples k)
local notation "Input" => StoredParity.Circuit.View k × (Bool → StoredCiphertext (native k) (dimension k+1))
local notation "zeroView" => GSWOneCircular.zero (native k) (dimension k) (publicSamples k) χ

/-! ## Averaging the small circuits under ordinary binary LWE -/

/-- Every fixed choice of exterior data and translation gives a small
ordinary LWE test. No values from the hidden secret enter this circuit. -/
def Installed (d t : ℕ) (f : view → Bool) :=
  ∀ (e : Fin d ⊕ Fin (N-d) ≃ Fin N) (b : Bits (N-d)) (B : Masks q (N-d) M) (z : Obs),
    Builds (batch q d M W) {f ∘ save k e b B z} t

variable {t : ℕ} {ε : ℝ}

theorem on_block (hl : Ordinary k χ d t ε) (f : view → Bool) (hf : Installed k d t f)
    (e : Layout) (b : Bits (N-d)) (Z : Move) (z : Obs)
    (hz : ∀ a, Z (join e Bool (a,b)) = z) :
    |(𝔼 a, law k χ Z (join e Bool (a,b)) (pureD f)) - score idealView (pureD f)| ≤ ε := by
  let D := query k (pureD f) z
  have hg : Mixture SG (pad k e b D) t :=
    of_coins ($ᵗ Exterior) (fun B ↦ f ∘ save k e b B z) (fun B ↦ hf e b B z)
  have hh := FiniteBlock.randomized k χ hl hg
  rw [BlockLWE.average,← pad_fair,query_fair] at hh
  have he (a : Bits d) :
      law k χ Z (join e Bool (a,b)) (pureD f) = score (trial a) (pad k e b D) := by
    rw [← pad_real]
    unfold IntervalDepth.law
    rw [hz]
    rfl
  simpa only [he] using hh

theorem translate (hl : Ordinary k χ d t ε) (f : view → Bool) (hf : Installed k d t f)
    (T : Finset (Fin N)) (ht : d ≤ T.card) (Z : Move)
    (hz : ∀ s v, Apart T s v → Z v = Z s) :
    |(𝔼 s, law k χ Z s (pureD f)) - score idealView (pureD f)| ≤ ε := by
  rw [NativeBlock.cell_mean (fun _ ↦ T) (fun _ _ _ ↦ rfl) (fun s ↦ law k χ Z s (pureD f)),
    ← expect_const (ι := Ks) univ_nonempty (score idealView (pureD f)),← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun s _ ↦ ?_)
  rw [NativeBlock.average_cell ht s (fun v ↦ law k χ Z v (pureD f)),
    ← expect_const (ι := Bits (N-d)) univ_nonempty (score idealView (pureD f)),
    ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun b _ ↦ ?_)
  exact on_block k χ hl f hf (Interaction.layout ht) (NativeBlock.exterior ht s b) Z (Z s)
    (fun a ↦ hz _ _ (NativeBlock.cell_kept ht s a b))

theorem read (hl : Ordinary k χ d t ε) (f : view → Bool) (hf : Installed k d t f)
    (hr : NativeSize.Reads k d f) :
    |score realView (pureD f) - score idealView (pureD f)| ≤ loss k + ε := by
  obtain ⟨A,V,hd,ha,hu⟩ := hr
  let T : Ks → Finset (Fin N) := fun _ ↦ A
  have ht := translate k χ hl f hf A hd (outside k T)
    (outside_fixed k T (fun _ _ _ ↦ rfl))
  rw [real_law]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ ht)
  rw [← expect_sub_distrib]
  exact (abs_expect_le _ _).trans (IntervalDepth.reading_bound k χ T V (fun _ ↦ ha) f hu)

/-! ## Separate work charges for the stored key and the operational game -/

variable {b : ℕ} {ε : ℝ}

theorem stored (hl : Ordinary k χ d (localCost k b) ε)
    (hd : d ≤ N) (h : NativeSize.Limit k d b) (F : offer) (hf : Mixture S F b) :
    advantage g N pub χ F ≤ loss k + ε + ε := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  obtain ⟨f,hf',hu⟩ := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.fix _ hf realView zeroView
  have hg : Installed k d (localCost k b) f := fun e a B z ↦ stored_cost k e a B z hf'
  have hr := read k χ hl f hg (NativeSize.read_of_limit k hf' h)
  have hz := translate k χ hl f hg univ (by simpa using hd) 0 (fun _ _ _ ↦ rfl)
  rw [← zero_law,abs_sub_comm] at hz
  exact hu.trans ((abs_sub_le _ _ _).trans (add_le_add hr hz))

theorem compare (hl : Ordinary k χ d (totalCost k d b) ε) (h : NativeSize.Limit k d b)
    (f : Input → Bool) (hf : Builds (PublicChallenge.inputs k) {f} b) :
    |score (feed k realView) (pureD f) - score (feed k idealView) (pureD f)| ≤
      loss k + ε := by
  rw [PublicChallenge.average,PublicChallenge.average,← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun t _ ↦ ?_)
  exact read k χ hl (f ∘ candidates k t) (fun e a B z ↦ challenge_cost k e a B z t hf)
    (PublicChallenge.reads k t h hf)

/-- A single LWE batch suffices for the two-stage game. The observer
receives its chosen ciphertext and the entire stored key. -/
theorem indCPA (hl : Ordinary k χ d (totalCost k d (2*b+3)) ε)
    (h : NativeSize.Limit k d (2*b+3)) (A : Attack) (ha : TwoStage.Bounded k A b) :
    bias k χ A ≤ loss k + ε + masking k := by
  let _ : Fintype (view) := Fintype.ofEquiv _ (encoding g N pub).symm
  refine FiniteBlock.to_ideal k χ A ?_
  rw [PublicChallenge.score_eq,PublicChallenge.score_eq]
  obtain ⟨f,hf,hu⟩ := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.fix _
    (TwoStage.fits k ha) (feed k realView) (feed k idealView)
  exact hu.trans (compare k χ hl h f hf)

end

end FormalProof4FHE.LWE.GSWOneCircular.ThinBatch
