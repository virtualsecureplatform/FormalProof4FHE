import FormalProof4FHE.LWE.GSWOneCircularGameCertificatesRestricted

/-! # The error from excluding inputs in the real and zero experiments -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.GameCertificates
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

open GoodChanges (Controlled Covers)
open PairMass (rounds)
open IntervalBits (band)
open BlockChance (Room)

open PairCertificates (Fractional Admits event tail)
open RareShift (step)
open PairCertificates (marginal distance price)

/-! ## Comparing flag probabilities only in the two original games -/

section

open StoredDifferences (profile)

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k
local notation "pub" => publicSamples k
variable (χ : ProbComp (ZMod (modulus k)))
local notation "adj" => IntervalDepth.observe k χ
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) χ
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Noise" => ProbComp.sampleIID (count k) χ

local notation "out" => PairBalance.test k

variable {J : Type} [Fintype J] [Nonempty J] (d : J → Correction.Affine.Body k)

noncomputable def shifted (B : O) (v : Y) := 𝔼 s, adj B s (sig s + v)

noncomputable def positive (B : O) := score (GSWOneCircular.real (native k) N pub χ) B
noncomputable def negative (B : O) := score (GSWOneCircular.zero (native k) N pub χ) B

theorem value (B : O) : shifted k χ B 0 = positive k χ B := by
  simp only [positive,IntervalDepth.real_law,IntervalDepth.real_signal,shifted,add_zero]

theorem difference (B : O) (v : Y) : profile k χ B v = shifted k χ B v - negative k χ B := by
  rw [profile,Finset.expect_sub_distrib,negative,IntervalDepth.zero_law]
  rfl

variable {D B : ViewObserver k}

theorem shift_le {e : ℝ} (h : ∀ v, |step d (profile k χ B) v| ≤ e) (v : Y) :
    step d (shifted k χ B) v ≤ e + negative k χ B := by
  have hi := (le_abs_self _).trans (h v)
  simp only [step,difference,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at hi
  exact sub_le_iff_le_add.mp hi

def Joint (D B : O) :=
  ∀ A : Mask, Controlled d (rounds k) (tail k) (fun y ↦ out D (A,y)) (fun y ↦ out B (A,y))

omit [Nonempty J] in
theorem fixed_noise (h : Joint k d D B) (s : Ks) (y : Y) :
    Controlled d (rounds k) (tail k)
      (fun v ↦ 𝔼 A, out D (A,binaryEmbed s ᵥ* A + (sig s + v) + y))
      (fun v ↦ 𝔼 A, out B (A,binaryEmbed s ᵥ* A + (sig s + v) + y)) := by
  apply GoodChanges.uniform
  intro A
  simp only [← add_assoc,add_right_comm _ _ y]
  exact GoodChanges.move d (h A) _

theorem transfer (h : Joint k d D B) :
    Controlled d (rounds k) (tail k) (profile k χ D) (shifted k χ B) := by
  apply GoodChanges.uniform
  intro s
  apply GoodChanges.reset d (by unfold rounds; positivity)
  simp only [IntervalDepth.response_eq]
  exact GoodChanges.fixed d Noise (fixed_noise k d h s)

noncomputable def loss (ε e r z₀ : ℝ) :=
  (2^rounds k-1)*ε + (tail k + 2^rounds k * (r + (2^rounds k-1)*(e+z₀)))

theorem compare (h : Joint k d D B) {ε e : ℝ}
    (he : ∀ v, |step d (profile k χ D) v| ≤ ε) (hb : ∀ v, |step d (profile k χ B) v| ≤ e) :
    adv D ≤ loss k ε e (positive k χ B) (negative k χ B) := by
  rw [StoredDifferences.original]
  have ht := GoodChanges.estimate d (transfer k χ d h) he (shift_le k χ d hb) 0
  rw [value] at ht
  exact ht

end

theorem small {ε e r z : ℕ → ℝ}
    (he : negligible (fun i ↦ ENNReal.ofReal (ε i)))
    (hb : negligible (fun i ↦ ENNReal.ofReal (e i)))
    (hr : negligible (fun i ↦ ENNReal.ofReal (r i)))
    (hz : negligible (fun i ↦ ENNReal.ofReal (z i))) :
    negligible (fun i ↦ ENNReal.ofReal (loss i (ε i) (e i) (r i) (z i))) :=
  negligible_ofReal_add (PairMass.penalty he)
    (negligible_ofReal_add PairCertificates.tail_small
      (PairMass.repetitions (negligible_ofReal_add hr
        (PairMass.penalty (negligible_ofReal_add hb hz)))))

def Rare (χ : ∀ k, ProbComp (ZMod (modulus k))) (B : ∀ k, ViewObserver k) : Prop :=
  negligible (fun i ↦ ENNReal.ofReal (positive i (χ i) (B i))) ∧
  negligible (fun i ↦ ENNReal.ofReal (negative i (χ i) (B i)))

/-! ## Joint tests of the decision and the exceptional set -/

section

open StoredDifferences (profile)

variable (k : ℕ)
local notation "N" => dimension k
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k
variable (χ : ProbComp (ZMod (modulus k)))
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) χ

local notation "out" => PairBalance.test k

variable {V : Type} (E : Correction.Affine.Body k → Correction.Affine.Body k → Prop)
  (detail : Correction.Affine.Body k → (Fin (dimension k) × Fin (dimension k)) → V)

def Certified (r : ℕ) (D B : O) :=
  ∀ A : Mask, On E detail (fun y ↦ out B (A,y) < 1) r (fun y ↦ out D (A,y))

def Determines (r : ℕ) (D B : O) :=
  ∀ A : Mask, ReadsOn E detail (fun y ↦ out B (A,y) < 1) r (fun y ↦ out D (A,y))

def MixtureOn (r : ℕ) (D B : O) :=
  ∀ A : Mask, ∃ (I : Type) (_ : Fintype I) (μ : ProbComp I) (P : I → Y → Prop)
      (F G : I → Y → ℝ),
    (∀ i, On E detail (P i) r (F i)) ∧ (∀ i, Covers (P i) (G i)) ∧ (∀ i y, |F i y| ≤ 1) ∧
    (∀ v, out D (A,v) = expectation μ (fun i ↦ F i v)) ∧
    (∀ v, out B (A,v) = expectation μ (fun i ↦ G i v))

variable {D B : ViewObserver k} {r : ℕ}

theorem certified (hd : Determines k E detail r D B) : Certified k E detail r D B :=
  fun A ↦ fractional E detail (hd A)

theorem mix (hd : Certified k E detail r D B) : MixtureOn k E detail r D B := by
  intro A
  refine ⟨Unit,inferInstance,pure (),fun _ y ↦ out B (A,y) < 1,fun _ y ↦ out D (A,y),
    fun _ y ↦ out B (A,y),fun _ ↦ hd A,?_,fun _ v ↦ DigitSlice.unit k D (A,v),?_,?_⟩
  · exact fun _ _ ↦ ⟨ENNReal.toReal_nonneg,le_of_not_gt⟩
  · exact fun v ↦ (expectation_const _ _).symm
  exact fun v ↦ (expectation_const _ _).symm

variable {J : Type} [Fintype J] [Nonempty J] (H : Finset (Fin (dimension k)))
  (d : Equiv.Perm (Fin (dimension k)) × J → Correction.Affine.Body k)

theorem joint (ha : Admits E detail (event H J) d) (hr : Room N H.card r (band k))
    (hc : MixtureOn k E detail r D B) : Joint k d D B := by
  intro A
  obtain ⟨I,hI,μ,P,F,G,hf,hg,hb,he,h⟩ := hc A
  have hx (i : I) : Controlled d (rounds k) (tail k) (F i) (G i) :=
    contract H J E detail d ha k (BlockChance.large k) hr (hf i) (hg i) (hb i)
  simp only [he,h]
  exact GoodChanges.fixed d μ hx

theorem finite (ha : Admits E detail (event H J) d) (hr : Room N H.card r (band k))
    (hc : MixtureOn k E detail r D B) {ε e : ℝ}
    (he : ∀ v, |step d (profile k χ D) v| ≤ ε) (hb : ∀ v, |step d (profile k χ B) v| ≤ e) :
    adv D ≤ loss k ε e (positive k χ B) (negative k χ B) :=
  compare k χ d (joint k E detail H d ha hr hc) he hb

end

end FormalProof4FHE.LWE.GSWOneCircular.GameCertificates
