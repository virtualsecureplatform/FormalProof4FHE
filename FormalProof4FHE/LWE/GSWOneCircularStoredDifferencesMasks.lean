import FormalProof4FHE.LWE.GSWOneCircularPairCertificatesBounds

/-! # Repeated differences and the complete stored GSW key -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredDifferences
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

open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open BlockChance (Room)

open PairCertificates (Fractional Reads Admits event tail)
open RareShift (step)

/-! ## Transferring the difference bound through all randomness of the GSW key -/

section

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

noncomputable def profile (D : O) (v : Y) :=
  𝔼 s, (adj D s (sig s + v) - adj D s 0)

theorem original (D : O) : adv D = |profile k χ D 0| := by
  change |score (GSWOneCircular.real (native k) N pub χ) D -
    score (GSWOneCircular.zero (native k) N pub χ) D| = _
  rw [IntervalDepth.real_law,IntervalDepth.zero_law,← Finset.expect_sub_distrib]
  simp only [IntervalDepth.real_signal,profile,add_zero]
  rfl

def Controlled (b : ℝ) (D : O) :=
  ∃ p : Mask → ℝ, (𝔼 A, p A) ≤ b ∧ ∀ A, Bound d (rounds k) (p A) (fun y ↦ out D (A,y))

omit [Nonempty J] in
theorem fixed_noise {D : O} {b : ℝ} (hd : Controlled k d b D) (s : Ks) (y : Y) :
    Bound d (rounds k) b (fun v ↦ 𝔼 A, out D (A,binaryEmbed s ᵥ* A + (sig s + v) + y)) := by
  obtain ⟨p,hp,h⟩ := hd
  let F (A : Mask) (v : Y) := out D (A,binaryEmbed s ᵥ* A + (sig s + v) + y)
  have hx (A : Mask) : Bound d (rounds k) (p A) (F A) := by
    have he : F A = fun v ↦ out D (A,binaryEmbed s ᵥ* A + sig s + y + v) := by
      funext v
      simp only [F,← add_assoc,add_right_comm _ v y]
    rw [he]
    exact LocalChanges.move d (h A) _
  exact LocalChanges.mono d (LocalChanges.average d hx) hp

theorem transfer {D : O} {b : ℝ} (hd : Controlled k d b D) :
    Bound d (rounds k) b (profile k χ D) := by
  apply LocalChanges.uniform
  intro s
  apply LocalChanges.reset d (by unfold rounds; positivity)
  simp only [IntervalDepth.response_eq]
  exact LocalChanges.fixed d Noise (fixed_noise k d hd s)

theorem estimate {D : O} {b ε : ℝ} (hd : Controlled k d b D)
    (he : ∀ v, |step d (profile k χ D) v| ≤ ε) :
    adv D ≤ (2^rounds k - 1)*ε+b := by
  rw [original]
  exact LocalChanges.estimate d (transfer k χ d hd) he 0

end

/-! ## Randomized certificates chosen after seeing every mask bit -/

section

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

def Certified (r : ℕ) (D : O) :=
  ∀ A : Mask, Fractional E detail r (fun v ↦ out D (A,v))

def Determines (r : ℕ) (D : O) :=
  ∀ A : Mask, Reads E detail r (fun v ↦ out D (A,v))

def Mixed (r : ℕ) (δ : ℝ) (D : O) :=
  ∃ e : Mask → ℝ, (𝔼 A, e A) ≤ δ ∧
    ∀ A, ∃ (I : Type) (_ : Fintype I) (μ : ProbComp I) (F : I → Y → ℝ),
      (∀ i, Fractional E detail r (F i)) ∧ (∀ i y, |F i y| ≤ 1) ∧
      ∀ v, |out D (A,v) - expectation μ (fun i ↦ F i v)| ≤ e A

variable {D : ViewObserver k} {r : ℕ} {δ : ℝ}

theorem certified (h : Determines k E detail r D) : Certified k E detail r D :=
  fun A ↦ PairCertificates.fractional E detail (h A)

theorem mixed (h : Certified k E detail r D) : Mixed k E detail r 0 D := by
  refine ⟨fun _ ↦ 0,by simp,fun A ↦
    ⟨Unit,inferInstance,pure (),fun _ v ↦ out D (A,v),fun _ ↦ h A,
      fun _ v ↦ DigitSlice.unit k D (A,v),?_⟩⟩
  intro v
  rw [expectation_const,sub_self,abs_zero]

variable {J : Type} [Fintype J] [Nonempty J] (H : Finset (Fin (dimension k)))
  (d : Equiv.Perm (Fin (dimension k)) × J → Correction.Affine.Body k)

theorem controlled (ha : Admits E detail (event H J) d) (hr : Room N H.card r (band k))
    (hc : Mixed k E detail r δ D) :
    Controlled k d (2^rounds k * δ + tail k) D := by
  obtain ⟨e,he,h⟩ := hc
  refine ⟨fun A ↦ 2^rounds k * e A + tail k,?_,?_⟩
  · rw [Finset.expect_add_distrib,← Finset.mul_expect,Finset.expect_const Finset.univ_nonempty]
    gcongr
  intro A
  obtain ⟨I,hI,μ,F,hf,hb,hm⟩ := h A
  have hx (i : I) : Bound d (rounds k) (tail k) (F i) :=
    PairCertificates.contract H J E detail d ha k (BlockChance.large k) hr (hf i) (hb i)
  exact LocalChanges.perturb d (LocalChanges.fixed d μ hx) hm

theorem finite (ha : Admits E detail (event H J) d) (hr : Room N H.card r (band k))
    (hc : Mixed k E detail r δ D) {ε : ℝ} (he : ∀ v, |step d (profile k χ D) v| ≤ ε) :
    adv D ≤ (2^rounds k-1)*ε + (2^rounds k*δ + tail k) :=
  estimate k χ d (controlled k E detail H d ha hr hc) he

end

theorem negligible_bound {ε δ : ℕ → ℝ}
    (he : negligible (fun k ↦ ENNReal.ofReal (ε k)))
    (hd : negligible (fun k ↦ ENNReal.ofReal (δ k))) :
    negligible (fun k ↦ ENNReal.ofReal
      ((2^rounds k-1)*ε k + (2^rounds k*δ k + tail k))) :=
  negligible_ofReal_add (PairMass.penalty he)
    (negligible_ofReal_add (PairMass.repetitions hd) PairCertificates.tail_small)

end FormalProof4FHE.LWE.GSWOneCircular.StoredDifferences
