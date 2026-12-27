import FormalProof4FHE.LWE.GSWOneCircularLabelledBlockAverages

/-! # Effects of the second copy at a fixed stored input -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.SummaryPairs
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

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open LabelledBlock (gap)
open PairCertificates (Fractional tail)
open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshCertificates (same detail)
open RareShift (diff)

/-! ## Comparing a family of queries in the two original experiments -/

section

variable {X J : Type} [AddCommGroup X] [Fintype J] (d : J → X)

theorem subtract {t : ℕ} {b : ℝ} {f g : X → ℝ} (hf : Bound d t b f) (hg : Bound d t b g) :
    Bound d t (b+b) (fun v ↦ f v - g v) := by
  have he (n : ℕ) (v : X) :
      (diff d)^[n] (fun y ↦ f y - g y) v = (diff d)^[n] f v - (diff d)^[n] g v := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply',RareShift.diff,Pi.sub_apply,RareShift.step,ih,
        Finset.expect_sub_distrib]
      ring
  intro x
  rw [he]
  exact (abs_sub _ _).trans (add_le_add (hf x) (hg x))

end

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Y" => Correction.Affine.Body k
local notation "pub" => publicSamples k
local notation "χ" => fresh k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

local notation "realKey" => GSWOneCircular.real (native k) N pub χ
local notation "zeroKey" => GSWOneCircular.zero (native k) N pub χ

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

local notation "ViewK" => StoredParity.Circuit.View k
local notation "roll" H:arg => FreshBlockMean.move k (BlockChance.block H)

noncomputable def reaction (x : ViewK) (v : Y) := Sketch.accept (F v x)

theorem unit (x : ViewK) (v : Y) : |reaction k F x v| ≤ 1 := by
  rw [reaction,Sketch.accept,abs_of_nonneg ENNReal.toReal_nonneg]
  apply ENNReal.toReal_le_of_le_ofReal zero_le_one
  rw [ENNReal.ofReal_one]
  exact probOutput_le_one

def Controlled (b : ℝ) := ∀ x : ViewK, Bound (roll T) (rounds k) b (reaction k F x)

theorem average {b : ℝ} (h : Controlled k F T b) (μ : ProbComp ViewK) :
    Bound (roll T) (rounds k) b (fun v ↦ score μ (F v)) := by
  have he (v : Y) : score μ (F v) = expectation μ (fun x ↦ reaction k F x v) :=
    PartialSearch.event _ _
  simp only [he]
  exact LocalChanges.fixed _ μ h

theorem gap_le {b : ℝ} (h : Controlled k F T b) :
    Bound (roll T) (rounds k) (b+b) (gap k F) :=
  subtract _ (average k F T h realKey) (average k F T h zeroKey)

theorem estimate {m : ℕ} {b ε : ℝ} (h : Controlled k F T b)
    (he : LabelledBlock.Bounded k F m ε) (hm : m ≤ T.card) :
    adv (F 0) ≤ (2^rounds k-1)*ε + (b+b) :=
  LocalChanges.estimate _ (gap_le k F T h) (LabelledBlock.mixture k F T he hm) 0

end

/-! ## Combining the response label with local certificates or bounded signed sums -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Y" => Correction.Affine.Body k

local notation "Table" => Fin (dimension k) × Fin (dimension k) → ZMod (modulus k)

local notation "Edge" => Fin (dimension k) × Fin (dimension k)

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

local notation "ViewK" => StoredParity.Circuit.View k
local notation "roll" H:arg => FreshBlockMean.move k (BlockChance.block H)

def Certified (r : ℕ) :=
  ∀ x : ViewK, Fractional (same k) (detail k) r (reaction k F x)

def Determines (r : ℕ) :=
  ∀ (x : ViewK) (v : Y), ∃ V : Finset Edge, V.card ≤ r ∧
    ∀ w : Y, same k v w → PairPaths.Same k V w v → reaction k F x w = reaction k F x v

theorem certified {r : ℕ} (h : Determines k F r) : Certified k F r := by
  intro x
  apply PairCertificates.fractional
  intro v
  obtain ⟨V,hv,he⟩ := h x v
  exact ⟨V,hv,fun y hy hs ↦ he _ hy (FreshCertificates.full k hy hs)⟩

def MixtureOf (r : ℕ) :=
  ∀ x : ViewK, ∃ (I : Type) (_ : Fintype I) (μ : ProbComp I) (f : I → Y → ℝ),
    (∀ i, Fractional (same k) (detail k) r (f i)) ∧ (∀ i v, |f i v| ≤ 1) ∧
    ∀ v, reaction k F x v = expectation μ (fun i ↦ f i v)

theorem of_certified {r : ℕ} (h : Certified k F r) : MixtureOf k F r := by
  intro x
  exact ⟨Unit,inferInstance,pure (),fun _ ↦ reaction k F x,fun _ ↦ h x,fun _ ↦ unit k F x,
    fun _ ↦ (expectation_const _ _).symm⟩

theorem of_mixture {r : ℕ} (hr : BlockChance.Room N T.card r (band k)) (h : MixtureOf k F r) :
    Controlled k F T (tail k) := by
  intro x
  obtain ⟨I,hI,μ,f,hf,hb,hx⟩ := h x
  rw [funext hx]
  exact LocalChanges.fixed (roll T) μ fun i ↦ PairCertificates.contract T Table _ _ _
    (FreshCertificates.admits k T) k (BlockChance.large k) hr (hf i) (hb i)

def Sums (r : ℕ) (B δ : ℝ) :=
  ∀ x : ViewK, BlockChance.Near k r B δ (reaction k F x)

theorem of_sums {r : ℕ} {B δ : ℝ} (hr : BlockChance.Room N T.card r (band k))
    (h : Sums k F r B δ) :
    Controlled k F T (2^rounds k*δ + (2/(band k:ℝ))^rounds k*B) := by
  intro x
  obtain ⟨g,hg,he⟩ := h x
  have hl : 0 < band k := by unfold band; positivity
  exact LocalChanges.perturb _ (RareShift.bound _
    (RareShift.repeated _ hl (BlockChance.rare k hg T hr) _)) he

end

end FormalProof4FHE.LWE.GSWOneCircular.SummaryPairs
