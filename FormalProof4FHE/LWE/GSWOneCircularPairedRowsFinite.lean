import FormalProof4FHE.LWE.GSWOneCircularPairedRowsTest

/-! # A finite comparison of complete paired samples under one or two secrets -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedRows

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open NativeBias (uniform_average iid_average coins columns row replace)
open Restriction (Masks)
open Sketch (accept)
open BoundedMoment
open Extrapolate (score)
open HelperEntropy (exchange)
open StoredParity.Circuit.Correction.Affine.Lossy.Gates (dotCost rowCost linear shifted)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open PairedCompression (embed SmallEntries)

/-! ## Replacing the uniform masks while retaining both noisy linear responses -/

section

variable {n d q m w : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Box" => Fin n → Masks q n m
local notation "Long" => Fin ((n+1)*m) → ZMod q
local notation "Reader" => BatchTranscript (ZMod q) n ((n+1)*m) ×
  BatchTranscript (ZMod q) n ((n+1)*m) → ProbComp Bool
local notation "IID" => ProbComp.sampleIID ((n+1)*m)
open PairedCompression
local notation "Out" => NativeCoupled.joint (batch q n ((n+1)*m) w)
open StoredParity.Circuit.Correction.Worst.Padding.Amplify (swapE)

theorem pass {X : Type} [Fintype X] (μ : ProbComp X) (η : ProbComp Q)
    (J : X → (Long) → (Long) → ℝ) :
    noiseMean η (fun e f ↦ expectation μ (fun x ↦ J x e f)) =
      expectation μ (fun x ↦ noiseMean η (J x)) := by
  simp only [noiseMean,swapE (IID η) μ]

theorem pass_average {X : Type} [Fintype X] [SampleableType X] (η : ProbComp Q)
    (J : X → (Long) → (Long) → ℝ) :
    noiseMean η (fun e f ↦ 𝔼 x, J x e f) = 𝔼 x, noiseMean η (J x) := by
  simp only [noiseMean,exchange]

noncomputable def compressed (d : ℕ) (χ η : ProbComp Q) (E : Box)
    (F : Reader) (s t : K) :=
  expectation (ProbComp.sampleIID n (coins d ((n+1)*m) χ)) fun y ↦
    𝔼 a : Masks q d m, expectation (ProbComp.sampleIID n (coins d ((d+1)*m) χ)) fun x ↦
      𝔼 H, fixed η E F H a (factor y) (errors x) (errors y) s t

theorem mask_bound (hq : q = 2^w) (χ η : ProbComp Q) (E : Box) (F : Reader)
    (s t : K) {p : ℕ} (hf : Mixture Out F p) {δ : ℝ}
    (h₁ : SingleBound χ d ((d+1)*m) w (circuitCost n d m w + p) δ)
    (h₂ : SingleBound χ d ((n+1)*m) w (circuitCost n d m w + p) δ) :
    |compressed d χ η E F s t - NativeCoupled.sample η E F s t| ≤ n*δ + n*δ := by
  have h : |noiseMean η (fun e f ↦ reduced d χ (view E F s t e f)) -
      noiseMean η (fun e f ↦ genuine (view E F s t e f))| ≤ n*δ+n*δ :=
    iid_average _ _ _ fun f _ ↦ iid_average _ _ _ fun e _ ↦ mask_security hq χ E F s t e f hf h₁ h₂
  rw [ordinary]
  simp only [reduced_eq,genuine,Function.comp_apply,pass,pass_average] at h
  exact h

end

/-! ## Two ordinary LWE bounds suffice for the paired comparison with a short label -/

section

variable {n d q m w : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Box" => Fin n → Masks q n m
local notation "Reader" => BatchTranscript (ZMod q) n ((n+1)*m) ×
  BatchTranscript (ZMod q) n ((n+1)*m) → ProbComp Bool
local notation "Seeds" => Masks q d ((d+1)*m)
open PairedCompression
local notation "mag" => LatticeCrypto.centeredRepr
local notation "Out" => NativeCoupled.joint (batch q n ((n+1)*m) w)
open StoredParity.Circuit.Correction.Worst.Padding.Amplify (swapE)
local notation "intv" => UniformInterval.sample q
variable {L : Type} [Fintype L] (k : ℕ)

theorem average {S X : Type} [Fintype S] [Fintype X] [Nonempty X]
    (J : S → S → X → ℝ) {b : ℝ}
    (h : ∀ x, |(𝔼 s, J s s x) - 𝔼 s, 𝔼 t, J s t x| ≤ b) :
    |(𝔼 s, 𝔼 x, J s s x) - 𝔼 s, 𝔼 t, 𝔼 x, J s t x| ≤ b := by
  have he (s : S) : (𝔼 t, 𝔼 x, J s t x) = 𝔼 x, 𝔼 t, J s t x := Finset.expect_comm _ _ _
  simp_rw [he]
  rw [Finset.expect_comm]
  have hh : (𝔼 s, 𝔼 x, 𝔼 t, J s t x) = 𝔼 x, 𝔼 s, 𝔼 t, J s t x := Finset.expect_comm _ _ _
  rw [hh]
  exact uniform_average _ _ h

theorem change (χ : ProbComp Q) (r t p : ℕ) (E : Box) (F : Reader)
    (hp : ∀ v ∈ support χ, (mag v).natAbs ≤ p)
    (z : K → L) (hz : Covers E F z)
    (hc : Fintype.card L * (n+1)^d * q^d * 2^(2*k) ≤ 2^n) :
    |(𝔼 s, compressed d χ (intv r t) E F s s) -
      𝔼 s, 𝔼 u, compressed d χ (intv r t) E F s u| ≤ switchCost k n d m r t p := by
  simp only [compressed,← exchange]
  refine iid_average _ _ _ fun y hy ↦ iid_average _ _ _ fun x hx ↦ ?_
  refine average (fun s u a ↦ 𝔼 H : Seeds,
    fixed (intv r t) E F H a (factor y) (errors x) (errors y) s u) fun a ↦ ?_
  refine average (fun s u H ↦
    fixed (intv r t) E F H a (factor y) (errors x) (errors y) s u) fun H ↦ ?_
  exact fixed_bound k r t p E F H a _ _ _ (error_bound χ hp x hx)
    (error_bound χ hp y hy) z hz hc

theorem finite (hq : q = 2^w) (χ : ProbComp Q) (r t p : ℕ) (E : Box) (F : Reader)
    (hp : ∀ v ∈ support χ, (mag v).natAbs ≤ p)
    (z : K → L) (hz : Covers E F z)
    (hc : Fintype.card L * (n+1)^d * q^d * 2^(2*k) ≤ 2^n)
    {b : ℕ} (hf : Mixture Out F b) {δ : ℝ}
    (h₁ : SingleBound χ d ((d+1)*m) w (circuitCost n d m w + b) δ)
    (h₂ : SingleBound χ d ((n+1)*m) w (circuitCost n d m w + b) δ) :
    |(𝔼 s, NativeCoupled.sample (intv r t) E F s s) -
      𝔼 u, 𝔼 s, NativeCoupled.sample (intv r t) E F s u| ≤
      (n*δ + n*δ) + switchCost k n d m r t p + (n*δ + n*δ) := by
  have hm (s u : K) := mask_bound hq χ (intv r t) E F s u hf h₁ h₂
  rw [Finset.expect_comm]
  refine (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add ?_ (change k χ r t p E F hp z hz hc))) ?_)
  · rw [abs_sub_comm]
    exact uniform_average _ _ fun s ↦ hm s s
  exact uniform_average _ _ fun s ↦ uniform_average _ _ (hm s)

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedRows
