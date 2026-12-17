import FormalProof4FHE.LWE.GSWOneCircularStoredParityLiftCycleProbeWalsh

/-! # Products of sparse Walsh expansions of the agreement score -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "K" => real (native k) N (publicSamples k) (fresh k)
local notation "U" => ideal (native k) N (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
local notation "AType" => Mask k
local notation "Z" => zero (native k) N (publicSamples k) (fresh k)
local notation "noise" => ProbComp.sampleIID M (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "R" => ZMod (modulus k)
local notation "W" => (2 : ZMod (modulus k)) ^ cutoff k


local notation "E" => allBits k
local notation "sig" => Triangle.signal (q := modulus k) 0
local notation "V" => Vertices k
local notation "Piv" => Edges k

local notation "I" => Fin (dimension k)
local notation "entry" => Orbit.scalar (allBits k)

local notation "J" => Triangle.Index (dimension k)


attribute [local instance] dim_ne
local notation "T" => direction k
local notation "nSq" => (dimension k * dimension k : ℕ)

open IntervalCover.Circuit IntervalCover.Circuit.Gates.Validation
open IntervalCover.Circuit.Gates.Decode
variable (D : ViewObserver k)

local notation "μ" => path (direction k) (duration.eval k)
variable (i : Fin (dimension k)) (idx : ∀ j, Fin (dimension j)) (O : ∀ j, ViewObserver j)
    (hl : Hard dimension) (B : Polynomial ℕ) (ho : Small O B)

variable (m : ℕ)
local notation "Arr" => Fin m → Edges k
local notation "ν" => ProbComp.sampleIID m μ

variable (r : ℕ)
local notation "X" => Sample k
local notation "Y" => Edges k
local notation "𝒯" => target k
local notation "LeftFn" => Sample k → Edges k → Fin r → ℝ
local notation "RightFn" => Edges k → Fin r → ℝ

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (f : Guess k) (S : Finset (Fin (dimension k)))


open Affine.Digits
local notation "src" => Correction.source k
local notation "blind" => ($ᵗ Secret k)
variable (plan : Feedback.Plan k)

abbrev Menu (k : ℕ) := Finset (Finset (Fin (dimension k)))

inductive SupportedBy (A : Menu k) : (Secret k → ℝ) → Prop where
  | atom (s : Finset (Fin (dimension k))) (hs : s ∈ A) : SupportedBy A (wave k s)
  | add {h g} : SupportedBy A h → SupportedBy A g → SupportedBy A (fun t ↦ h t + g t)
  | scale (c : ℝ) {h} : SupportedBy A h → SupportedBy A (fun t ↦ c * h t)
  | zero : SupportedBy A (fun _ ↦ 0)

variable (A C : Menu k)

def fuse : Menu k := (A ×ˢ C).image fun p ↦ oddSet k p.1 p.2

theorem fuse_size : (fuse k A C).card ≤ A.card * C.card :=
  Finset.card_image_le.trans (by rw [Finset.card_product])

theorem fuse_width (l r' : ℕ) (ha : ∀ a ∈ A, a.card ≤ l) (hc : ∀ c ∈ C, c.card ≤ r') :
    ∀ s ∈ fuse k A C, s.card ≤ l+r' := by
  intro s hs
  obtain ⟨⟨a,c⟩,h,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨ha',hc'⟩ := Finset.mem_product.mp h
  exact (odd_size k a c).trans (Nat.add_le_add (ha _ ha') (hc _ hc'))

theorem support_wave_mul {g : Secret k → ℝ} (hs : S ∈ A) (hg : SupportedBy k C g) :
    SupportedBy k (fuse k A C) (fun t ↦ wave k S t * g t) := by
  induction hg with
  | atom a ha =>
    simp_rw [wave_cross]
    exact .atom _ (Finset.mem_image.mpr ⟨(S,a),Finset.mem_product.mpr ⟨hs,ha⟩,rfl⟩)
  | add _ _ ih ig =>
    simp_rw [mul_add]
    exact .add ih ig
  | scale c _ ih =>
    simp_rw [mul_left_comm (wave k S _) c]
    exact .scale _ ih
  | zero => simp only [mul_zero]; exact .zero

theorem support_mul {h g : Secret k → ℝ} (hh : SupportedBy k A h) (hg : SupportedBy k C g) :
    SupportedBy k (fuse k A C) (fun t ↦ h t * g t) := by
  induction hh with
  | atom a ha => exact support_wave_mul k a A C ha hg
  | add _ _ ih ig =>
    simp_rw [add_mul]
    exact .add ih ig
  | scale c _ ih =>
    simp_rw [mul_assoc]
    exact .scale _ ih
  | zero => simp only [zero_mul]; exact .zero

def iterMenu : ℕ → Menu k
  | 0 => {∅}
  | d+1 => fuse k (iterMenu d) A

theorem iter_size (d : ℕ) : (iterMenu k A d).card ≤ A.card^d := by
  induction d with
  | zero => simp [iterMenu]
  | succ d ih =>
    rw [iterMenu,pow_succ]
    exact (fuse_size _ _ _).trans (Nat.mul_le_mul_right _ ih)

theorem iter_width (l : ℕ) (h : ∀ a ∈ A, a.card ≤ l) (d : ℕ) :
    ∀ a ∈ iterMenu k A d, a.card ≤ d*l := by
  induction d with
  | zero => simp [iterMenu]
  | succ d ih =>
    rw [iterMenu,Nat.succ_mul]
    exact fuse_width _ _ _ _ _ ih h

theorem support_pow {h : Secret k → ℝ} (hh : SupportedBy k A h) (d : ℕ) :
    SupportedBy k (iterMenu k A d) (fun t ↦ h t ^ d) := by
  induction d with
  | zero =>
    have ht : SupportedBy k (iterMenu k A 0) (wave k ∅) := .atom ∅ (by simp [iterMenu])
    rw [show wave k ∅ = fun _ ↦ 1 by funext t; simp [wave]] at ht
    simpa only [pow_zero] using ht
  | succ d ih =>
    simp_rw [pow_succ,iterMenu]
    exact support_mul k _ _ ih hh

theorem support_fix (freq : Fin m → Finset (Fin (dimension k)))
    (hi : Function.Injective freq) (ha : ∀ a ∈ A, ∃ i, freq i = a)
    {h : Secret k → ℝ} (hh : SupportedBy k A h) :
    applyProbe k m (kernelTerm k m freq) h = h := by
  induction hh with
  | atom a h =>
    obtain ⟨i,rfl⟩ := ha a h
    exact wave_recovered k m freq hi i
  | add _ _ ih ig =>
    funext s
    simpa only [applyProbe,mul_add,expectation_add] using
      congrArg₂ (· + ·) (congrFun ih s) (congrFun ig s)
  | scale c _ ih =>
    funext s
    simp only [applyProbe,mul_left_comm _ c,expectation_const_mul]
    exact congrArg (c * ·) (congrFun ih s)
  | zero => funext s; simp [applyProbe,expectation_const]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
