import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationNativeSolver

/-! # Checking a full-view proposal against an independent projection -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
open Disclosure.Selective.Counts
open Correction.Affine.Rigidity.Public (swap)
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

local notation "key" => fixedRealView (p := pub) (native k) (fresh k)
local notation "J" => Option (Fin N) × Fin M
variable (s : Secret k)

def offset (a : Fin pub) (u : Secret k) : Seeds k :=
  fun l j ↦ if l = a ∧ u j then 1 else 0

theorem offset_eq (z : Fin pub → R) (H : Seeds k) (a : Fin pub) (u : Secret k) (j : Fin N) :
    ((Matrix.of (H + offset k a u))ᵀ *ᵥ z) j =
      ((Matrix.of H)ᵀ *ᵥ z) j + if u j then z a else 0 := by
  cases hu : u j <;> simp [mulVec,dotProduct,offset,hu,add_mul,Finset.sum_add_distrib]

theorem collision (z : Fin pub → R) (hz : z ≠ 0) :
    (expectation ($ᵗ Seeds k) fun H ↦
      if (Matrix.of H)ᵀ *ᵥ z = 0 then (1:ℝ) else 0) ≤ (1/2:ℝ)^N := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hz
  change z a ≠ 0 at ha
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  let P := fun H : Seeds k ↦ (Matrix.of H)ᵀ *ᵥ z = 0
  let f := fun H ↦ if P H then (1:ℝ) else 0
  have ht (u) : (𝔼 H, f (H + offset k a u)) = 𝔼 H, f H :=
    Fintype.expect_equiv (Equiv.addRight (offset k a u)) _ _ fun _ ↦ rfl
  change (𝔼 H, f H) ≤ _
  have hav : (𝔼 H, f H) = 𝔼 u, 𝔼 H, f (H + offset k a u) := by
    simp only [ht,Finset.expect_const Finset.univ_nonempty]
  rw [hav,Finset.expect_comm]
  conv_rhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := Seeds k)) ((1/2:ℝ)^N)]
  refine Finset.expect_le_expect fun H _ ↦ ?_
  by_cases h : ∃ u, P (H + offset k a u)
  · obtain ⟨w,hw⟩ := h
    refine le_trans (b := 𝔼 u : Secret k, if u = w then (1:ℝ) else 0) ?_ ?_
    · refine Finset.expect_le_expect fun u _ ↦ ?_
      unfold f
      split
      next hu =>
        have he : u = w := by
          funext j
          have e := congrFun (hu.trans hw.symm) j
          rw [offset_eq,offset_eq,add_right_inj] at e
          cases h₁ : u j <;> cases h₂ : w j <;>
            simp [h₁,h₂,ha,Ne.symm ha] at e ⊢
        rw [ite_eq_left he]
      split <;> norm_num
    rw [Fintype.expect_eq_sum_div_card]
    simp [Secret,Bits,one_div]
  push Not at h
  simp only [f,ite_eq_right (h _),Finset.expect_const Finset.univ_nonempty]
  positivity

noncomputable def check (X : Batch k) (y : System.Vec k) :=
  expectation ($ᵗ Seeds k) fun H ↦ if solves k (challenge k H X) y then (1:ℝ) else 0

theorem check_bounds (X : Batch k) (y : System.Vec k) :
    check k X y ∈ Set.Icc (if System.validVec k X y then (1:ℝ) else 0)
      ((if System.validVec k X y then (1:ℝ) else 0) + (1/2:ℝ)^N) := by
  by_cases h : System.validVec k X y
  · simp only [check,ite_eq_left h,ite_eq_left (preserve k _ X y h),expectation_const]
    exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
  rw [ite_eq_right h,zero_add]
  refine ⟨(event_range ($ᵗ Seeds k) (fun H ↦ solves k (challenge k H X) y)).1,?_⟩
  by_cases hz : System.table k X *ᵥ y = 0
  · have hn (H) : ¬solves k (challenge k H X) y := fun he ↦ h ⟨he.1,he.2.1,hz⟩
    simp only [check,ite_eq_right (hn _),expectation_const]
    positivity
  refine le_trans ?_ (collision k _ hz)
  apply Span.mono_E
  intro H
  split
  next he =>
    have hu := he.2.2
    rw [projection_eq,← Matrix.mulVec_mulVec] at hu
    rw [ite_eq_left hu]
  split <;> norm_num


noncomputable def fullRate (G : System.Algorithm k) :=
  expectation (real (native k) N pub (fresh k)) fun v ↦ check k (raw k v) (G v)

theorem full_bounds (G : System.Algorithm k) :
    fullRate k G ∈ Set.Icc (System.success k G) (System.success k G + (1/2:ℝ)^k) := by
  refine ⟨Span.mono_E _ (fun v ↦ (check_bounds k (raw k v) (G v)).1),?_⟩
  unfold System.success
  rw [← expectation_const (real (native k) N pub (fresh k)) ((1/2:ℝ)^k),← expectation_add]
  apply Span.mono_E
  intro v
  refine (check_bounds k (raw k v) (G v)).2.trans (add_le_add_right ?_ _)
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  have ht : scale k ^ 1 ≤ scale k ^ 5 :=
    Nat.pow_le_pow_right (by unfold scale; omega) (by decide)
  rw [pow_one] at ht
  unfold scale at *
  omega

def FullHard :=
  ∀ (B : Polynomial ℕ) (G : ∀ n, System.Algorithm n),
    (∀ n, System.FitsAll n (G n) (B.eval n)) →
    negligible (fun n ↦ ENNReal.ofReal (fullRate n (G n)))

theorem circular_iff_full (hl : Hard dimension) : Circular ↔ FullHard := by
  rw [System.circular_iff_system hl]
  constructor
  · intro h B G hg
    exact negligible_of_le (fun n ↦ ENNReal.ofReal_le_ofReal (full_bounds n (G n)).2)
      (negligible_ofReal_add (h B G hg) DiscreteGaussianTail.half_pow_negligible)
  intro h B G hg
  exact negligible_of_le (fun n ↦ ENNReal.ofReal_le_ofReal (full_bounds n (G n)).1) (h B G hg)


open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

/-- The two experiments check the same short-kernel predicate. The assisted
solver may use the projection and need not return the original proposal. -/
def Transfer :=
  ∀ (B : Polynomial ℕ) (G : ∀ n, System.Algorithm n),
    (∀ n, System.FitsAll n (G n) (B.eval n)) →
    ∃ (P Q : Polynomial ℕ) (F : ∀ n, Assisted n) (δ : ℕ → ℝ),
      (∀ n u o, fits n (F n u o) (P.eval n)) ∧
      negligible (fun n ↦ ENNReal.ofReal (δ n)) ∧
      ∀ᶠ n in Filter.atTop, fullRate n (G n) ≤
        ((Q.eval n : ℕ) : ℝ) * assistedRate n (F n) + δ n

theorem ordinary_of_failure (hl : Hard dimension) (ht : Transfer) (hc : ¬Circular) :
    ∃ (P : Polynomial ℕ) (T : ∀ n, Solver n),
      (∀ n, fits n (T n) (P.eval n)) ∧
      ¬negligible (fun n ↦ ENNReal.ofReal (score n (T n))) := by
  by_contra! h
  apply hc
  apply (circular_iff_full hl).mpr
  intro B G hg
  obtain ⟨P,Q,F,δ,hf,hd,hr⟩ := ht B G hg
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (scaled Q (assisted_secure h P F hf)) hd)
  filter_upwards [hr] with n hn
  exact ENNReal.ofReal_le_ofReal hn

theorem circular_of_transfer (hl : Hard dimension) (hs : HardSIS) (ht : Transfer) : Circular := by
  by_contra hc
  obtain ⟨P,T,hg,hn⟩ := ordinary_of_failure hl ht hc
  exact hn (hs P T hg)


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS
