import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveAdaptiveVariance

/-! # Plans chosen from exponentially many deficiency sets after seeing the public code -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Adaptive
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Lossy (check noise small flood)

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "MP" => matrixMaskProblem N D M (narrow k)
local notation "Z" => matrixErrorSampler N M (narrow k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

open scoped Classical
open LeftoverHash
open Correction.Affine.Rigidity.Public (swap)
local notation "V" => Fin D → R
local notation "err" => ProbComp.sampleIID M (fresh k)
local notation "I" => publicOnly k
local notation "ε" => (1/2:ℝ)^k
local notation "code" => (fun (C : CType) (s : Secret k) ↦ (binaryEmbed s ᵥ* C))

private theorem general (q n l : ℕ) [NeZero q] :
    IsTwoUniversal (Matrix (Fin n) (Fin l) (ZMod q)) (Fin n → Bool) (Fin l → ZMod q)
      (fun C s ↦ binaryEmbed s ᵥ* C) := by
  have hu := Sketch.universal (q := q) (m := l) (n := n)
    (AddMonoidHom.id (Fin l → ZMod q)) (fun _ ↦ 0) (fun x ↦ ⟨x,rfl⟩)
  unfold Sketch.hash at hu
  simpa only [add_zero,AddMonoidHom.id_apply] using! hu

theorem universal : IsTwoUniversal CType (Secret k) (Fin D → R) code :=
  general (modulus k) N D

variable {T : Type} [Fintype T] {r : ℕ} (W : T → Plan k r)

noncomputable def blocked (j : Fin M) (t : T) : Finset (Secret k) :=
  Finset.univ.filter (deficient (W t j))

def Menu := ∀ j, (Finset.univ.image (blocked k W j)).card ≤ 2^(scale k ^ 5 - k)

theorem room : scale k ^ 5 + k ≤ N ∧ k ≤ scale k ^ 5 := by
  have hn : N = 2 * scale k ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  have hh : scale k ^ 1 ≤ scale k ^ 5 := Nat.pow_le_pow_right (by unfold scale; omega) (by decide)
  rw [pow_one] at hh
  unfold scale at *
  omega

theorem small_fraction (a : ℕ) (ha : a+k ≤ N) :
    (2:ℝ)^a / Fintype.card (Secret k) ≤ ε := by
  simp only [Secret,Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat,div_pow,one_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) ha

variable (t : Matrix (Fin (dimension k)) (Fin (size k)) (ZMod (modulus k)) →
    (Fin (size k) → ZMod (modulus k)) → T)

set_option maxHeartbeats 800000 in
theorem blocked_bound (hr : r+k ≤ N) (hm : Menu k W) (j : Fin M) :
    (expectation ($ᵗ CType) fun C ↦ expectation ($ᵗ Secret k) fun s ↦
      if s ∈ blocked k W j (t C (code C s)) then (1:ℝ) else 0) ≤ 3 * ε := by
  have hc (A) (ha : A ∈ Finset.univ.image (blocked k W j)) : (A.card:ℝ) ≤ 2^r := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    have hq : ∃ d, modulus k = 2^d := by unfold modulus; exact ⟨_,rfl⟩
    exact_mod_cast (show (blocked k W j x).card ≤ 2^r from deficient_card hq (W x j))
  refine (chosen code (universal k) (Finset.univ.image (blocked k W j)) (fun C y ↦ blocked k W j (t C y))
    (fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)) (2^r) (by positivity) hc).trans ?_
  have hn : N = 2 * scale k ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  rw [hash_card,add_div,mul_div_assoc]
  have he := small_fraction k (scale k ^ 5 - k + scale k ^ 5) (by have := (room k).2; omega)
  rw [pow_add] at he
  have hu : ((Finset.univ.image (blocked k W j)).card : ℝ) ≤ 2^(scale k ^ 5 - k) := by
    exact_mod_cast hm j
  push_cast
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (small_fraction k r hr)
    (by norm_num : (0:ℝ) ≤ 2)) ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity)).trans he)) ?_
  exact le_of_eq (by ring)


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Adaptive
