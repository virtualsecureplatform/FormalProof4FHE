import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingFamily

/-! # An equivalent covering problem with no random mask quantifier -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

theorem cover_score {m : ℕ} (p B : ℕ) (U : Fin m → Pad k)
    (hu : covers k f p B U) (s : Secret k) :
    1 ≤ ((m:ℝ)*p) * score k f s := by
  have hz : Small k B 0 := by
    intro j
    simpa using (TFHE.NoiseBounds.centeredRepr_natCast_natAbs_le (q := modulus k) 0).trans
      (Nat.zero_le B)
  have he (C : Pad k) :
      1 ≤ ∑ i, (p:ℝ)*localScore k f s (U i+C) 0 := by
    obtain ⟨i,hi⟩ := hu s C
    exact (hi 0 hz).trans (Finset.single_le_sum (f := fun i ↦
      (p:ℝ)*localScore k f s (U i+C) 0) (fun j _ ↦
        mul_nonneg (Nat.cast_nonneg _) (local_bounds k f s (U j+C) 0).1) (Finset.mem_univ i))
  have ht (i : Fin m) : (𝔼 C : Pad k, (p:ℝ)*localScore k f s (U i+C) 0) =
      (p:ℝ)*score k f s := by
    rw [← Finset.mul_expect,← mean_local]
    exact congrArg ((p:ℝ)*·) (Fintype.expect_equiv (Equiv.addLeft (U i)) _ _ (fun _ ↦ rfl))
  have hh := Finset.expect_le_expect (s := Finset.univ) (fun C _ ↦ he C)
  simp only [Finset.expect_const Finset.univ_nonempty,Finset.expect_sum_comm,ht,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at hh
  exact hh

theorem pool_exists (hk : 1 ≤ k) (p B : ℕ)
    (hs : ∀ s, 3 ≤ (p:ℝ) * score k f s) (ht : (p:ℝ) * tax k B ≤ 1) :
    ∃ U : Fin (p*(maskBits k+k)) → Pad k, covers k f p B U := by
  by_contra! hn
  have hh := simultaneous k f p B hs ht
  simp only [failure,hn,ite_false,Finset.expect_const Finset.univ_nonempty] at hh
  exact (pow_lt_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num) (by omega : k ≠ 0)).not_ge hh

def UniversalPool (Q : Polynomial ℕ) :=
  ∃ (L P : Polynomial ℕ) (F : ∀ i, Guess i), (∀ i, Fits i (F i) (L.eval i)) ∧
    ∃ᶠ i in atTop, ∃ U : Fin ((poolSize P).eval i) → Pad i,
      covers i (F i) (P.eval i) (tolerance Q i) U

attribute [local irreducible] score in
theorem circular_iff_no_pool (hl : Hard dimension) (Q : Polynomial ℕ) :
    Circular ↔ ¬UniversalPool Q := by
  constructor
  · rintro hc ⟨L,P,F,hf,hp⟩
    obtain ⟨s,hs⟩ := (Worst.circular_iff hl).mp hc L F hf
    obtain ⟨i,⟨U,hu⟩,hi⟩ := (hp.and_eventually (eventually_small (scaled (poolSize P * P) hs))).exists
    rw [Polynomial.eval_mul,Nat.cast_mul] at hi
    exact hi.not_ge (cover_score i (F i) _ _ U hu (s i))
  intro h
  by_contra hn
  obtain ⟨L,F,d,hf,hu⟩ := (circular_failure_iff hl).mp hn
  let P : Polynomial ℕ := 3 * (Polynomial.X+1)^d
  apply h
  refine ⟨L,P,F,hf,?_⟩
  have ht : ∀ᶠ i : ℕ in atTop, ((P.eval i : ℕ):ℝ) * tax i (tolerance Q i) < 1 :=
    eventually_small (scaled P (Mask.Transport.Flood.loss_negligible (tolerance Q) Q
      (fun _ ↦ le_rfl)))
  apply (hu.and_eventually ((eventually_ge_atTop 1).and ht)).mono
  rintro i ⟨hs,hi,he⟩
  rw [pool_eval]
  apply pool_exists i (F i) hi _ _ _ he.le
  intro s
  simp only [P,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one,mul_assoc]
  linarith only [hs s]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
