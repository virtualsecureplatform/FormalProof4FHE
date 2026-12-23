import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeSpanStability

/-! # Fixing the random probes and compression coefficients -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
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

open Restriction
open Tangent.Clique.Direct.MaskCell.Block
variable {r : ℕ}
local notation "D" => r
local notation "H" => Prediction.Bits (D)
local notation "L" => Prediction.Bits (N-D)
local notation "Z" => batch (modulus k) D M W
local notation "T" => BatchTranscript R D M
local notation "J" => Masks (modulus k) (N-D) M
variable (e : Fin r ⊕ Fin (dimension k - r) ≃ Fin (dimension k))
variable (O : Prediction.Bits (dimension k - r) → View k → Bool)

variable (p : Plan k) (f : Guess k)
local notation "Obs" => PublicTest r k

local notation "target" x:arg => known k e (disclose k e (Prod.fst x))
open Filter

def slots (i r : ℕ) := dimension i - r - i

def covered (a : ℕ) (x : Sample k) :=
  stable (row k e p f x) (target x) a (slots k r)

noncomputable def coverage (a : ℕ) :=
  expectation (source k) fun x ↦ if covered k e p f a x then (1:ℝ) else 0

theorem fixed_probes (a : ℕ) :
    ∃ (X : Fin (a * slots k r) → H) (C : Fin (slots k r) → Prediction.Bits (a * slots k r)),
      coverage k e p f a ≤ 4 * packedRate k e p f X C := by
  let m := slots k r
  let t := a*m
  let Pts := Fin t → H
  let Coins := Fin m → Prediction.Bits t
  let F := fun x : Sample k ↦ detected (row k e p f x) (target x) (m := m) (t := t)
  have hu (x : Sample k) : (if covered k e p f a x then (1:ℝ) else 0) ≤
      4 * (𝔼 X : Pts, 𝔼 C : Coins, F x X C) := by
    split
    next h => exact stable_compress _ _ a m h
    apply mul_nonneg (by norm_num)
    apply Finset.expect_nonneg
    intro X _
    apply Finset.expect_nonneg
    intro C _
    unfold F detected
    split <;> norm_num
  have hh := Span.mono_E (source k) hu
  rw [expectation_const_mul] at hh
  have he :
      (expectation (source k) fun x ↦ 𝔼 X : Pts, 𝔼 C : Coins, F x X C) =
        𝔼 X : Pts, 𝔼 C : Coins, packedRate k e p f X C := by
    simp only [packedRate,expectation,← Finset.mul_expect,Finset.expect_sum_comm,F]
  rw [he] at hh
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image Finset.univ
    (fun z : Pts × Coins ↦ packedRate k e p f z.1 z.2) Finset.univ_nonempty
  exact ⟨z.1,z.2,hh.trans (mul_le_mul_of_nonneg_left
    (Finset.expect_le Finset.univ_nonempty fun X _ ↦
      Finset.expect_le Finset.univ_nonempty fun C _ ↦ hz (X,C) (Finset.mem_univ _)) (by norm_num))⟩

theorem coverage_secure {dim : ℕ → ℕ} (hl : Hard dim)
    (hr : ∀ᶠ i in atTop, i ≤ dimension i - dim i)
    (E : ∀ i, Order (dim i) i) (plan : ∀ i, Plan i)
    (P A : Polynomial ℕ) (F : ∀ i, Guess i)
    (hf : ∀ i j, Builds (StoredParity.Circuit.wires i) {fun v ↦ F i v j} (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (coverage i (E i) (plan i) (F i) (A.eval i))) := by
  choose U C hh using fun i ↦ fixed_probes i (E i) (plan i) (F i) (A.eval i)
  let O := fun i ↦ probeTest i (E i) (plan i) (F i) (U i) (C i)
  have hs (i : ℕ) : slots i (dim i) ≤ dimension i := by unfold slots; omega
  have ht (i : ℕ) : A.eval i * slots i (dim i) ≤ (A*size).eval i := by
    rw [Polynomial.eval_mul,size_eq]
    exact Nat.mul_le_mul_left _ (hs i)
  have h := exposed_secure hl (xorCost P (A*size)) E O
    (fun i ↦ probe_build i _ _ _ _ _ P _ (hf i) (ht i) (hs i))
  have hu := negligible_ofReal_add h DiscreteGaussianTail.half_pow_negligible
  have hv := negligible_ofReal_add hu hu
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hv hv)
  filter_upwards [hr] with i hi
  apply ENNReal.ofReal_le_ofReal
  rw [← two_mul,← two_mul,← mul_assoc,show (2:ℝ)*2 = 4 by norm_num]
  refine (hh i).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [packed_eq]
  refine le_trans ?_ (add_le_add le_rfl (packed_small i (E i) (plan i) (F i)
    (U i) (C i) (by unfold slots; omega)))
  exact sub_le_iff_le_add.mp (le_abs_self _)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.ProbeSpan
