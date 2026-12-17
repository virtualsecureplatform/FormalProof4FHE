import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveBound

/-! # Full columns available before adaptive mask measurements -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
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
variable (I : Fin (count k) → Bool) (f : Guess k)


open IntervalCover.Circuit.Gates (samples)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)
open scoped Classical

theorem hash_card : Fintype.card (Fin D → R) = 2^(scale k ^ 5) := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  unfold modulus size
  rw [← pow_mul,← pow_add]

theorem estimate {U : Type} [Fintype U] {r u : ℕ} (hu : Fintype.card U ≤ 2^u)
    (hr : scale k ^ 5 + u + r + k ≤ N) :
    (Fintype.card ((Fin D → R) × U) : ℝ) * limit k r ≤
      (((samples+1).eval k : ℕ) : ℝ) * (1/2:ℝ)^k := by
  rw [Fintype.card_prod,hash_card,limit,← mul_div_assoc,Polynomial.eval_add,
    Polynomial.eval_one,Nat.cast_add]
  refine le_trans ?_ (ratio k (b := 1) hr)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : (2^(scale k ^ 5) * Fintype.card U) * (M * 2^r + 1) ≤
      M * 2^(scale k ^ 5 + u + r) + 1 * 2^(scale k ^ 5 + u + r) := by
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu)
      (Nat.add_le_add (Nat.le_refl (M*2^r)) (show 1 ≤ 2^r by exact Nat.one_le_pow _ _ (by decide)))) ?_
    rw [pow_add,pow_add]
    exact le_of_eq (by ring)
  exact_mod_cast h

variable {T U : ℕ → Type} [∀ j, Fintype (T j)] [∀ j, Fintype (U j)]
    (J : ∀ j, Fin (count j) → Bool) (r : ℕ → ℕ)
    (obs : ∀ j, Batch j → T j) (G : ∀ j, T j → Plan j (r j))
    (decode : ∀ j, T j → Secret j)
    (hp : ∀ j, partialRead j (J j) (obs j) (G j))
    (B : Polynomial ℕ) (F : ∀ j, Guess j) (hf : ∀ j, Fits j (F j) (B.eval j))
    (hg : ∀ j X, F j (storeTranscript (native j) (n := dimension j) (p := publicSamples j) X) =
      decode j (obs j X))

include hp hf hg in
theorem secure (hl : Hard size)
    (tag : ∀ j, Secret j → U j) (out : ∀ j, U j → Body j)
    (ht : ∀ j s l, J j l = true →
      signal (native j) (publicSamples j) s l = out j (tag j s) l)
    (u : ℕ → ℕ) (hu : ∀ j, Fintype.card (U j) ≤ 2^(u j))
    (hr : ∀ᶠ j in Filter.atTop, scale j ^ 5 + u j + r j + j ≤ dimension j) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (transfer hl B J F hf)
    (scaled (samples+1) DiscreteGaussianTail.half_pow_negligible))
  filter_upwards [hr] with j hj
  apply ENNReal.ofReal_le_ofReal
  have h := rate_bound j (J j) (F j) (obs j) (G j) (decode j) (hp j) (hg j)
    (tag j) (out j) (ht j)
  exact (sub_le_iff_le_add.mp (le_abs_self _)).trans
    (add_le_add le_rfl (h.trans (estimate j (hu j) hj)))


def publicOnly (j : Fin M) : Bool := decide (∃ i : Fin (publicSamples k),
  publicColumn (native k) (n := N) i = j)

theorem public_zero (s : Secret k) (j : Fin M) (h : publicOnly k j = true) :
    signal (native k) (publicSamples k) s j = 0 := by
  obtain ⟨i,rfl⟩ := of_decide_eq_true h
  exact GSWMixedRandomization.jointSignal_public (TFHE.Gadget.Base.gadget (native k))
    (binaryEmbed s) i

include hf hg in
theorem public_secure (hl : Hard size)
    (h : ∀ j, partialRead j (publicOnly j) (obs j) (G j))
    (hr : ∀ᶠ j in Filter.atTop, r j + j ≤ scale j ^ 5) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  refine secure (U := fun _ ↦ Unit) publicOnly r obs G decode h B F hf hg hl
    (fun _ _ ↦ ()) (fun _ _ ↦ 0) public_zero (fun _ ↦ 0) (by simp) ?_
  filter_upwards [hr] with j hj
  have hn : dimension j = 2 * scale j ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  omega

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
