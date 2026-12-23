import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSmoothHard

/-! # Common error draws for genuine and modified systems -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}



open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)


local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k


open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)


open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

def robustAnswer (b : ℕ) (f : System k → Secret k) (s : Secret k) (A : Coefficients k)
    (e : NoiseT) :=
  ∀ v : NoiseT, inBox k b v → f (equations k A s (v+e)) = s

def nearHalf (S : Finset (Fin N)) (s y : Secret k) :=
  (2*(hitCount k S s y : ℝ)-S.card)^2 < 4*(S.card:ℝ)*(k+1)

def sharpChange (b : ℕ) (f : System k → Secret k) (S : Fin n → Finset (Fin N))
    (g : Fin n → System k → Secret k) (z : Fin n → Displacement k)
    (s : Secret k) (A : Coefficients k) (e : NoiseT) :=
  robustAnswer k b f s A e ∧
    ∀ j, nearHalf k (S j) s (g j (omitInternal k (S j) A s (z j s A + e)))

noncomputable def changeLoss (r b : ℕ) (f : System k → Secret k)
    (S : Fin n → Finset (Fin N)) (g : Fin n → System k → Secret k) (z : Fin n → Displacement k) :=
  expectation ($ᵗ Secret k) (fun s ↦ 𝔼 A, expectation (boxLaw k r) (fun x ↦
    flag (¬ sharpChange k b f S g z s A (unpackBox k x))))

theorem robust_of_decodes (r b : ℕ) (f : System k → Secret k) (s : Secret k)
    (A : Coefficients k) (e : NoiseT) (he : inBox k r e) (h : decodes k f (r+b) A) :
    robustAnswer k b f s A e := by
  intro v hv
  apply h
  intro j
  rw [add_comm r]
  exact (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add (hv j) (he j))

theorem change_point (r b : ℕ) (f : System k → Secret k) (S : Fin n → Finset (Fin N))
    (g : Fin n → System k → Secret k) (z : Fin n → Displacement k)
    (s : Secret k) (A : Coefficients k) (e : NoiseT) (he : inBox k r e) :
    flag (¬ sharpChange k b f S g z s A e) ≤
      (if decodes k f (r+b) A then (0:ℝ) else 1) +
        ∑ j, mismatch k (S j) (g j) s (z j s A + e) A := by
  have hn (j) (_ : j ∈ Finset.univ) :
      0 ≤ mismatch k (S j) (g j) s (z j s A + e) A := by
    unfold mismatch flag
    split <;> norm_num
  split
  · rename_i h
    rw [zero_add]
    by_cases hs : sharpChange k b f S g z s A e
    · rw [flag,ite_eq_right (not_not.mpr hs)]
      exact Finset.sum_nonneg hn
    have hh := mt (And.intro (robust_of_decodes k r b f s A e he h)) hs
    obtain ⟨j,hj⟩ := not_forall.mp hh
    refine le_trans ?_ (Finset.single_le_sum hn (Finset.mem_univ j))
    have ha := le_of_not_gt hj
    simp only [flag,hs,not_false_eq_true,ite_true,mismatch,atypical,ha,le_refl]
  refine le_trans ?_ (le_add_of_nonneg_right (Finset.sum_nonneg hn))
  unfold flag
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
