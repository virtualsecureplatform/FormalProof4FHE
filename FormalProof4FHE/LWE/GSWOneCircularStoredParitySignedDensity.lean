import FormalProof4FHE.LWE.GSWOneCircularStoredParitySignedSIS
import FormalProof4FHE.LWE.GSWOneCircularStoredParityBinaryDensity

/-! # Solvability separates the signed matrix from a uniform matrix -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.SignedDensity
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open LatticeCrypto
open scoped Classical

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "q" => modulus k

open BinaryMatrix (Col Row table)
open SignedSIS (Index matrix)
local notation "SM" => Matrix (Row k ⊕ Col k) (Index k) R
local notation "Rows" => Row k ⊕ Col k
local notation "Y" => Index k → Fin 3
local notation "Z" => (Row k ⊕ Col k) → R

local instance matrixFintype : Fintype (SM) := inferInstanceAs (Fintype ((Rows) → Index k → R))

def value (i : Fin 3) : ℤ := (i.val : ℤ) - 1

/-- Finite encoding for the union bound over ternary vectors. -/
def relation (A : SM) (y : Y) : Prop :=
  (∃ i, value (y i) ≠ 0) ∧ A *ᵥ (fun i ↦ (value (y i) : R)) = 0

noncomputable def existsShort (A : SM) : ℝ :=
  if ∃ y : Index k → ℤ, y ≠ 0 ∧ (∀ i, |y i| ≤ 1) ∧ A *ᵥ (fun i ↦ (y i : R)) = 0
  then 1 else 0

noncomputable def hit (y : Y) (A : SM) : ℝ := if relation k A y then 1 else 0

def move (i : Index k) (a : ℤ) (z : Z) : SM :=
  Matrix.of fun j l ↦ if l = i then z j * a else 0

theorem shift (y : Y) (i : Index k) (hi : value (y i) ≠ 0) (A : SM) (z : Z) :
    (A + move k i (value (y i)) z) *ᵥ (fun l ↦ (value (y l) : R)) =
    A *ᵥ (fun l ↦ (value (y l) : R)) + z := by
  rw [add_mulVec]
  congr 1
  funext j
  rw [mulVec,dotProduct,Finset.sum_eq_single i]
  · have ha : value (y i) = -1 ∨ value (y i) = 1 := by unfold value at *; omega
    rcases ha with h|h <;> simp [move,h]
  · intro l _ hl; simp [move,hl]
  simp

theorem fixed (y : Y) :
    (𝔼 A, hit k y A) ≤ 1 / (q:ℝ)^Fintype.card (Rows) := by
  by_cases hy : ∃ i, value (y i) ≠ 0
  swap
  · simp [hit,relation,hy]
  obtain ⟨i,ht⟩ := id hy
  have he (z : Z) : (𝔼 A, hit k y (A + move k i (value (y i)) z)) = 𝔼 A, hit k y A :=
    Fintype.expect_equiv (Equiv.addRight (move k i (value (y i)) z)) _ _ fun _ ↦ rfl
  calc
    _ = 𝔼 z, 𝔼 A, hit k y (A + move k i (value (y i)) z) := by
      simp only [he,Finset.expect_const Finset.univ_nonempty]
    _ ≤ _ := by
      rw [Finset.expect_comm]
      refine Finset.expect_le Finset.univ_nonempty fun A _ ↦ ?_
      rw [Fintype.expect_eq_sum_div_card]
      have hh (a b : Z) : a + b = 0 ↔ b = -a := by rw [add_comm,eq_neg_iff_add_eq_zero]
      simp [hit,relation,hy,shift k y i ht,hh,ZMod.card]

theorem count (A : SM) : existsShort k A ≤ ∑ y, hit k y A := by
  have hn (y : Y) (_ : y ∈ Finset.univ) : 0 ≤ hit k y A := by unfold hit; split <;> norm_num
  unfold existsShort
  split
  next hh =>
    obtain ⟨x,hx,hb,he⟩ := hh
    let y : Y := fun i ↦ ⟨(x i + 1).toNat, by have := abs_le.mp (hb i); omega⟩
    have hv (i) : value (y i) = x i := by have := abs_le.mp (hb i); simp only [value,y]; omega
    have hy : relation k A y := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      exact ⟨⟨i,by rw [hv]; exact hi⟩,by simp only [hv]; exact he⟩
    exact le_trans (by simp [hit,hy]) (Finset.single_le_sum hn (Finset.mem_univ y))
  exact Finset.sum_nonneg hn

theorem gap (hk : 1 ≤ k) :
    2 * Fintype.card (Index k) + k ≤ scale k ^ 2 * Fintype.card (Rows) := by
  have hw : 4 ≤ scale k ^ 2 := by unfold scale; nlinarith
  have h := BinaryDensity.gap k hk
  rw [show Fintype.card (Index k) = Fintype.card (Col k) + Fintype.card (Col k) from Fintype.card_sum,
    show Fintype.card (Rows) = Fintype.card (Row k) + Fintype.card (Col k) from Fintype.card_sum]
  nlinarith [Nat.mul_le_mul_right (Fintype.card (Col k)) hw]

/-- Even an unbounded solver succeeds with probability at most 2⁻ᵏ. -/
theorem uniform (hk : 1 ≤ k) : (𝔼 A, existsShort k A) ≤ (1/2:ℝ)^k := by
  refine le_trans (Finset.expect_le_expect fun A _ ↦ count k A) ?_
  rw [Finset.expect_sum_comm]
  refine le_trans (Finset.sum_le_sum fun y _ ↦ fixed k y) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,mul_one,one_div,inv_pow,← one_div]
  have hq := BinarySystem.small k hk
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (3:ℝ) ≤ 2^2) _) (by positivity)) ?_
  rw [← pow_mul,← pow_add]
  unfold modulus
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (gap k hk)

open Digits.Relation (instanceView)

theorem planted (hk : 1 ≤ k) (v : View k) :
    existsShort k (matrix k v) = BinaryDensity.existsBit k (table k v) := by
  have h : (∃ y, SignedSIS.Solves k v y) ↔
      ∃ x, BinaryDensity.relation k (table k v) x :=
    ⟨fun ⟨y,hy⟩ ↦ ⟨_,SignedSIS.extract k hk v y hy⟩,
     fun ⟨x,hx⟩ ↦ ⟨_,SignedSIS.embed k hk v x hx⟩⟩
  unfold SignedSIS.Solves at h
  simp only [existsShort,BinaryDensity.existsBit,h]

noncomputable def genuine := Fibers.conditioned k fun s B ↦ Conditional.mean k
  (fun x ↦ existsShort k (matrix k (instanceView k s B x)))

theorem separation (hk : 1 ≤ k) :
    1 - (Relation.error k + 3 * (1/2:ℝ)^k) ≤ genuine k - 𝔼 A, existsShort k A := by
  have he : genuine k = BinaryDensity.genuine k := by
    simp only [genuine, BinaryDensity.genuine, planted k hk]
  rw [he]
  linarith [uniform k hk,BinaryDensity.likely k hk]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.SignedDensity
