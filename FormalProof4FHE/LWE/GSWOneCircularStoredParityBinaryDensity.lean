import FormalProof4FHE.LWE.GSWOneCircularStoredParityBinarySearch

/-! # Solvability separates the public table from a uniform matrix -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinaryDensity
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open LatticeCrypto
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "j₀" => Swap.first k


local notation "q" => modulus k

local notation "L" => TopBit.length k
local notation "atRow" => TopBit.row k
local notation "H" => modulus k / 2

open IntervalCover.Circuit.Gates.Decode (unpack)


open BinaryMatrix (Col Row table)
open BinarySystem (bit)
local notation "Mat" => Matrix (Row k) (Col k) R
local notation "Y" => Col k → Bool
local notation "Z" => Row k → R

def relation (A : Mat) (y : Y) : Prop := y ≠ (fun _ ↦ false) ∧ A *ᵥ (bit k ∘ y) = 0

noncomputable def existsBit (A : Mat) : ℝ := if ∃ y, relation k A y then 1 else 0

noncomputable def hit (y : Y) (A : Mat) : ℝ := if relation k A y then 1 else 0

def move (i : Col k) (z : Z) : Mat := Matrix.of fun j l ↦ if l = i then z j else 0

theorem shift (y : Y) (i : Col k) (hi : y i = true) (A : Mat) (z : Z) :
    (A + move k i z) *ᵥ (bit k ∘ y) = A *ᵥ (bit k ∘ y) + z := by
  rw [add_mulVec]
  congr 1
  funext j
  rw [mulVec,dotProduct,Finset.sum_eq_single i]
  · simp [move,hi,bit]
  · intro l _ hl; simp [move,hl]
  simp

theorem fixed (y : Y) :
    (𝔼 A, hit k y A) ≤ 1 / (q:ℝ)^Fintype.card (Row k) := by
  by_cases hy : y = fun _ ↦ false
  · simp [hit,relation,hy]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  have ht : y i = true := by simpa using hi
  have he (z : Z) : (𝔼 A, hit k y (A + move k i z)) = 𝔼 A, hit k y A :=
    Fintype.expect_equiv (Equiv.addRight (move k i z)) _ _ fun _ ↦ rfl
  calc
    _ = 𝔼 z, 𝔼 A, hit k y (A + move k i z) := by
      simp only [he,Finset.expect_const Finset.univ_nonempty]
    _ ≤ _ := by
      rw [Finset.expect_comm]
      refine Finset.expect_le Finset.univ_nonempty fun A _ ↦ ?_
      rw [Fintype.expect_eq_sum_div_card]
      have hh (a b : Z) : a + b = 0 ↔ b = -a := by rw [add_comm,eq_neg_iff_add_eq_zero]
      simp [hit,relation,hy,shift k y i ht,hh,ZMod.card]

theorem count (A : Mat) : existsBit k A ≤ ∑ y, hit k y A := by
  have hn (y : Y) (_ : y ∈ Finset.univ) : 0 ≤ hit k y A := by unfold hit; split <;> norm_num
  unfold existsBit
  split
  next hh =>
    obtain ⟨y,hy⟩ := hh
    exact le_trans (by simp [hit,hy]) (Finset.single_le_sum hn (Finset.mem_univ y))
  exact Finset.sum_nonneg hn

theorem gap (hk : 1 ≤ k) :
    Fintype.card (Col k) + k ≤ scale k ^ 2 * Fintype.card (Row k) := by
  simp only [Col,Row,Fintype.card_sum,Fintype.card_unit,Fintype.card_prod,Fintype.card_fin]
  unfold BinarySystem.width TopBit.length
  have hw : 4 ≤ scale k ^ 2 := by unfold scale; nlinarith
  have e : scale k ^ 2 - 1 + 1 = scale k ^ 2 := by omega
  have hn := Nat.mul_le_mul_right N hw
  nlinarith [congrArg (fun x ↦ (N+k)*x) e]

theorem uniform (hk : 1 ≤ k) : (𝔼 A, existsBit k A) ≤ (1/2:ℝ)^k := by
  refine le_trans (Finset.expect_le_expect fun A _ ↦ count k A) ?_
  rw [Finset.expect_sum_comm]
  refine le_trans (Finset.sum_le_sum fun y _ ↦ fixed k y) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,mul_one,one_div,inv_pow,← one_div]
  have hq := BinarySystem.small k hk
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  unfold modulus
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (gap k hk)

open Digits.Relation (instanceView)

noncomputable def genuine := Fibers.conditioned k fun s B ↦ Conditional.mean k
  (fun x ↦ existsBit k (table k (instanceView k s B x)))

theorem feasible (v : View k) (t : Secret k) :
    Relation.accept k (fun _ ↦ t) v ≤ existsBit k (table k v) := by
  unfold Relation.accept existsBit
  split
  next h =>
    have he : ∃ y, relation k (table k v) y :=
      ⟨_,BinaryCompletion.complete k v t h⟩
    rw [ite_eq_left he]
  split <;> norm_num

theorem likely (hk : 1 ≤ k) :
    1 - ((1/2:ℝ)^k + (1/2:ℝ)^k) ≤ genuine k + Relation.error k := by
  have hd := (abs_le.mp (Fibers.distance k (fun _ _ ↦ 1) (by intro s A; constructor <;> norm_num))).2
  simp only [Fibers.planted,Finset.expect_const Finset.univ_nonempty] at hd
  refine le_trans (sub_le_comm.mp hd) ?_
  unfold genuine Fibers.conditioned
  rw [← Finset.expect_const (Finset.univ_nonempty (α := AType)) (Relation.error k),
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun B _ ↦ ?_
  unfold Fibers.above
  rcases (Fibers.solutions k B).eq_empty_or_nonempty with h | h
  · simp [h,Relation.error]; positivity
  rw [← Finset.expect_const h (Relation.error k),← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s hs ↦ ?_
  have hb := (abs_le.mp (Relation.bound k (fun _ ↦ s) hk s B hs)).1
  have hr : Planted.reward k (fun _ ↦ s) s B = 1 := by
    simp only [Planted.reward,Equation.point,Swap.hit,ite_true,Conditional.constant]
  rw [hr] at hb
  refine le_trans (b := Relation.rate k (fun _ ↦ s) s B + Relation.error k) (by linarith) ?_
  exact add_le_add_left (Trace.mono k fun _ ↦ feasible k _ s) _

theorem separation (hk : 1 ≤ k) :
    1 - (Relation.error k + 3 * (1/2:ℝ)^k) ≤ genuine k - 𝔼 A, existsBit k A := by
  linarith [uniform k hk,likely k hk]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinaryDensity
