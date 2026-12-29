import FormalProof4FHE.LWE.GSWOneCircularUniformChargeSecurity

/-! # Uniform costs for markers on ordered pairs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PairMarkers
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (rounds)
open PrecisionBudget (span)
open FreeSet (amount)
open ReverseCube (weights excess)

open UniformCharge (eval allowance)
open PairPacking (Meets)

/-! ## Counting ordered pairs under a uniform random set -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "I" => Fin (dimension k)
local notation "m" => amount k
local notation "sets" => PositiveSet.sets k
local notation "Pair" => Fin (dimension k) × Fin (dimension k)

theorem card (A : ↥sets) : A.val.card = m :=
  (Finset.mem_powersetCard.mp A.property).2

def move (σ : Equiv.Perm I) (A : ↥sets) : ↥sets :=
  ⟨A.val.map σ.toEmbedding, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,by rw [Finset.card_map,card]⟩⟩

def action (σ : Equiv.Perm I) : Equiv.Perm ↥sets where
  toFun := move k σ
  invFun := move k σ.symm
  left_inv A := by
    apply Subtype.ext
    ext i
    simp only [move,Finset.mem_map_equiv,Equiv.symm_symm,Equiv.symm_apply_apply]
  right_inv A := by
    apply Subtype.ext
    ext i
    simp only [move,Finset.mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]

noncomputable def ticket (A : ↥sets) (p : Pair) : ℝ :=
  if Meets A.val p then 1 else 0

theorem moved (σ : Equiv.Perm I) (x y : I) :
    (𝔼 A, ticket k A (x,y)) = 𝔼 A, ticket k A (σ x,σ y) := by
  apply Fintype.expect_equiv (action k σ)
  intro A
  change ticket k A (x,y) = ticket k (move k σ A) (σ x,σ y)
  simp [ticket,Meets,move]
  congr 1

theorem permute (p : Pair) (σ : Equiv.Perm I) :
    (𝔼 A, ticket k A p) = 𝔼 A : ↥sets, BlockChance.ticket A.val p.1 p.2 σ := by
  rcases p with ⟨x,y⟩
  rw [moved k σ.symm x y]
  refine Finset.expect_congr rfl (fun A _ ↦ ?_)
  simp [ticket,BlockChance.ticket,BlockChance.block,Meets,Finset.mem_map_equiv]

theorem frequency [Nonempty sets] {p : Pair} (hp : p.1 ≠ p.2) :
    (N:ℝ) * ↑(N-1 : ℕ) * (𝔼 A, ticket k A p) = (m:ℝ) * ↑(m-1 : ℕ) := by
  have he : (𝔼 A, ticket k A p) = 𝔼 A : ↥sets, BlockChance.freq A.val p.1 p.2 := by
    unfold BlockChance.freq
    rw [Finset.expect_comm]
    simp_rw [← permute k p]
    simp
  rw [he,Finset.mul_expect]
  simp_rw [BlockChance.exact_count _ hp,card]
  rw [Finset.expect_const Finset.univ_nonempty]

noncomputable def hits (A : ↥sets) : Finset Pair := Finset.univ.filter (Meets A.val)

theorem hits_card (A : ↥sets) : (hits k A).card = m*(m-1) := by
  have h : (↑(hits k A).card : ℝ) = (m:ℝ) * ↑(m-1 : ℕ) := by
    have he (x y : I) : ticket k A (x,y) =
        BlockChance.ticket A.val x y (Equiv.refl _) := by
      simp [ticket,BlockChance.ticket,BlockChance.block]
    calc
      _ = ∑ p, ticket k A p := by
        simp only [ticket,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,hits]
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp_rw [he]
        rw [BlockChance.count,card]
  exact_mod_cast h

end

/-! ## Exact average charge of ordered pair markers -/

section
variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "Obs" => HelperEntropy.Observation k
local notation "sets" => PositiveSet.sets k
local notation "Pair" => Fin (dimension k) × Fin (dimension k)
local notation "M" => (FreeSet.amount k * (FreeSet.amount k - 1))

noncomputable def tag (A : ↥sets) (i : Fin M) : Pair :=
  ((Finset.equivFinOfCardEq (hits_card k A)).symm i).val

noncomputable def total (V : Pair → offer) (y : Obs) :=
  ∑ p : Pair, if p.1 ≠ p.2 then eval k (V p) y else 0

theorem sum (V : Pair → offer) (y : Obs) (A : ↥sets) :
    UniformCharge.weight k (tag k) V y A = ∑ p : Pair, ticket k A p * eval k (V p) y := by
  have hs (p : Pair) : ticket k A p * eval k (V p) y =
      if p ∈ hits k A then eval k (V p) y else 0 := by
    by_cases hp : Meets A.val p <;> simp [ticket,hits,hp]
  simp_rw [hs]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_subtype (hits k A) (p := fun p ↦ p ∈ hits k A) (fun _ ↦ Iff.rfl)]
  exact Fintype.sum_equiv (Finset.equivFinOfCardEq (hits_card k A)).symm _ _ (fun _ ↦ rfl)

theorem average [Nonempty sets] (V : Pair → offer) (y : Obs) :
    (N:ℝ) * ↑(N-1 : ℕ) * (𝔼 A, UniformCharge.weight k (tag k) V y A) =
      ↑(M:ℕ) * total k V y := by
  simp_rw [sum]
  rw [Finset.expect_sum_comm,Finset.mul_sum,total,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro p _
  by_cases hp : p.1 ≠ p.2
  · rw [ite_eq_left hp,← Finset.expect_mul,← mul_assoc,frequency k hp,Nat.cast_mul]
  · simp [ticket,Meets,hp]

end

/-! ## Bounding the exceptional probability on a uniform stored view -/

section
variable (k : ℕ)
local notation "K" => (k+1)
local notation "N" => dimension k
local notation "offer" => ViewObserver k
local notation "Obs" => HelperEntropy.Observation k
local notation "m" => amount k
local notation "sets" => PositiveSet.sets k
local notation "L" => span k
local notation "Pair" => Fin (dimension k) × Fin (dimension k)
local notation "M" => (FreeSet.amount k * (FreeSet.amount k - 1))

def Within (D : Pair → offer) (y : Obs) : Prop :=
  (L:ℝ)^2 * (↑(M:ℕ) * total k D y) ≤ (N:ℝ) * ↑(N-1 : ℕ)

noncomputable def tail (D : Pair → offer) : ℝ :=
  𝔼 y, if Within k D y then (0:ℝ) else 1

theorem room (hk : FreeSet.Ready k) :
    1 ≤ M ∧ M ≤ L^2 ∧ Fintype.card Pair ≤ K^m := by
  have hm : 128 ≤ m :=
    le_trans (by decide : 128 ≤ 128 * 1^3) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk.2.1 _))
  refine ⟨Nat.mul_pos (by omega) (by omega),?_,?_⟩
  · rw [sq]
    exact Nat.mul_le_mul hk.2.2 ((Nat.sub_le _ _).trans hk.2.2)
  rw [Fintype.card_prod,Fintype.card_fin,Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  have hn : 2*K^5 ≤ K^6 := by
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (by have := hk.1; omega)
  refine (Nat.mul_le_mul hn hn).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)

theorem paid [Nonempty sets] (hk : FreeSet.Ready k) (D : Pair → offer) (y : Obs)
    (h : Within k D y) : (𝔼 A, UniformCharge.weight k (tag k) D y A) ≤ allowance k := by
  have hL : 0 < (L:ℝ) := by
    have hr : rounds k ≤ L := Nat.log_le_self _ _
    exact_mod_cast (lt_of_lt_of_le hk.2.1 hr : 0 < L)
  have hp : 1 < N := by
    rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
    have hx : 0 < K^5 := by positivity
    omega
  have hp' : (0:ℝ) < ↑(N-1 : ℕ) := by exact_mod_cast (by omega : 0 < N-1)
  have hn : (0:ℝ) < (N:ℝ)*↑(N-1 : ℕ) := by positivity
  unfold allowance
  apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc,average,mul_one,mul_comm]
  exact h

theorem worst [Nonempty sets] (hk : FreeSet.Ready k) (D : Pair → offer) (y : Obs) :
    (𝔼 A, UniformCharge.weight k (tag k) D y A) ≤ (k+1:ℝ)^2 := by
  apply Finset.expect_le Finset.univ_nonempty
  intro A _
  have hm : M ≤ K^2 := (room k hk).2.1.trans
    (Nat.pow_le_pow_left (Nat.log_le_self _ _) _)
  have ht : (∑ _i : Fin M, (1:ℝ)) ≤ (k+1:ℝ)^2 := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact_mod_cast hm
  unfold UniformCharge.weight weights
  refine le_trans (Finset.sum_le_sum ?_) ht
  intro i _
  exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one

theorem bound [Nonempty sets] (hk : FreeSet.Ready k) (D : Pair → offer) :
    UniformCharge.cost k (tag k) D (allowance k) ≤ (k+1:ℝ)^2 * tail k D := by
  unfold UniformCharge.cost excess tail
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun y _ ↦ ?_
  split
  next h =>
    rw [mul_zero]
    refine max_le (sub_nonpos.mpr ?_) le_rfl
    exact paid k hk D y h
  rw [mul_one]
  have hq : 0 ≤ allowance k := by unfold allowance; positivity
  exact max_le ((sub_le_self _ hq).trans (worst k hk D y)) (by positivity)

end

end FormalProof4FHE.LWE.GSWOneCircular.PairMarkers
