import FormalProof4FHE.LWE.GSWOneCircularOrientationEntropyEquivalence

/-! # Column estimates and the patterns of two secrets in a partition -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.PermutationSpan
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)
open Parity (combine flipBy walsh)
open LeftoverHash (binarySubsetSum)
open NativeSpan (mass applyRow matrix_kernel)
open NativeBias (correlated independentMean)
open WalshBand (contrast)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open NativeDisclosure (restored)
open ProjectionCells (response)
open OrientationBudget (rounds ratio)

/-! ## Column selections in a nonnegative matrix of bounded rank -/

section

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I]

theorem scaled_square {x v : ℝ} (hx : 0 ≤ x) (hv : x ≤ v) :
    (x * (Real.sqrt v)⁻¹)^2 ≤ x := by
  rcases eq_or_lt_of_le hx with h|h
  · rw [← h]; simp
  rw [← div_eq_mul_inv,div_pow,Real.sq_sqrt (h.le.trans hv),div_le_iff₀ (h.trans_le hv),sq]
  exact mul_le_mul_of_nonneg_left hv h.le

theorem scaled_self {x : ℝ} (hx : 0 ≤ x) : (x * (Real.sqrt x)⁻¹)^2 = x := by
  rcases eq_or_lt_of_le hx with h|h
  · rw [← h]; simp
  rw [← div_eq_mul_inv,div_pow,Real.sq_sqrt hx,div_eq_iff h.ne',sq]

/-- One entry may be chosen in each column, with a separate choice
of row each time. The largest row sum pays at most once per dimension. -/
theorem selected (A : Matrix I J ℝ) (ha : ∀ i j, 0 ≤ A i j) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ i, (∑ j, A i j) ≤ c) (f : J → I) :
    ∑ j, A (f j) j ≤ A.rank * c := by
  have hex (j : J) : ∃ i, ∀ k, A k j ≤ A i j := by
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ A i j) Finset.univ_nonempty
    exact ⟨i,fun k ↦ hi _ (Finset.mem_univ k)⟩
  choose p hp using hex
  let d (j : J) := (Real.sqrt (A (p j) j))⁻¹
  let B := A * Matrix.diagonal d
  obtain ⟨P,hP,hb⟩ := matrix_kernel B
  have he (i : I) : (∑ j, B i j ^ 2) ≤ c := by
    refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) (hs i)
    rw [show B i j = A i j * d j from Matrix.mul_diagonal _ _ _ _]
    exact scaled_square (ha _ _) (hp _ _)
  have hr : (mass P : ℝ) ≤ A.rank := by
    rw [hP]
    exact Nat.cast_le.mpr (Matrix.rank_mul_le_left A (Matrix.diagonal d))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr hc)
  rw [NativeSpan.mass,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ (hp j (f j)).trans ?_
  have h : B (p j) j ^ 2 = A (p j) j := by
    rw [show B (p j) j = A (p j) j * d j from Matrix.mul_diagonal _ _ _ _]
    exact scaled_self (ha _ _)
  rw [← h,hb]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ (P j) (B (p j))).trans
    (mul_le_mul_of_nonneg_left (he _) (by positivity))

theorem diagonal_mean (B : Matrix I I ℝ) (hb : ∀ i j, 0 ≤ B i j) {c : ℝ} (hc : 0 ≤ c)
    (hm : ∀ i, (𝔼 j, B i j) ≤ c) : (𝔼 i, B i i) ≤ B.rank * c := by
  simp only [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity :
    0 < (Fintype.card I:ℝ)),mul_assoc] at hm ⊢
  exact selected B hb (by positivity) hm id

end

/-! ## The four coordinate patterns in each class of a partition -/

section

variable {n b : ℕ}
local notation "perms" => Equiv.Perm (Fin n)
local notation "Pairs" => Bits n × Bits n
local notation "labels" => Fin n → Fin b

variable {G : Type} [AddCommGroup G] [Fintype G]

def moves (L : labels) : Subgroup perms where
  carrier := {e | ∀ i, L (e i) = L i}
  one_mem' := fun i ↦ rfl
  mul_mem' := by
    intro a b ha hb i
    exact (ha (b i)).trans (hb i)
  inv_mem' := by
    intro a ha i
    simpa only [Equiv.apply_symm_apply] using! (ha (a.symm i)).symm

def sizeAt (L : labels) (j : Fin b) := Fintype.card {i // L i = j}

abbrev Code (L : labels) := (j : Fin b) → Bool × Bool → Fin (sizeAt L j + 1)

theorem code_card (L : labels) :
    Fintype.card (Code L) = ∏ j, (sizeAt L j + 1)^4 := by
  unfold Code
  rw [Fintype.card_pi]
  simp

def classAt (L : labels) (p : Pairs) (i : Fin n) := (L i,p.1 i,p.2 i)

theorem cell_size (L : labels) (p : Pairs) (j : Fin b) (t : Bool × Bool) :
    Fintype.card {i // classAt L p i = (j,t)} ≤ sizeAt L j := by
  let f : {i // classAt L p i = (j,t)} → {i // L i = j} :=
    fun i ↦ ⟨i.val,congrArg Prod.fst i.property⟩
  exact Fintype.card_le_of_injective f fun i i' h ↦ Subtype.ext (congrArg (fun x : {i // L i = j} ↦ x.val) h)

def code (L : labels) (p : Pairs) : Code L := fun j t ↦
  ⟨_,Nat.lt_succ_of_le (cell_size L p j t)⟩

theorem same_code (L : labels) (p q : Pairs) (he : code L p = code L q) :
    ∃ e : moves L, ∀ i, p.1 i = q.1 (e.val i) ∧ p.2 i = q.2 (e.val i) := by
  have hc (t : Fin b × Bool × Bool) :
      Fintype.card {i // classAt L p i = t} = Fintype.card {i // classAt L q i = t} :=
    congrArg Fin.val (congrFun (congrFun he t.1) t.2)
  let f (t) := Fintype.equivOfCardEq (hc t)
  let e := Equiv.ofFiberEquiv f
  have hh (i : Fin n) : classAt L q (e i) = classAt L p i := by
    rw [show e = Equiv.ofFiberEquiv f from rfl,Equiv.ofFiberEquiv_apply]
    exact (f _ ((Equiv.sigmaFiberEquiv (classAt L p)).symm i).snd).property
  simp only [classAt,Prod.mk.injEq] at hh
  exact ⟨⟨e,fun i ↦ (hh i).1⟩, fun i ↦ ⟨(hh i).2.1.symm,(hh i).2.2.symm⟩⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.PermutationSpan
