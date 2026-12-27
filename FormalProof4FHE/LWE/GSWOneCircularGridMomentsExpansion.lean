import FormalProof4FHE.LWE.GSWOneCircularGridMomentsCharacters

/-! # A common set of high moments for all pair coefficients -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.GridMoments

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters

open AffineRelations (terms point IsRelation)
open RelationNoise (coefficient)
open ParityGrid (Layout parity entry padded at_slot belongs seed code_eq)
open Finsupp (linearCombination)

/-! ## Expansion and inversion of integer character sums -/

section

variable {n d r : ℕ}
local notation "Seed" => Bits d
local notation "Cells" => Finset (Fin d)

theorem expand (x : Seed) (U : Cells) :
    character x U = ∑ T ∈ U.powerset, (-2:ℤ)^T.card * monomial x T := by
  have h (i : Fin d) : sign (x i) = 1 + (-2:ℤ) * bit (x i) := by unfold sign; ring
  simp only [character,h,Finset.prod_one_add,Finset.prod_mul_distrib,
    Finset.prod_const,monomial]

theorem invert (x : Seed) (U : Cells) :
    (2:ℤ)^U.card * monomial x U =
      ∑ T ∈ U.powerset, (-1:ℤ)^T.card * character x T := by
  have h (i : Fin d) : 2 * bit (x i) = 1 + (-1:ℤ) * sign (x i) := by unfold sign; ring
  rw [monomial,← Finset.prod_const,← Finset.prod_mul_distrib]
  simp only [h,Finset.prod_one_add,Finset.prod_mul_distrib,Finset.prod_const,character]

variable {A : Type} (z : A →₀ ℤ) (x : A → Bits d)

def moment (T : Cells) := mass z fun a ↦ monomial (x a) T

theorem low_zero (h : ∀ U : Cells, U.card ≤ r →
    mass z (fun a ↦ character (x a) U) = 0) (U : Cells) (hu : U.card ≤ r) :
    moment z x U = 0 := by
  apply mul_left_cancel₀ (show (2:ℤ)^U.card ≠ 0 by positivity)
  rw [moment,← scale,mul_zero]
  simp_rw [invert]
  rw [integrate]
  refine Finset.sum_eq_zero fun T ht ↦ ?_
  rw [scale,h T ((Finset.card_le_card (Finset.mem_powerset.mp ht)).trans hu),mul_zero]

def residual (r : ℕ) (M : Cells → ℤ) (U : Cells) : ℤ :=
  ∑ T ∈ U.powerset, if r < T.card then (-2:ℤ)^(T.card-2) * M T else 0

theorem expand_high (hr : 1 ≤ r) (h : ∀ U : Cells, U.card ≤ r →
    mass z (fun a ↦ character (x a) U) = 0) (U : Cells) :
    mass z (fun a ↦ character (x a) U) = 4 * residual r (moment z x) U := by
  simp_rw [expand]
  rw [integrate,residual,Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [scale]
  change (-2:ℤ)^T.card * moment z x T = _
  split
  next ht =>
    have he : (-2:ℤ)^T.card = 4 * (-2:ℤ)^(T.card-2) := by
      rw [show (4:ℤ) = (-2)^2 by norm_num,← pow_add,Nat.add_sub_of_le (by omega)]
    rw [he,mul_assoc]
  next ht => rw [low_zero z x h _ (le_of_not_gt ht),mul_zero,mul_zero]

end

/-! ## One shared integer table controls every ordered pair -/

section

variable {n d r : ℕ}
local notation "Cells" => Finset (Fin d)
local notation "Pos" => Fin n

variable {A : Type} (ι : Layout n d r) (l : Bits n)

noncomputable def table (M : Cells → ℤ) (i j : Pos) :=
  sign (l i ^^ l j) * residual r M (supportAt ι i j)

theorem expansion (hr : 1 ≤ r) {s : A → Bits n} {z : A →₀ ℤ}
    (hs : ∀ a, belongs ι l (s a)) (hz : IsRelation (fun a ↦ terms (s a)) z)
    (i j : Pos) :
    mass z (fun a ↦ bit (s a i) * bit (s a j)) =
      table ι l (moment z (fun a ↦ seed ι l (s a))) i j := by
  apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
  rw [pair_character ι l hs hz,expand_high _ _ hr (low ι l hs hz),table,mul_left_comm]

theorem affine_pair (M : Cells → ℤ) {i j : Pos} (h : (supportAt ι i j).card ≤ r) :
    table ι l M i j = 0 := by
  have ht (T : Cells) (ht : T ∈ (supportAt ι i j).powerset) : T.card ≤ r :=
    (Finset.card_le_card (Finset.mem_powerset.mp ht)).trans h
  rw [table,residual,Finset.sum_eq_zero, mul_zero]
  intro T hT
  exact ite_eq_right (not_lt.mpr (ht T hT))

theorem sign_free (M : Cells → ℤ) {i j u v : Pos}
    (h : supportAt ι i j = supportAt ι u v) :
    sign (l i ^^ l j) * table ι l M i j = sign (l u ^^ l v) * table ι l M u v := by
  rw [table,table,h,← mul_assoc,← mul_assoc,twice,twice]

end

section

variable (k : ℕ) {d r : ℕ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Q" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Cells" => Finset (Fin d)

theorem cast {C : Set Ks} (z : C →₀ ℤ) (i j : Pos) :
    coefficient k z i j = ((mass z (fun a ↦ bit (a.val i) * bit (a.val j))) : Q) := by
  have he (s : Ks) (t : Pos) : (bit (s t) : Q) = binaryEmbed s t := by
    cases h : s t <;> simp [bit,binaryEmbed,h]
  simp only [coefficient,mass,Int.cast_sum,Int.cast_mul,he,mul_assoc]

theorem all_pairs (ι : Layout N d r) (l : Ks) (hr : 1 ≤ r)
    {C : Set Ks} (hs : ∀ s ∈ C, belongs ι l s) (z : C →₀ ℤ)
    (hz : IsRelation (fun a : C ↦ terms a.val) z) :
    ∃ M : Cells → ℤ, ∀ i j, coefficient k z i j = (table ι l M i j : Q) := by
  let x (a : C) := seed ι l a.val
  refine ⟨moment z x,fun i j ↦ ?_⟩
  rw [cast,expansion ι l hr (fun a : C ↦ hs a.val a.property) hz]

end

end FormalProof4FHE.LWE.GSWOneCircular.GridMoments
