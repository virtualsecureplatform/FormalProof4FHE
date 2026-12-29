import FormalProof4FHE.LWE.GSWOneCircularSeedSubsetSecurity

/-! # Extracting one digit of a noisy binary inner product -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WordPacking
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW

/-! ## One carry at a selected radix position in a modular sum -/

section

variable {q p d L E : ℕ} [NeZero q] [NeZero p]
local notation "Q" => ZMod q
local notation "P" => ZMod p
local notation "mag" a:arg => Int.natAbs (LatticeCrypto.centeredRepr a)

/-- Base p digit j, counting from zero at the least significant end. -/
def digit (p j : ℕ) (x : Q) : ZMod p := ↑(x.val / p^j)

variable {j : ℕ}

omit [NeZero q] [NeZero p] in
theorem zero : digit p j (0 : Q) = 0 := by simp [digit]

omit [NeZero q] in
theorem natCast (h : p^(j+1) ∣ q) (n : ℕ) :
    digit p j (n : Q) = ((n / p^j : ℕ) : P) := by
  apply ZMod.val_injective
  rw [pow_succ] at h
  simp only [digit,ZMod.val_natCast]
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ h, Nat.mod_mul_right_div_self]

theorem plus (h : p^(j+1) ∣ q) (x y : Q) :
    ∃ c : ℕ, c ≤ 1 ∧ digit p j (x+y) = digit p j x + digit p j y + c := by
  let c := if p^j ≤ x.val % p^j + y.val % p^j then 1 else 0
  refine ⟨c,by unfold c; split <;> omega,?_⟩
  have hh : x + y = ((x.val + y.val : ℕ) : Q) := by simp
  rw [hh,natCast h,Nat.add_div (pow_pos (NeZero.pos p) j),Nat.cast_add,Nat.cast_add]
  rfl

omit [NeZero q] in
theorem small_nat (h : p^(j+1) ∣ q) (n : ℕ) : mag (digit p j (n : Q)) ≤ n := by
  rw [natCast h]
  exact (centeredRepr_natCast_natAbs_le _).trans (Nat.div_le_self _ _)

theorem small (h : p^(j+1) ∣ q) (x : Q) :
    mag (digit p j x) ≤ mag x + 1 := by
  by_cases hx : 0 ≤ LatticeCrypto.centeredRepr x
  · have ht : ((mag x : ℕ) : Q) = x := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg hx,
        ← LatticeCrypto.centeredRepr_intCast]
    have hh := small_nat h (mag x)
    rw [ht] at hh
    exact hh.trans (Nat.le_succ _)
  have ht : x + ((mag x : ℕ) : Q) = 0 := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge hx),Int.cast_neg,
      ← LatticeCrypto.centeredRepr_intCast,add_neg_cancel]
  obtain ⟨c,hc,hc'⟩ := plus h x ((mag x : ℕ) : Q)
  rw [ht,zero] at hc'
  have hu : digit p j x = 0 - (digit p j ((mag x : ℕ) : Q) + c) := by
    rw [hc',add_assoc,add_sub_cancel_right]
  rw [hu]
  have h₀ : mag (0 : P) ≤ 0 := by simpa using centeredRepr_natCast_natAbs_le (q := p) 0
  refine (centeredRepr_sub_natAbs_le _ _).trans ?_
  simpa only [zero_add] using Nat.add_le_add h₀ ((centeredRepr_add_natAbs_le _ _).trans
    (Nat.add_le_add (small_nat h (mag x)) ((centeredRepr_natCast_natAbs_le _).trans hc)))

end

/-! ## Dimension-dependent carry bound for a packed binary inner product -/

section

variable {q p d L E : ℕ} [NeZero q] [NeZero p]
local notation "Q" => ZMod q
local notation "P" => ZMod p
local notation "mag" a:arg => Int.natAbs (LatticeCrypto.centeredRepr a)

variable {j : ℕ}

theorem many {ι : Type} (h : p^(j+1) ∣ q) (x : ι → Q) (t : Q) (I : Finset ι) :
    ∃ c : ℕ, c ≤ I.card ∧ digit p j ((∑ i ∈ I, x i) + t) =
      (∑ i ∈ I, digit p j (x i)) + digit p j t + c := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a I ha ih =>
    obtain ⟨c,hc,hc'⟩ := ih
    obtain ⟨b,hb,hb'⟩ := plus h (x a) ((∑ i ∈ I, x i) + t)
    refine ⟨c+b,by rw [Finset.card_insert_of_notMem ha]; omega,?_⟩
    rw [Finset.sum_insert ha,Finset.sum_insert ha,add_assoc,hb',hc',Nat.cast_add]
    abel

theorem column (h : p^(j+1) ∣ q) (s : Bits d) (x : Fin d → Q) (e t : Q) (he : mag e ≤ E) :
    ∃ f : P, mag f ≤ d + E + 2 ∧
      digit p j ((∑ i, binaryEmbed s i * x i) + (e + t)) =
        (∑ i, binaryEmbed s i * digit p j (x i)) + (f + digit p j t) := by
  obtain ⟨c,hc,hc'⟩ := many h (fun i ↦ binaryEmbed s i * x i) (e + t) Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hc
  obtain ⟨b,hb,hb'⟩ := plus h e t
  have hd (i : Fin d) : digit p j (binaryEmbed s i * x i) = binaryEmbed s i * digit p j (x i) := by
    cases hi : s i <;> simp [binaryEmbed,hi,zero]
  refine ⟨digit p j e + ((b+c : ℕ) : P),?_,?_⟩
  · refine (centeredRepr_add_natAbs_le _ _).trans ((Nat.add_le_add (small h e)
      (centeredRepr_natCast_natAbs_le _)).trans ?_)
    omega
  rw [hc',hb',Nat.cast_add]
  simp only [hd]
  abel

end

end FormalProof4FHE.LWE.GSWOneCircular.WordPacking
