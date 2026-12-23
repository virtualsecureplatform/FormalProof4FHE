import FormalProof4FHE.LWE.GSWOneCircularWeightedList

/-! # Retaining every quadratic term incident to a selected set of coordinates -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.HighRow.Incident
open Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open GSWSelfKey Extrapolate ListShift
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small)
open IntervalCover.Circuit (HardAt)

section Generic
variable {n q : ℕ} [NeZero q] (S : Finset (Fin n)) (s : Fin n → Bool) (a : ℕ)
local notation "R" => Nat.choose n 2
local notation "Raw" => BatchTranscript (ZMod q) n (n.choose 2)
local notation "BMat" => Matrix (Triangle.Index n) (Triangle.Index n) (ZMod q)

def outside (i : Fin n) := if i ∈ S then false else s i

def centerAt (b : S → Bool) : Vec q n :=
  fun i ↦ if h : i ∈ S then -(if b ⟨i,h⟩ then 1 else 0) else 0

def retained : Vec q R := signal a s - signal a (outside S s)

omit [NeZero q] in
theorem entry (i j : Fin n) (h : i < j) :
    retained (q := q) S s a (rank i j h) =
      if i ∈ S ∨ j ∈ S then signal a s (rank i j h) else 0 := by
  simp only [retained, Pi.sub_apply, signal_rank]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi,hj,outside,binaryEmbed]

def translation (B : BMat) (b : S → Bool) : Raw :=
  (Tangent.slope a (centerAt S b) * B, Tangent.outer a (centerAt S b) ᵥ* B)

omit [NeZero q] in
theorem phase (B : BMat) :
    let z := translation S a B (fun i ↦ s i)
    z.2 - binaryEmbed s ᵥ* z.1 = retained S s a ᵥ* B := by
  let g : Vec q n := centerAt S (fun i ↦ s i)
  have he : g + binaryEmbed s = binaryEmbed (outside S s) := by
    funext i
    by_cases hi : i ∈ S <;> simp [g, centerAt, binaryEmbed, outside, hi]
  have hz : Tangent.outer a (g + binaryEmbed s) = -signal a (outside S s) := by
    rw [he]
    funext c
    obtain ⟨i,j,h,rfl⟩ := covers c
    simp [Tangent.outer, Half.pair_rank, signal_rank]
  change Tangent.outer a g ᵥ* B - binaryEmbed s ᵥ* (Tangent.slope a g * B) = _
  rw [← vecMul_vecMul, ← sub_vecMul, ← Tangent.phase a s g, hz, retained]
  congr 1
  abel

theorem law (B : BMat) (χ : ProbComp (ZMod q)) (K : Raw → ProbComp Bool) :
    score (Tangent.Twin.fixed χ R s) (shifted K (translation S a B (fun i ↦ s i))) =
    score (Tangent.Twin.fixed χ R s) (shifted K (0, retained S s a ᵥ* B)) := by
  let z := translation S a B (fun i ↦ s i)
  have h : z.2 - binaryEmbed s ᵥ* z.1 = retained S s a ᵥ* B := phase S s a B
  unfold score
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  simp only [Tangent.Twin.fixed, bind_assoc, pure_bind, shifted, Prod.mk_add_mk, add_zero]
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross _ (AddGroup.addRight_bijective z.1)]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun e ↦ ?_
  rw [vecMul_add, ← h]
  change evalDist (K (A+z.1, binaryEmbed s ᵥ* A + e + z.2)) = _
  congr 3
  abel

end Generic

abbrev Block (k : ℕ) := Coeff k → Finset (Fin (dimension k))

noncomputable def slots (c : ℕ) : Polynomial ℕ := (Polynomial.X + 1)^c

variable (O : ∀ k, ViewObserver k) (k c : ℕ) (S : Block k)

def Fits := ∀ B, (S B).card ≤ c * Nat.log 2 (k+1)

noncomputable def encodeBits (h : Fits k c S) (B : Coeff k) :
    (↥(S B) → Bool) ↪ Fin ((slots c).eval k) := by
  have hc : Fintype.card (↥(S B) → Bool) ≤ (slots c).eval k := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, slots,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) (h B)).trans ?_
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)) _
  exact (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hc)

noncomputable def menu (h : Fits k c S) : Menu k ((slots c).eval k) where
  choices B j := translation (S B) (cutoff k) B (Function.invFun (encodeBits k c S h B) j)
  pick B s := encodeBits k c S h B (fun i ↦ s i)

noncomputable def gap :=
  |𝔼 B : Coeff k, 𝔼 s : Fin (dimension k) → Bool,
    (response O k B s (exactShift k B s) -
     response O k B s (0, retained (S B) s (cutoff k) ᵥ* B))|

theorem identity (h : Fits k c S) : ListShift.residual O k (menu k c S h) = gap O k S := by
  have he (B : Coeff k) (s : Fin (dimension k) → Bool) :
      response O k B s ((menu k c S h).choices B ((menu k c S h).pick B s)) =
      response O k B s (0, retained (S B) s (cutoff k) ᵥ* B) := by
    simp only [menu, Function.leftInverse_invFun (encodeBits k c S h B).injective
      (fun i ↦ s i)]
    exact law (S B) s (cutoff k) B (narrow k) (FreeMask.check k O B)
  simp only [ListShift.residual, gap, he]

theorem circular_iff_outside {P : Polynomial ℕ} (hl : HardAt samples) (hd : Small O P)
    (blocks : ∀ j, Block j) (h : ∀ j, Fits j c (blocks j)) :
    negligible (fun j ↦ ENNReal.ofReal (advantage (native j) (dimension j)
      (publicSamples j) (fresh j) (O j))) ↔
    negligible (fun j ↦ ENNReal.ofReal (gap O j (blocks j))) := by
  rw [ListShift.circular_iff_residual O hl hd (slots c) (fun j ↦ menu j c (blocks j) (h j))]
  simp_rw [fun j ↦ identity O j c (blocks j) (h j)]

end FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.HighRow.Incident
