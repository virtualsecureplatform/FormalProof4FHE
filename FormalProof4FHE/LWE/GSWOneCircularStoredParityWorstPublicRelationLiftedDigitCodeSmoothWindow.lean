import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitCodeSmoothObserver

/-! # Short support for bounded offsets and triangular padding -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
open GSWSelfKey Prediction BoundedMoment GSWSampling Security
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open TFHE.NoiseBounds LatticeCrypto
variable {q m n : ℕ} [NeZero m]
local notation "R" => ZMod q
local notation "U" => Prediction.Bits n
local notation "Tape" => Fin n → Fin m × Fin m
local notation "Dice" => Fin m × Fin m

variable {Y : Type} [AddCommGroup Y] [Fintype Y]
local notation "K" => (Fintype.card Y : ℝ)
local notation "Rows" => Fin n → Y
local notation "Coins" => (Fin n → Y) × (Fin n → Fin m × Fin m)

def interval (q B : ℕ) : Finset (ZMod q) :=
  (Finset.Icc (-(B:ℤ)) (B:ℤ)).image fun z : ℤ ↦ (z : ZMod q)

theorem interval_card (q B : ℕ) : (interval q B).card ≤ 2*B+1 := by
  refine Finset.card_image_le.trans ?_
  rw [Int.card_Icc]
  omega

omit [NeZero m] in
theorem in_window (e : U → R) (a : Tape) (s : U) {E : ℕ}
    (he : ∃ l : ℤ, (l:R) = e s ∧ l.natAbs ≤ E) (z : ℤ) (hz : z.natAbs ≤ E) :
    head e a s + (z:R) ∈ interval q (E+E+n*(m+m)) := by
  obtain ⟨l,hl,hb⟩ := he
  let d := fun i : Fin n ↦ if s i then (a i).1.val + (a i).2.val else 0
  have hd : (∑ i, d i) ≤ n*(m+m) := by
    have hu (i) : d i ≤ m+m := by
      unfold d
      split
      · exact Nat.add_le_add (a i).1.isLt.le (a i).2.isLt.le
      exact Nat.zero_le _
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hu i)
  refine Finset.mem_image.mpr ⟨l + (↑(∑ i, d i) : ℤ) + z,?_,?_⟩
  · rw [Finset.mem_Icc]; omega
  rw [Int.cast_add,Int.cast_add,hl,Int.cast_natCast]
  simp only [Nat.cast_sum,d,Nat.cast_ite,Nat.cast_add,
    Nat.cast_zero,head,pad]

variable [NeZero q]

theorem bounded_gap (hm : m ≤ q) (e : U → R) (b : Y) (z : ℤ)
    (F : (Coins) → Y × R → ℝ) (hf : ∀ w y, |F w y| ≤ 1)
    {E : ℕ} (he : ∀ s, ∃ l : ℤ, (l:R) = e s ∧ l.natAbs ≤ E) (hz : z.natAbs ≤ E) :
    gap e (b,(z:R)) F ^ 2 ≤
      (2 * ((E:ℝ)+E+n*((m:ℝ)+m))+1) *
        (2*K / (2:ℝ)^n + 2 * (E:ℝ) / (m:ℝ)^2) := by
  let S := interval q (E+E+n*(m+m))
  have hs (a : Tape) (s : U) : head e a s ∈ S ∧ head e a s + (z:R) ∈ S := by
    refine ⟨?_,in_window e a s (he s) z hz⟩
    simpa only [Int.cast_zero,add_zero] using in_window e a s (he s) 0 (Nat.zero_le E)
  refine (statistical_bound hm e b z F hf S hs).trans ?_
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact_mod_cast interval_card q (E+E+n*(m+m))
  gcongr

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse.ModularCode.Smooth
