import FormalProof4FHE.LWE.GSWOneCircularRelativeSeedSecurity

/-! # Representing centered digit differences with one signed carry -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RadixDrift
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open WordPacking (digit number)
open LatticeCrypto (centeredRepr)

/-! ## One signed carry for a centered digit difference -/

section

variable {p q L d : ℕ} [NeZero p] [NeZero q]
local notation "Q" => ZMod q
local notation "P" => ZMod p
local notation "mag" x:arg => Int.natAbs (centeredRepr x)
local notation "Words" => Fin L → ZMod p
local notation "Tall" => Fin L → ZMod q

def collect (p : ℕ) (x : Tall) : Q := ∑ i, (p:Q)^i.val * x i

def assemble (q : ℕ) (x : Words) : ZMod q := ↑(number x 0)

def unpack (p L : ℕ) (x : Q) : Fin L → ZMod p := fun i ↦ digit p i.val x

omit [NeZero q] [NeZero p] in
theorem assemble_eq (x : Words) :
    assemble q x = collect p (fun i ↦ ((x i).val : Q)) := by
  simp only [assemble,number,mul_zero,add_zero,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,collect]

omit [NeZero q] in
theorem digit_eq (hq : q = p^L) (x : Words) : unpack p L (assemble q x) = x :=
  funext fun i ↦ WordPacking.unpack hq.symm.dvd x 0 i

theorem onto (hq : q = p^L) : Function.Surjective (assemble (p := p) (L := L) q) := by
  intro y
  let e := WordPacking.equiv (p := p) (L := L) (h := 1) (q := q) (by simpa using hq)
  obtain ⟨⟨x,z⟩,rfl⟩ := e.surjective y
  have hz : z = 0 := Subsingleton.elim _ _
  refine ⟨x,?_⟩
  rw [hz]
  change assemble q x = WordPacking.combine q (x,(0 : ZMod 1))
  simp [assemble,WordPacking.combine]

theorem inverse (hq : q = p^L) (y : Q) : assemble q (unpack p L y) = y := by
  obtain ⟨x,rfl⟩ := onto hq y
  rw [digit_eq hq]

theorem unit (x y : P) :
    ∃ t : ℤ, t.natAbs ≤ 1 ∧
      (x.val : ℤ) - y.val = centeredRepr (x-y) + p*t := by
  have hd : (p : ℤ) ∣ (x.val : ℤ) - y.val - centeredRepr (x-y) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_sub,Int.cast_natCast,
      Int.cast_natCast,← LatticeCrypto.centeredRepr_intCast]
    simp
  obtain ⟨t,ht⟩ := hd
  refine ⟨t,?_,by omega⟩
  have hm : mag (x-y) ≤ (x-y).val := by
    simpa using centeredRepr_natCast_natAbs_le (q := p) (x-y).val
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hz := ZMod.val_lt (x-y)
  by_contra hh
  rcases show t ≤ -2 ∨ 2 ≤ t by omega with h|h
  · have h' := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg p)
    omega
  have h' := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg p)
  omega

end

/-! ## Propagating a single carry to the next digit -/

section

variable {p q L d : ℕ} [NeZero p] [NeZero q]
local notation "Q" => ZMod q
local notation "mag" x:arg => Int.natAbs (centeredRepr x)
local notation "Words" => Fin L → ZMod p
local notation "Tall" => Fin L → ZMod q

def shift (x : Tall) : Tall := fun i ↦ if 0 < i.val then x ⟨i.val-1,by omega⟩ else 0

omit [NeZero q] in
theorem shift_succ (x : Fin (L+1) → Q) (i : Fin L) : shift x i.succ = x i.castSucc := by
  simp only [shift,Fin.val_succ,Nat.succ_pos,ite_true]
  rfl

omit [NeZero q] [NeZero p] in
theorem collect_shift (hq : q = p^L) (x : Tall) :
    collect p (shift x) = (p:Q) * collect p x := by
  cases L with
  | zero => simp [collect]
  | succ L =>
    have hz : (p:Q)^(L+1) = 0 := by rw [← Nat.cast_pow,← hq,ZMod.natCast_self]
    rw [collect,Fin.sum_univ_succ,collect,Fin.sum_univ_castSucc,shift_zero x,
      mul_zero,zero_add,mul_add,Finset.mul_sum]
    simp only [Fin.val_succ,Fin.val_last,Fin.val_castSucc,shift_succ]
    rw [← mul_assoc,← pow_succ',hz,zero_mul,add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ',mul_assoc]
where
  shift_zero {t : ℕ} (z : Fin (t+1) → Q) : shift z 0 = 0 := by simp [shift]

omit [NeZero q] [NeZero p] in
theorem collect_add (x y : Tall) : collect p (x+y) = collect p x + collect p y := by
  simp only [collect,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem shift_small (t : Fin L → ℤ) (ht : ∀ i, (t i).natAbs ≤ 1) (i : Fin L) :
    mag (shift (fun j ↦ (t j : Q)) i) ≤ 1 := by
  rw [shift]
  split
  · exact (centeredRepr_intCast_natAbs_le _).trans (ht _)
  simpa using (centeredRepr_natCast_natAbs_le (q := q) 0).trans (by decide : 0 ≤ 1)

theorem nearby (hq : q = p^L) (x y : Words) {B : ℕ} (hb : ∀ i, mag (x i - y i) ≤ B) :
    ∃ f : Tall, (∀ i, mag (f i) ≤ B+1) ∧ assemble q x = assemble q y + collect p f := by
  choose t ht he using fun i ↦ unit (x i) (y i)
  let u : Tall := fun i ↦ (centeredRepr (x i - y i) : Q)
  let v : Tall := fun i ↦ (t i : Q)
  refine ⟨u + shift v,fun i ↦ ?_,?_⟩
  · exact (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add
      ((centeredRepr_intCast_natAbs_le _).trans (hb i)) (shift_small t ht i))
  rw [assemble_eq,assemble_eq,collect_add,collect_shift hq]
  simp only [collect,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : ((x i).val : Q) - (y i).val = u i + (p:Q) * v i := by
    simpa only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
      congrArg (fun a : ℤ ↦ (a : Q)) (he i)
  rw [sub_eq_iff_eq_add.mp hi]
  ring

end

end FormalProof4FHE.LWE.GSWOneCircular.RadixDrift
