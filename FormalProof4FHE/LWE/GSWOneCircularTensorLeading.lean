import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import FormalProof4FHE.LWE.GSWOneCircularTensorUniform

/-! # Probability of invertible leading mask blocks over powers of two -/

open Matrix
open scoped Classical BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame.Leading
open Remix

abbrev Sq (q n : ℕ) := Mask q n n
abbrev UnitsAt (q n : ℕ) := (Sq q n)ˣ

def count (n : ℕ) := ∏ i : Fin n, (2^n - 2^i.val : ℕ)

theorem recurrence (n : ℕ) :
    count (n+1) = (2^(n+1)-1)*2^n*count n := by
  rw [count, Fin.prod_univ_succ, count]
  simp only [Fin.val_zero,Fin.val_succ,pow_zero]
  rw [mul_assoc]
  congr 1
  have he (i : Fin n) : 2^(n+1) - 2^(i.val+1) = 2*(2^n - 2^i.val : ℕ) := by
    rw [pow_succ',pow_succ',Nat.mul_sub]
  simp only [he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem count_bound (n : ℕ) : 2^(n*n) ≤ (n+1)*count n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have hl : n+2 ≤ 2^(n+1) := by
      clear ih
      induction n with
      | zero => decide
      | succ m hm => rw [pow_succ]; omega
    have hu : (n+1)*2^(n+1) ≤ (n+2)*(2^(n+1)-1) := by
      rw [Nat.mul_sub]
      exact Nat.le_sub_of_add_le (by nlinarith)
    rw [show (n+1)*(n+1) = n*n + (n+1) + n by ring, pow_add, pow_add, recurrence]
    calc
      _ ≤ _ := Nat.mul_le_mul_right (2^n) (Nat.mul_le_mul_right (2^(n+1)) ih)
      _ = (n+1)*2^(n+1)*(2^n*count n) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hu
      _ = _ := by ring

theorem binary (n : ℕ) :
    Fintype.card (Sq 2 n) ≤ (n+1)*Fintype.card (UnitsAt 2 n) := by
  have hc := Matrix.card_GL_field (𝔽 := ZMod 2) n
  change Nat.card (UnitsAt 2 n) = _ at hc
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Matrix.card_matrix,
    hc]
  simpa [ZMod.card,Nat.card_eq_fintype_card,count] using count_bound n

variable {q : ℕ} [NeZero q]

def parity (h : 2 ∣ q) (n : ℕ) : Sq q n →+* Sq 2 n :=
  (ZMod.castHom h (ZMod 2)).mapMatrix

omit [NeZero q] in
theorem onto (h : 2 ∣ q) (n : ℕ) : Function.Surjective (parity h n) := by
  intro X
  refine ⟨X.map (fun z ↦ (z.val : ZMod q)), ?_⟩
  ext i j
  change ZMod.castHom h (ZMod 2) ((X i j).val : ZMod q) = X i j
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem unit_of_parity {L n : ℕ} (h : 2 ∣ q) (hq : q = 2^L) (X : Sq q n)
    (hu : IsUnit (parity h n X)) : IsUnit X := by
  rw [Matrix.isUnit_iff_isUnit_det] at hu ⊢
  unfold parity at hu
  rw [← RingHom.map_det] at hu
  have he : X.det.val % 2 = 1 := by
    by_contra hn
    have hd : 2 ∣ X.det.val := Nat.dvd_of_mod_eq_zero (by omega)
    apply hu.ne_zero
    rw [← ZMod.natCast_zmod_val X.det, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hc : Nat.Coprime X.det.val q := by
    conv_rhs => rw [hq]
    exact (Nat.odd_iff.mpr he).coprime_two_right.pow_right L
  simpa using (ZMod.isUnit_iff_coprime X.det.val q).mpr hc

noncomputable def split {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (h : Function.Surjective f) : X ≃ Y × f.ker where
  toFun x := (f x, ⟨x - (h (f x)).choose, by
    rw [AddMonoidHom.mem_ker,map_sub,(h (f x)).choose_spec,sub_self]⟩)
  invFun p := p.2.val + (h p.1).choose
  left_inv x := sub_add_cancel _ _
  right_inv := by
    rintro ⟨y,⟨x,hx⟩⟩
    have he : f (x + (h y).choose) = y := by
      rw [map_add, AddMonoidHom.mem_ker.mp hx, zero_add, (h y).choose_spec]
    simp only [he, add_sub_cancel_right]

theorem fraction {L : ℕ} (hq : q = 2^L) (hl : 0 < L) (n : ℕ) :
    Fintype.card (Sq q n) ≤ (n+1)*Fintype.card (UnitsAt q n) := by
  have h : 2 ∣ q := hq.symm ▸ dvd_pow_self 2 (by omega : L ≠ 0)
  let f := (parity h n).toAddMonoidHom
  let e := split f (onto h n)
  let g (p : UnitsAt 2 n × f.ker) := e.symm (p.1.val,p.2)
  have hg (p : UnitsAt 2 n × f.ker) : IsUnit (g p) := by
    apply unit_of_parity h hq
    have he : parity h n (g p) = p.1.val := congrArg Prod.fst (e.apply_symm_apply (p.1.val,p.2))
    rw [he]
    exact p.1.isUnit
  have hi : Function.Injective (fun p ↦ (hg p).unit) := by
    intro p z he
    have hv : g p = g z := congrArg Units.val he
    obtain ⟨h1,h2⟩ := Prod.mk.inj (e.symm.injective hv)
    exact Prod.ext (Units.ext h1) h2
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_prod] at hc
  rw [Fintype.card_congr e,Fintype.card_prod]
  exact (Nat.mul_le_mul_right _ (binary n)).trans
    ((le_of_eq (mul_assoc _ _ _)).trans (Nat.mul_le_mul_left _ hc))

end FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame.Leading
