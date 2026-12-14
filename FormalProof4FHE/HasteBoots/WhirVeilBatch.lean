module
public import FormalProof4FHE.HasteBoots.WhirOodBinding

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirVeilBatch
open WhirGoldFour (K)
open WhirAuxLinear (poly)
open Finset Polynomial MeasureTheory InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirPriorScalars (rate)
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {m : ℕ}

/-- Clear the denominators of the VEIL batch equation. -/
def denom (x : Fin m → F) (s : Finset (Fin m)) : F[X] := ∏ i ∈ s, (X - C (x i))

def gap (p q : F[X]) (x y : Fin m → F) :=
  q * denom x univ - ∑ i, (p - C (y i)) * denom x (univ.erase i)

def Check (p q : F[X]) (x y : Fin m → F) (z : F) :=
  (∀ i, z - x i ≠ 0) ∧ q.eval z = ∑ i, (p.eval z - y i) * (z - x i)⁻¹

theorem evalDenom (x : Fin m → F) (s : Finset (Fin m)) (z : F) :
    (denom x s).eval z = ∏ i ∈ s, (z - x i) := by
  simp only [denom,eval_prod,eval_sub,eval_X,eval_C]

theorem root {p q : F[X]} {x y : Fin m → F} {z : F} (ok : Check p q x y z) :
    (gap p q x y).eval z = 0 := by
  rw [gap,eval_sub,eval_mul,eval_finsetSum,sub_eq_zero,ok.2,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [eval_mul,eval_sub,eval_C,evalDenom,evalDenom,← mul_prod_erase _ _ (mem_univ i),
    mul_assoc,← mul_assoc (z - x i)⁻¹,inv_mul_cancel₀ (ok.1 i),one_mul]

theorem exactAt {p q : F[X]} {x y : Fin m → F} (inj : Function.Injective x)
    (eq : gap p q x y = 0) (i : Fin m) : p.eval (x i) = y i := by
  have hit := congrArg (Polynomial.eval (x i)) eq
  simp only [gap,eval_sub,eval_mul,evalDenom,eval_finsetSum,eval_C,eval_zero] at hit
  have h : ∏ j, (x i - x j) = 0 := prod_eq_zero (mem_univ i) (sub_self _)
  rw [h,mul_zero,zero_sub,neg_eq_zero,sum_eq_single i] at hit
  · have nz : ∏ j ∈ univ.erase i, (x i - x j) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr (fun e => (mem_erase.mp hj).1 (inj e).symm)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hit).resolve_right nz)
  · intro j _ ne
    rw [prod_eq_zero (mem_erase.mpr ⟨ne.symm,mem_univ i⟩) (sub_self (x i)),mul_zero]
  · simp

theorem denomDegree (x : Fin m → F) (s : Finset (Fin m)) :
    (denom x s).natDegree ≤ s.card := by
  refine (natDegree_prod_le _ _).trans ?_
  simp

theorem degree {p q : F[X]} {n : ℕ} (hp : p.natDegree ≤ n+1) (hq : q.natDegree ≤ n)
    (x y : Fin m → F) : (gap p q x y).natDegree ≤ n+m := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans (Nat.add_le_add hq ?_)
    simpa using denomDegree x univ
  apply natDegree_sum_le_of_forall_le
  intro i _
  have h := denomDegree x (univ.erase i)
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at h
  have a := (natDegree_sub_le p (C (y i))).trans (max_le hp (by simp))
  have pos := i.isLt
  exact natDegree_mul_le.trans ((Nat.add_le_add a h).trans (by omega))

theorem count [Fintype F] {p q : F[X]} {n : ℕ}
    (hp : p.natDegree ≤ n+1) (hq : q.natDegree ≤ n) (x y : Fin m → F) :
    (univ.filter fun z => Check p q x y z ∧ Function.Injective x ∧
      ∃ i, p.eval (x i) ≠ y i).card ≤ n+m := by
  by_cases eq : gap p q x y = 0
  · have empty : (univ.filter fun z => Check p q x y z ∧ Function.Injective x ∧
        ∃ i, p.eval (x i) ≠ y i) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      obtain ⟨_,inj,i,ne⟩ := (mem_filter.mp hz).2
      exact ne (exactAt inj eq i)
    rw [empty,card_empty]
    exact Nat.zero_le _
  refine (card_le_degree_of_subset_roots (p := gap p q x y) ?_).trans (degree hp hq x y)
  intro z hz
  exact (mem_roots eq).mpr (root (mem_filter.mp hz).2.1)

/-- Backward pass of the batch inversion. At the last cell of each
prefix the stored prefix product omits exactly that cell. -/
def backward : (n : ℕ) → (Fin n → F) → (Fin n → F) → F → F → F
  | 0, _, _, _, acc => acc
  | n+1, d, v, inv, acc =>
    let prior := fun i : Fin n => d i.castSucc
    let factor := (∏ i, prior i) * inv
    backward n prior (fun i => v i.castSucc) (inv * d (Fin.last n))
      (acc + v (Fin.last n) * factor)

theorem invert (d v : Fin m → F) (acc : F) (ok : ∀ i, d i ≠ 0) :
    backward m d v (∏ i, d i)⁻¹ acc = acc + ∑ i, v i * (d i)⁻¹ := by
  induction m generalizing acc with
  | zero => simp [backward]
  | succ n ih =>
    let prior := fun i : Fin n => d i.castSucc
    have nz : ∏ i, prior i ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => ok i.castSucc)
    have last := ok (Fin.last n)
    have prod : ∏ i, d i = (∏ i, prior i) * d (Fin.last n) := Fin.prod_univ_castSucc d
    rw [prod,backward]
    have inv : ((∏ i, prior i) * d (Fin.last n))⁻¹ * d (Fin.last n) = (∏ i, prior i)⁻¹ := by
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ last, mul_one]
    have factor : (∏ i, prior i) * ((∏ i, prior i) * d (Fin.last n))⁻¹ = (d (Fin.last n))⁻¹ := by
      rw [mul_inv,← mul_assoc,mul_inv_cancel₀ nz,one_mul]
    rw [inv,factor,ih _ _ _ (fun i => ok i.castSucc),Fin.sum_univ_castSucc (n := n)]
    abel

def Verify (p q : F[X]) (x y : Fin m → F) (z : F) :=
  if m = 0 then True else
    let d := fun i => z - x i
    (∀ i, d i ≠ 0) ∧ q.eval z =
      backward m d (fun i => p.eval z - y i) (∏ i, d i)⁻¹ 0

theorem checked {p q : F[X]} {x y : Fin m → F} {z : F} (ok : Verify p q x y z)
    (i : Fin m) : Check p q x y z := by
  have ne : m ≠ 0 := by have := i.isLt; omega
  rw [Verify,ite_eq_right ne] at ok
  exact ⟨ok.1,ok.2.trans ((invert _ _ _ ok.1).trans (zero_add _))⟩

def Bad (p q : F[X]) (x y : Fin m → F) (z : F) :=
  Verify p q x y z ∧ Function.Injective x ∧ ∃ i, p.eval (x i) ≠ y i

theorem verifyCount [Fintype F] {p q : F[X]} {n : ℕ}
    (hp : p.natDegree ≤ n+1) (hq : q.natDegree ≤ n) (x y : Fin m → F) :
    (univ.filter (Bad p q x y)).card ≤ n+m := by
  refine (card_le_card ?_).trans (count hp hq x y)
  intro z hz
  obtain ⟨ok,inj,i,ne⟩ := (mem_filter.mp hz).2
  exact mem_filter.mpr ⟨mem_univ _,checked ok i,inj,i,ne⟩

/-- The 228 tail coefficients and the 227 quotient coefficients are
fixed before the batch challenge. At most 106 distinct two-cell blocks
remain after deduplication. -/
structure Payload where
  tail : Fin 228 → K
  quotient : Fin 227 → K
  size : ℕ
  fits : size ≤ 212
  x : Fin size → K
  y : Fin size → K

abbrev Payload.bad (a : Payload) := Bad (poly a.tail) (poly a.quotient) a.x a.y

theorem bound (a : Payload) : (univ.filter a.bad).card ≤ 438 := by
  refine (verifyCount (n := 226)
    (WhirFoldTransfer.poly_degree (by decide) a.tail)
    (WhirFoldTransfer.poly_degree (by decide) a.quotient) a.x a.y).trans ?_
  have := a.fits
  omega

open WhirSharedMachine (history shared)
open WhirPriorScalars (Request View Ready)
def tag := utf8 "LiftWHIR VEIL 2026-448 batch z"

variable {S R : Type} {r : ℕ} (pr : Digest) (step : S → OracleMachine.Command S R)
    (start : S) (q : ℕ)

theorem sound (plan : Fin r → Request) (read : Input → View r → Payload) :
    ∃ exc : Set World, law exc ≤ rate q 438 ∧
    ∀ u ∉ exc, ∀ pre post z,
      WhirGamma.completed pr tag pre post z (shared u) (history step q start u).2 →
      ∀ v, Ready pr pre plan u v →
      let a := read pre v
      Verify (poly a.tail) (poly a.quotient) a.x a.y z → Function.Injective a.x →
      ∀ i, (poly a.tail).eval (a.x i) = a.y i := by
  obtain ⟨e,sz,good⟩ := WhirPriorScalars.charge pr step start q tag plan
    (fun pre v => (read pre v).bad) 438 (fun _ _ => bound _)
  refine ⟨e,sz,?_⟩
  intro u out pre post z done v ready a ok inj i
  exact by_contra fun ne => good u out pre post z done v ready ⟨ok,inj,i,ne⟩

end
end FormalProof4FHE.HasteBoots.WhirVeilBatch
