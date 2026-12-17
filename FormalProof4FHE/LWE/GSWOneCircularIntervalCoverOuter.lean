import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverGrid

/-! # Compiling short representations of uniform outer products -/

open OracleComp
open scoped Classical BigOperators FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Grid
open Tensor.Frame Recycle Third
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

section Finite
variable {n r q w : ℕ} [NeZero q]
local notation "V" => (Fin n → ZMod q)
local notation "M" => Matrix (Fin n) (Fin r) (ZMod q)

abbrev Algorithm (q n r : ℕ) :=
  Matrix (Fin n) (Fin r) (ZMod q) → (Fin n → ZMod q) → (Fin n → ZMod q) → Coeff r

variable (F : Algorithm q n r) (D : Box q n) (A : Matrix (Fin n) (Fin r) (ZMod q))

def solves (B : ℕ) (z : M × V × V) : Prop :=
  let H := F z.1 z.2.1 z.2.2
  (∀ t, (H t).natAbs ≤ B) ∧
  ∀ i j, phi z.1 (fun t ↦ H t) i j = z.2.1 i * z.2.2 j

def combine (t : Fraction.Index r) : ℤ :=
  D.m * ((F A D.x D.y t + F A D.x' D.y' t) - (F A D.x' D.y t + F A D.x D.y' t))

omit [NeZero q] in
theorem exact_image {a b B : ℕ} {u v : Fin n} (hd : fits u v a b D)
    (hc : corners (solves F B) D A) (i j : Fin n) :
    phi A (fun t ↦ combine F D A t) i j = if i = u ∧ j = v then 2^a else 0 := by
  have he (X Y Z T : Coeff r) (m : ℕ) :
      phi A (fun t ↦ ((m : ℤ) * ((X t + Y t) - (Z t + T t)) : ℤ)) i j =
        m * ((phi A (fun t ↦ X t) i j + phi A (fun t ↦ Y t) i j) -
          (phi A (fun t ↦ Z t) i j + phi A (fun t ↦ T t) i j)) := by
    simp only [phi,Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_add,mul_assoc,
      sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum,mul_sub,mul_add]
  unfold combine
  rw [he, hc.1.1.2, hc.2.2.2, hc.1.2.2, hc.2.1.2, ← hd.2 i j]
  ring

omit [NeZero q] in
theorem small {a b B : ℕ} {u v : Fin n} (hd : fits u v a b D)
    (hc : corners (solves F B) D A) (t : Fraction.Index r) :
    (combine F D A t).natAbs ≤ 2^(2*b) * (4*B) := by
  rw [combine,Int.natAbs_mul,Int.natAbs_natCast]
  apply Nat.mul_le_mul hd.1.le
  have h₁ := hc.1.1.1 t
  have h₂ := hc.2.2.1 t
  have h₃ := hc.1.2.1 t
  have h₄ := hc.2.1.1 t
  dsimp only at h₁ h₂ h₃ h₄
  omega

theorem score_bound {a b B : ℕ} {u v : Fin n} (hd : fits u v a b D)
    (hc : corners (solves F B) D A) (E : ℕ) :
    score A (fun t ↦ combine F D A t) u v (2^a) E ≤
      r*r*(2^(2*b) * (4*B))*(E*E) + (1+n) := by
  let H := fun t ↦ (combine F D A t : ZMod q)
  have he (i j : Fin n) : Gates.Correction.discrepancy (rows.symm A) (model H) u v (2^a) i j = 0 := by
    rw [Gates.Correction.discrepancy, sub_eq_zero, Nat.cast_pow, Nat.cast_ofNat,
      ← exact_image F D A hd hc]
    simp only [imageAt, reduced, ZMod.coe_valMinAbs]
    rfl
  change score A H u v (2^a) E ≤ _
  simp only [score,he,ZMod.val_zero,Finset.sum_const_zero,add_zero]
  refine Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) _
  simpa only [Fraction.Index,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,smul_eq_mul] using Finset.sum_le_sum (s := Finset.univ)
      (fun t _ ↦ (minimal (q := q) (combine F D A t)).trans (small F D A hd hc t))

def cost (w c : ℕ) :=
  let d := c+c+adder w
  d + (d+scaleCost w) + adder w + scaleCost w

theorem size {c : ℕ} (hq : q = 2^w) (t : Fraction.Index r)
    (hs : ∀ x y, Has (batch q n r w) w (fun z ↦ (F z.1 x y t : ZMod q)) c) :
    Has (batch q n r w) w (fun z ↦ (combine F D z.1 t : ZMod q)) (cost w c) := by
  simp only [combine,Int.cast_mul,Int.cast_natCast,Int.cast_add,sub_eq_add_neg,Int.cast_neg]
  exact times hq (plus hq (plus hq (hs D.x D.y) (hs D.x' D.y'))
    (negate hq (plus hq (hs D.x' D.y) (hs D.x D.y')))) _

end Finite

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Grid
