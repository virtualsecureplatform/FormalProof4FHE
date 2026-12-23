import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverTargets
import FormalProof4FHE.LWE.GSWOneCircularHintGramDivisor

/-! # Lifting a public outer product calculation from the low bits of helper masks -/

open OracleComp
open scoped Classical BigOperators FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Grid.Low
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Hint.Gram.Moment.Divisor (Masks reduce uniform)
open Tensor.Frame.Divisor (kill)
open Recycle (rows)

variable {d q n r w l : ℕ} [NeZero d] [NeZero q] (h : d ∣ q)

def inflate (H : Fraction.Index r → ZMod d) : Third.Digits q r :=
  fun t ↦ ((q/d : ℕ) : ZMod q) * (H t).val

theorem scaled (z : ZMod q) (y : ZMod d) (he : ZMod.castHom h (ZMod d) z = y) :
    ((q/d : ℕ) : ZMod q) * (y.val : ZMod q) = ((q/d : ℕ) : ZMod q) * z := by
  rw [← sub_eq_zero,← mul_sub]
  apply kill h
  simp only [map_sub,map_natCast,ZMod.natCast_zmod_val,he,sub_self]

variable (F : Algorithm d n r) (D : Box d n) (A : Masks q n r)

def output (h : d ∣ q) (F : Algorithm d n r) (D : Box d n) (A : Masks q n r) :=
  inflate (q := q) (d := d) (fun t ↦ combine F D (reduce h n r A) t)

theorem image {a b B : ℕ} {u v : Fin n} (hd : fits u v a b D)
    (hc : corners (solves F B) D (reduce h n r A)) (i j : Fin n) :
    Third.phi A (output h F D A) i j =
      if i = u ∧ j = v then ((q/d * 2^a : ℕ) : ZMod q) else 0 := by
  let Z := combine F D (reduce h n r A)
  have he (t : Fraction.Index r) : output h F D A t =
      ((q/d : ℕ) : ZMod q) * (Z t : ZMod q) :=
    scaled h (Z t) (Z t) (by rw [map_intCast])
  have ht : ZMod.castHom h (ZMod d) (Third.phi A (fun t ↦ Z t) i j -
      if i = u ∧ j = v then 2^a else 0) = 0 := by
    rw [map_sub,apply_ite (ZMod.castHom h (ZMod d)),map_pow,map_ofNat,map_zero,sub_eq_zero,← exact_image F D _ hd hc]
    simp only [Third.phi,map_sum,map_mul,map_intCast,Z,reduce,
      AddMonoidHom.coe_mk,ZeroHom.coe_mk,Matrix.map_apply]
  have hz := kill h _ ht
  rw [mul_sub,sub_eq_zero] at hz
  simp only [Third.phi,he,mul_assoc,← Finset.mul_sum, Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [← Third.phi, hz]
  split <;> simp

theorem score_le {a b B : ℕ} {u v : Fin n} (hd : fits u v a b D)
    (hc : corners (solves F B) D (reduce h n r A)) (E : ℕ) :
    score A (output h F D A) u v (q/d * 2^a) E ≤
      (q/d) * (r*r*(2^(2*b) * (4*B))*(E*E) + (1+n)) := by
  have he (i j : Fin n) : Gates.Correction.discrepancy (rows.symm A)
      (model (output h F D A)) u v (q/d * 2^a) i j = 0 := by
    rw [Gates.Correction.discrepancy, sub_eq_zero, ← image h F D A hd hc]
    simp only [Tensor.Frame.imageAt, reduced, ZMod.coe_valMinAbs]
    rfl
  have hp : 0 < q/d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) h) (NeZero.pos d)
  simp only [score,he,ZMod.val_zero,Finset.sum_const_zero,add_zero]
  rw [mul_add,← mul_assoc (q/d) _ (E*E),mul_left_comm (q/d) (r*r)]
  refine Nat.add_le_add (Nat.mul_le_mul_right _ ?_) (Nat.le_mul_of_pos_left _ hp)
  have ht (t : Fraction.Index r) :
      (output h F D A t).valMinAbs.natAbs ≤ q/d * (2^(2*b)*(4*B)) := by
    let z := combine F D (reduce h n r A) t
    have hz : output h F D A t = (((q/d:ℕ) : ℤ) * z : ℤ) := by
      rw [Int.cast_mul,Int.cast_natCast]
      exact scaled h (z : ZMod q) (z : ZMod d) (by rw [map_intCast])
    rw [hz]
    refine (minimal _).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (small F D _ hd hc t)
  simpa only [Fraction.Index, Finset.sum_const, Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,smul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun t _ ↦ ht t)

def low (h : d ∣ q) (X : BatchTranscript (ZMod q) n r) : BatchTranscript (ZMod d) n r :=
  (reduce h n r X.1, fun t ↦ ZMod.castHom h (ZMod d) (X.2 t))

omit [NeZero d] in
theorem rewire (hd : d = 2^l) (hl : l ≤ w) :
    pull (low h) (batch d n r l) ⊆ batch q n r w := by
  have hb (z : ZMod q) (i : Fin l) :
      (word l (ZMod.castHom h (ZMod d) z)).getLsbD i.val =
        (word w z).getLsbD i.val := by
    have he : ZMod.castHom h (ZMod d) z = (z.val : ZMod d) := by
      rw [← map_natCast (ZMod.castHom h (ZMod d)), ZMod.natCast_zmod_val]
    rw [he,word,word,BitVec.getLsbD_ofNat,BitVec.getLsbD_ofNat,ZMod.val_natCast,hd]
    simp [i.isLt,lt_of_lt_of_le i.isLt hl]
  rintro _ ⟨_,⟨⟨i,j,t⟩,rfl⟩,rfl⟩
  refine ⟨(i,j,Fin.castLE hl t),?_⟩
  funext X
  cases i with
  | none => exact (hb (X.2 j) t).symm
  | some i => exact (hb (X.1 i j) t).symm

def liftCost (w l c : ℕ) := extendCost l w (cost l c) + scaleCost w

theorem circuit (hq : q = 2^w) (hd : d = 2^l) (hl : l ≤ w) {c : ℕ}
    (t : Fraction.Index r)
    (hs : ∀ x y, Has (batch d n r l) l (fun z ↦ (F z.1 x y t : ZMod d)) c) :
    Has (batch q n r w) w (fun z ↦ output h F D z.1 t) (liftCost w l c) := by
  subst q
  have hc := Gates.Plan.rewire (Grid.size F D hd t hs) (rewire h hd hl)
  exact times rfl (widen hd hc w) _

theorem frequency {p B : ℕ}
    (hs : Fintype.card (Masks d n r) ≤ p * hits (corners (solves F B) D)) :
    1 ≤ (p : ℝ) * Pr[fun M ↦ corners (solves F B) D (reduce h n r M) | $ᵗ Masks q n r].toReal := by
  rw [uniform h (corners (solves F B) D),probEvent_uniformSample,ENNReal.toReal_div,
    ENNReal.toReal_natCast,ENNReal.toReal_natCast,← mul_div_assoc,one_le_div (by positivity)]
  unfold hits at hs
  exact_mod_cast hs

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Grid.Low
