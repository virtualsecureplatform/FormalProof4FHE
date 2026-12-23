import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverPlan

/-! # Circuit bounds for both correction components of a high-digit certificate -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Correction
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Gates.Plan

variable {X : Type} {S : Signals X} {q n r w a b : ℕ} [NeZero q]

theorem digits (hq : q = 2^w) (u v : ZMod q) :
    u*v = ∑ i : Fin w, if (word w u).getLsbD i.val then (2:ZMod q)^i.val*v else 0 := by
  have h (j : ℕ) (hj : j ≤ w) : ((u.val % 2^j : ℕ) : ZMod q)*v =
      ∑ i ∈ Finset.range j, if (word w u).getLsbD i then (2:ZMod q)^i*v else 0 := by
    induction j with
    | zero => simp [Nat.mod_one]
    | succ j ih =>
      rw [Finset.sum_range_succ,← ih (by omega),pow_succ,Nat.mod_mul,Nat.cast_add,add_mul]
      have ht : (word w u).getLsbD j = decide (u.val / 2^j % 2 = 1) := by
        rw [word,BitVec.getLsbD_ofNat,Nat.testBit_eq_decide_div_mod_eq]
        simp [show j < w by omega]
      rw [ht]
      rcases Nat.mod_two_eq_zero_or_one (u.val / 2^j) with he|he <;> simp [he]
  have ht := h w le_rfl
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦
    if (word w u).getLsbD i then (2:ZMod q)^i*v else 0) w] at ht
  simpa only [← hq,Nat.mod_eq_of_lt u.val_lt,ZMod.natCast_zmod_val] using ht

def mulCost (w a b : ℕ) := w*(w*(a+(b+scaleCost w)+1)+adder w)

theorem multiply (hq : q = 2^w) {f g : X → ZMod q} (hf : Has S w f a) (hg : Has S w g b) :
    Has S w (fun x ↦ f x * g x) (mulCost w a b) := by
  have bitAt (i : Fin w) : Builds S {fun x ↦ (word w (f x)).getLsbD i.val} a := by
    simpa only [add_zero] using Builds.series hf
      (.wires (Set.singleton_subset_iff.mpr ⟨i,rfl⟩ :
        {fun x ↦ (word w (f x)).getLsbD i.val} ⊆ wires w f))
  have ht := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _
    (fun i ↦ Gates.Validation.select (bitAt i) (times hq hg ((2:ZMod q)^i.val))) Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at ht
  simp only [digits hq (f _) (g _)]
  exact ht

open Fraction Carry
local notation "Raw" => BatchTranscript (ZMod q) n r

def High (C : Certificate n r) := (∀ t, (C.digits t).low = 0) ∧ C.diag = 0

omit [NeZero q] in
theorem cancel (f : Fraction.Index r → ℤ) (C : Certificate n r) (hc : High C) :
    (∑ t, coeff q (C.digits t) * f t) =
      (q:ℤ) * ∑ t, (C.digits t).high * f t := by
  simp only [coeff,hc.1,add_zero,Finset.mul_sum,mul_assoc]

theorem body_eq (x : Raw) (C : Certificate n r) (hc : High C) :
    (correction x C).2 =
      ∑ t, ((C.digits t).high : ZMod q) * (x.2 t.1 * x.2 t.2) := by
  have hq : (q:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
  simp only [correction,body,cancel _ C hc,Int.mul_ediv_cancel_left _ hq,
    Int.cast_sum,Int.cast_mul,cast_lift]

theorem mask_eq (x : Raw) (C : Certificate n r) (hc : High C) (i : Fin n) :
    (correction x C).1 i = -∑ t, ((C.digits t).high : ZMod q) *
      (x.1 i t.1 * x.2 t.2 + x.1 i t.2 * x.2 t.1) := by
  have hq : (q:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
  simp only [correction,mask,Fraction.linear,hc.2,Pi.zero_apply,zero_sub,cancel _ C hc,
    ← mul_neg,Int.mul_ediv_cancel_left _ hq,Int.cast_neg,Int.cast_sum,
    Int.cast_mul,Int.cast_add,cast_lift]

def innerCost (w : ℕ) := mulCost w 0 0 + mulCost w 0 0 + adder w

def correctionCost (r w a : ℕ) :=
  r*r*(mulCost w a (innerCost w) + adder w) + scaleCost w

theorem size (hq : q = 2^w) (C : Raw → Certificate n r) (hc : ∀ x, High (C x))
    (ht : ∀ t, Has (batch q n r w) w (fun x ↦ (((C x).digits t).high : ZMod q)) a) :
    costed (batch q n r w) w (fun x ↦ correction x (C x)) (correctionCost r w a) := by
  have h := input (q := q) (n := n) (m := r) (w := w)
  constructor
  · intro i
    have hp (t : Fraction.Index r) := multiply hq (ht t)
      (plus hq (multiply hq (h.mask i t.1) (h.body t.2))
        (multiply hq (h.mask i t.2) (h.body t.1)))
    have hs := negate hq (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum
      hq _ hp Finset.univ)
    simp only [Finset.card_univ,Fraction.Index,Fintype.card_prod,Fintype.card_fin] at hs
    simp only [mask_eq _ _ (hc _)]
    exact hs
  · have hp (t : Fraction.Index r) := multiply hq (ht t)
      ((multiply hq (h.body t.1) (h.body t.2)).budget
        (show mulCost w 0 0 ≤ innerCost w by unfold innerCost; omega))
    have hs := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _ hp Finset.univ
    simp only [Finset.card_univ,Fraction.Index,Fintype.card_prod,Fintype.card_fin] at hs
    simp only [body_eq _ _ (hc _)]
    exact hs.budget (Nat.le_add_right _ _)

section Check
open Recycle
variable {m : ℕ} (A : Recycle.Table (Vec q n) r) (P : GSWOneCircular.Tensor.Frame.Plan r m)
    (u v : Fin n) (W : ℕ)
open GSWOneCircular.Tensor.Frame

def discrepancy (i j : Fin n) :=
  imageAt A (reduce P) i j - (if i = u ∧ j = v then (W : ZMod q) else 0)

theorem delta_eq (i j : Fin n) :
    (delta (rows A,0) (build A P u v W) u v W i j).natAbs =
      q * (discrepancy A P u v W i j).val := by
  let z := raw A P i j - (if i = u ∧ j = v then (W:ℤ) else 0)
  have hz : discrepancy A P u v W i j = (z : ZMod q) := by
    simp only [discrepancy,imageAt,z,raw,Int.cast_sub,Int.cast_sum,Int.cast_mul,cast_lift]
    split <;> simp
  have ht : tensor (rows A,0) (build A P u v W).digits i j = (q:ℤ) * raw A P i j := by
    simp only [tensor,build,coeff,add_zero,raw,Finset.mul_sum,mul_assoc,
      show ∀ a i, rows A i a = A a i from fun _ _ ↦ rfl]
  have he : delta (rows A,0) (build A P u v W) u v W i j =
      (q:ℤ) * ((discrepancy A P u v W i j).val : ℤ) := by
    rw [delta,ht,hz,ZMod.val_intCast,Int.emod_def]
    simp only [build,Pi.zero_apply,ite_self,sub_zero,z]
    split <;> ring
  rw [he,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]

theorem pass_iff (E T : ℕ) :
    Pass (rows A,0) (build A P u v W) u v W E T ↔
      (∑ t, (reduce P t).natAbs) * (E*E) +
        (∑ i, ∑ j, (discrepancy A P u v W i j).val) + (1+n) ≤ T := by
  unfold Pass
  simp only [delta_eq,← Finset.mul_sum]
  simp only [build,charge,Int.natAbs_zero,zero_mul,add_zero,← Finset.sum_mul]
  conv_rhs => rw [← Nat.mul_le_mul_left_iff (NeZero.pos q)]
  simp only [mul_add,mul_one,mul_comm n q]

theorem discrepancy_size (hq : q = 2^w)
    (L : Matrix (Fin n) (Fin r) (ZMod q) → GSWOneCircular.Tensor.Frame.Plan r m)
    (ht : ∀ t, Has (batch q n r w) w (fun x ↦ (reduce (L x.1) t : ZMod q)) a)
    (i j : Fin n) :
    Has (batch q n r w) w (fun x ↦ discrepancy (rows.symm x.1) (L x.1) u v W i j)
      (r*r*(mulCost w a (mulCost w 0 0) + adder w) + adder w) := by
  have h := input (q := q) (n := n) (m := r) (w := w)
  have hp (t : Fraction.Index r) := multiply hq (ht t)
    (multiply hq (h.mask i t.1) (h.mask j t.2))
  have hs := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _ hp Finset.univ
  simp only [Finset.card_univ,Fraction.Index,Fintype.card_prod,Fintype.card_fin] at hs
  simp only [discrepancy,sub_eq_add_neg]
  exact (plus hq hs (constant (-(if i = u ∧ j = v then (W:ZMod q) else 0)))).budget (by omega)

end Check

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open GSWOneCircular.Tensor (widthPoly width_eval)

noncomputable def poly (A : Polynomial ℕ) :=
  let w := (Polynomial.X+1)^2
  let u := w*(4*w+2)
  let v := w*(2*u)
  let c := w*(w*(0+(0+v)+1)+u)
  let f := w*(w*(A+(c+c+u+v)+1)+u)
  widthPoly*widthPoly*(f+u)+v

theorem poly_eval (A : Polynomial ℕ) (k : ℕ) :
    (poly A).eval k = correctionCost (GSWOneCircular.Tensor.width k) (width k) (A.eval k) := by
  simp only [poly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_zero,width_eval]
  rfl

local notation "R" => GSWOneCircular.Tensor.width

variable (H : ∀ k, Masks k (R k) → Certificate (dimension k) (R k))

def DigitSize : Prop :=
  ∃ B : Polynomial ℕ, ∀ᶠ k in Filter.atTop, ∀ t : Fraction.Index (R k),
    Has (src k (R k)) (width k)
      (fun x ↦ (((H k x.1).digits t).high : ZMod (modulus k))) (B.eval k)

theorem correction_size (hh : ∀ k A, High (H k A)) (hs : DigitSize H) :
    PairSize (rows := R) (Fraction.solve H) := by
  obtain ⟨B,hb⟩ := hs
  refine ⟨poly B,?_⟩
  filter_upwards [hb] with k hk
  rw [poly_eval]
  exact size (show modulus k = 2^width k by unfold modulus; rfl)
    (fun x ↦ H k x.1) (fun _ ↦ hh k _) hk

section Planted
open GSWOneCircular.Tensor.Frame GSWOneCircular.Tensor.Frame.Target
open GSWOneCircular.Tensor.Frame.Target.Planted GSWOneCircular.Tensor.Frame.Systematic

variable (P : Polynomial ℕ)
  (A : ∀ k, Target.Input (d k) (dimension k) (widthPoly.eval k) →
    Proposal (dimension k) (widthPoly.eval k))

theorem high_digits (k : ℕ) (M : Masks k (R k)) : High (certificateAt P A k M) :=
  ⟨fun _ ↦ rfl,rfl⟩

set_option maxHeartbeats 600000 in
theorem circular (O : ∀ k, ViewObserver k) {B : Polynomial ℕ}
    (hl : HardAt Gates.helpers) (hd : Small O B)
    (hs : ∀ᶠ k in Filter.atTop, 2 ≤ ((P.eval k : ℕ) : ℝ) *
      Pr[= true | experiment (check (A k) (Planted.budget.eval k))].toReal)
    (hc : CheckSize (rows := R) (passes (certificateAt P A)))
    (ht : DigitSize (certificateAt P A)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (O k))) :=
  Gates.Plan.circular P A O hl hd hs
    ⟨hc,correction_size _ (high_digits P A) ht⟩

end Planted
end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Correction
