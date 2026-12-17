import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverThird

/-! # Boolean circuits for division by three in the helper compiler -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Third
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Gates.Correction Gates.Elimination
variable {X : Type} {S : Signals X} {q w a : ℕ} [NeZero q]

def partialWord (w l : ℕ) (u : ZMod q) : ZMod q :=
  ↑(u.val % 2^l % 3 : ℕ) +
    if (word w u).getLsbD l then ↑(2^l % 3 : ℕ) else 0

omit [NeZero q] in
theorem update_word (hq : 5 ≤ q) (l : ℕ) (hl : l < w) (u : ZMod q) :
    (↑(u.val % 2^(l+1) % 3 : ℕ) : ZMod q) =
    partialWord w l u + if decide (3 ≤ (partialWord w l u).val) then -3 else 0 := by
  have ht : (word w u).getLsbD l = decide (u.val / 2^l % 2 = 1) := by
    rw [word,BitVec.getLsbD_ofNat,Nat.testBit_eq_decide_div_mod_eq]
    simp [hl]
  let z := u.val % 2^l % 3 + (if u.val / 2^l % 2 = 1 then 2^l % 3 else 0)
  have hz : z ≤ 4 := by unfold z; split <;> omega
  have he : partialWord w l u = ↑z := by
    simp [partialWord,ht,z,apply_ite Nat.cast]
  have hm : u.val % 2^(l+1) % 3 = z % 3 := by
    rw [pow_succ,Nat.mod_mul]
    unfold z
    rcases Nat.mod_two_eq_zero_or_one (u.val / 2^l) with h|h
    · simp [h]
    · simp [h]
  rw [hm, he, ZMod.val_natCast, Nat.mod_eq_of_lt (show z < q by omega)]
  by_cases h : 3 ≤ z
  · simp only [h,decide_true,ite_true]
    rw [show z % 3 = z - 3 by omega, Nat.cast_sub h]
    simp [sub_eq_add_neg]
  · simp [h,Nat.mod_eq_of_lt (show z < 3 by omega)]

def tritCost (w : ℕ) :=
  let d := 0+w*(0+0+1)+adder w
  w*(1*w*(d+w*(d+w+0+1)+adder w))

theorem remainder (hq : q = 2^w) (h5 : 5 ≤ q) {f : X → ZMod q} (hf : Has S w f 0) :
    Has S w (fun x ↦ (↑((f x).val % 3 : ℕ) : ZMod q)) (tritCost w) := by
  let g := fun l (_ : Unit) (x : X) ↦ (↑((f x).val % 2^l % 3 : ℕ) : ZMod q)
  let d := 0+w*(0+0+1)+adder w
  have ht := iterate (S := S) (w := w) (a := d+w*(d+w+0+1)+adder w)
    g w (fun _ ↦ by simp [g,Nat.mod_one]; exact constant _) (by
      intro l hl _
      have bitAt : Builds (S ∪ state w (g l)) {fun x ↦ (word w (f x)).getLsbD l} 0 := by
        exact Builds.series (.wires (Set.subset_union_left (s := S))) (Builds.series hf
          (.wires (Set.singleton_subset_iff.mpr ⟨⟨l,hl⟩,rfl⟩ :
            {fun x ↦ (word w (f x)).getLsbD l} ⊆ wires w f)))
      have hp : Has (S ∪ state w (g l)) w (fun x ↦ partialWord w l (f x)) d :=
        plus hq (read (f := g l) ()) (Gates.Validation.select bitAt (constant _))
      simp only [g,update_word h5 l hl]
      have ht' := Gates.Validation.select (w := w) (Gates.Validation.threshold hq hp 3) (constant (-3 : ZMod q))
      exact plus hq hp ht')
  have hg : g w () = fun x ↦ (↑((f x).val % 3 : ℕ) : ZMod q) := by
    funext x
    simp [g,← hq,Nat.mod_eq_of_lt (f x).val_lt]
  rw [← hg]
  simpa only [Fintype.card_unit,add_zero] using! Builds.series ht (read ())

def divCost (w : ℕ) := 0+(tritCost w + scaleCost w)+adder w+scaleCost w

theorem divide (hq : q = 2^w) (h5 : 5 ≤ q) {f : X → ZMod q} (hf : Has S w f 0) :
    Has S w (fun x ↦ (↑((f x).val / 3 : ℕ) : ZMod q)) (divCost w) := by
  have he (x : X) : (↑((f x).val / 3 : ℕ) : ZMod q) =
      (3:ZMod q)⁻¹ * (f x + -↑((f x).val % 3 : ℕ)) := by
    have hx : (f x) = (↑((f x).val % 3 : ℕ) : ZMod q) + 3 * ↑((f x).val / 3 : ℕ) := by
      simpa using (congrArg (fun z : ℕ ↦ (z : ZMod q)) (Nat.mod_add_div (f x).val 3)).symm
    conv_rhs => enter [2,1]; rw [hx]
    rw [add_right_comm,add_neg_cancel,zero_add,← mul_assoc,mul_comm _ (3:ZMod q),
      ZMod.mul_inv_of_unit _ (unit hq),one_mul]
  simp only [he]
  exact times hq (plus hq hf (negate hq (remainder hq h5 hf))) _

variable {r : ℕ}
def stepCost (r w a : ℕ) := divCost w + r*r*(mulCost w (tritCost w) a + adder w) + adder w

theorem step_size (hq : q = 2^w) (h5 : 5 ≤ q) {f : X → Digits q r} {H : X → Bank r}
    (hf : ∀ t, Has S w (fun x ↦ f x t) 0)
    (hh : ∀ i j, Has S w (fun x ↦ (H x i j : ZMod q)) a) (t : Fraction.Index r) :
    Has S w (fun x ↦ step (H x) (f x) t) (stepCost r w a) := by
  have hs := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _
    (fun i ↦ multiply hq (remainder hq h5 (hf i)) (hh i t)) Finset.univ
  simp only [step,Nat.cast_add,Nat.cast_sum,Nat.cast_mul]
  simpa only [Finset.card_univ,Fraction.Index,Fintype.card_prod,Fintype.card_fin] using!
    plus hq (divide hq h5 (hf t)) hs

variable {n : ℕ}
def cost (n r w a : ℕ) :=
  r*r*w*(startCost n r w + scaleCost w) + w*(r*r*w*stepCost r w a)

set_option maxHeartbeats 600000 in
theorem output_size (hq : q = 2^w) (hw : 0 < w) (h5 : 5 ≤ q)
    (u v : Fin n) (W : ℕ) (H : Matrix (Fin n) (Fin r) (ZMod q) → Bank r)
    (hh : ∀ i j, Has (batch q n r w) w (fun x ↦ (H x.1 i j : ZMod q)) a)
    (t : Fraction.Index r) :
    Has (batch q n r w) w (fun x ↦ output x.1 (H x.1) u v W w t) (cost n r w a) := by
  let f := fun l (i : Fraction.Index r) (x : BatchTranscript (ZMod q) n r) ↦
    run (H x.1) (initial x.1 u v W w) l i
  have hi (i) : Has (batch q n r w) w (f 0 i) (startCost n r w + scaleCost w) :=
    times hq (start_size hq hw u v W i) (3^w)
  let T := batch q n r w ∪ state w (f 0)
  have ht := iterate (S := T) (w := w) (a := stepCost r w a) f w (fun i ↦ read i) (by
    intro l _ i
    have h (j k) : Has (T ∪ state w (f l)) w (fun x ↦ (H x.1 j k : ZMod q)) a := by
      simpa only [zero_add] using Builds.series
        (.wires (Set.Subset.trans Set.subset_union_left Set.subset_union_left)) (hh j k)
    exact step_size hq h5 (f := fun x j ↦ f l j x) (H := fun x ↦ H x.1)
      (fun j ↦ read (f := f l) j) h i)
  simpa only [Fraction.Index,Fintype.card_prod,Fintype.card_fin,add_zero] using!
    Builds.series (Builds.series (collect hi) ht) (read t)

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tensor (widthPoly width_eval)
open Tensor.Frame.Systematic (dimPoly dim_eval)

noncomputable def costPoly (A : Polynomial ℕ) :=
  let n := dimPoly
  let r := widthPoly
  let w := (Polynomial.X+1)^2
  let u := w*(4*w+2)
  let v := w*(2*u)
  let mul := fun a b ↦ w*(w*(a+(b+v)+1)+u)
  let rem := fun d ↦ 0+(d*(mul 0 0+u)+v)+u
  let c := n*(mul (rem r) 0+u)
  let inv := w*(1*w*(0+mul (0+(c+v)+u) 0+u))
  let d := mul (mul (rem n) inv) (rem r)
  let sel := r*(w*(c+r*(c+1+1)+1+d+1)+u)
  let g := n*(r*n*w*(0+sel+u))
  let init := mul g (g+v)
  let t := 0+w*(0+0+1)+u
  let rem3 := w*(1*w*(t+w*(t+w+0+1)+u))
  let div3 := 0+(rem3+v)+u+v
  r*r*w*(init+v) + w*(r*r*w*(div3 + r*r*(mul rem3 A + u) + u))

set_option maxHeartbeats 600000 in
theorem cost_eval (A : Polynomial ℕ) (k : ℕ) :
    (costPoly A).eval k = cost (dimension k) (Tensor.width k) (width k) (A.eval k) := by
  simp only [costPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_zero,
    width_eval,dim_eval]
  rfl

local notation "R" => Tensor.width
variable (F : Search)

def BankSize : Prop :=
  ∃ A : Polynomial ℕ, ∀ᶠ k in Filter.atTop, ∀ i j,
    Has (Gates.Plan.src k (R k)) (width k)
      (fun x ↦ (F k x.1 i j : ZMod (modulus k))) (A.eval k)

theorem digits_size (hs : BankSize F) : SmallDigits (coefficients F) := by
  obtain ⟨A,hA⟩ := hs
  refine ⟨costPoly A,?_⟩
  filter_upwards [hA, Filter.eventually_ge_atTop 1] with k hk h
  intro t
  rw [cost_eval]
  have hq : modulus k = 2^width k := by unfold modulus; rfl
  have h5 : 5 ≤ modulus k := by
    rw [hq]
    refine le_trans (by decide : 5 ≤ 2^3) (Nat.pow_le_pow_right (by decide) ?_)
    unfold width scale
    nlinarith
  exact output_size hq (by unfold width scale; positivity) h5
    (first k) (second k) (2^levelAt k) (F k) hk t

theorem circular_of_bank (B P : Polynomial ℕ) (O : ∀ k, ViewObserver k) {C : Polynomial ℕ}
    (hl : HardAt (fun k ↦ trials P k * R k)) (hd : Small O C)
    (hs : BankSize F)
    (hp : ∀ᶠ k in Filter.atTop, 1 ≤ ((P.eval k : ℕ) : ℝ) * rate F B k) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (O k))) :=
  circular F B P O hl hd (digits_size F hs) hp

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Accept.Third
