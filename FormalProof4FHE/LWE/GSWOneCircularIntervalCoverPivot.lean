import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverAccept

/-! # Shared Boolean circuits for the right inverse and initial tensor -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Elimination
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Gates.Correction
open Tensor.Frame.Pivot

variable {X I : Type} {S : Signals X} {q n r w a b : ℕ} [NeZero q]

def state (w : ℕ) (f : I → X → ZMod q) : Signals X :=
  Set.range fun z : I × Fin w ↦ fun x ↦ (word w (f z.1 x)).getLsbD z.2.val

omit [NeZero q] in
theorem collect [Fintype I] {f : I → X → ZMod q} (h : ∀ i, Has S w (f i) a) :
    Builds S (S ∪ state w f) (Fintype.card I*w*a) := by
  have ht (z : I × Fin w) :
      Builds S {fun x ↦ (word w (f z.1 x)).getLsbD z.2.val} a := by
    simpa only [add_zero] using Builds.series (h z.1)
      (.wires (Set.singleton_subset_iff.mpr ⟨z.2,rfl⟩ :
        {fun x ↦ (word w (f z.1 x)).getLsbD z.2.val} ⊆ wires w (f z.1)))
  simpa only [Fintype.card_prod,Fintype.card_fin,zero_add] using!
    Builds.parallel (.wires (Set.Subset.rfl (s := S))) (bank _ ht)

omit [NeZero q] in
theorem read {f : I → X → ZMod q} (i : I) : Has (S ∪ state w f) w (f i) 0 := by
  apply Builds.wires
  rintro _ ⟨j,rfl⟩
  exact Or.inr ⟨(i,j),rfl⟩

omit [NeZero q] in
theorem iterate [Fintype I] (f : ℕ → I → X → ZMod q) (d : ℕ)
    (init : ∀ i, Has S w (f 0 i) 0)
    (step : ∀ l < d, ∀ i, Has (S ∪ state w (f l)) w (f (l+1) i) a) :
    Builds S (S ∪ state w (f d)) (d*(Fintype.card I*w*a)) := by
  induction d with
  | zero => simpa using collect init
  | succ d ih =>
    have ht := Builds.series (ih fun l hl ↦ step l (by omega)) (collect (step d (by omega)))
    rw [Nat.succ_mul]
    simpa only [add_zero] using Builds.series ht
      (.wires (show S ∪ state w (f (d+1)) ⊆ S ∪ state w (f d) ∪ state w (f (d+1))
        from Set.union_subset_union_left _ (Set.subset_union_left)))

def inverse (x : ZMod q) : ℕ → ZMod q
  | 0 => 0
  | k+1 => 1 + (1-x)*inverse x k

omit [NeZero q] in
theorem identity (x : ZMod q) (k : ℕ) :
    1 - x * inverse x k = (1-x)^k := by
  induction k with
  | zero => simp [inverse]
  | succ k ih => rw [inverse,pow_succ,← ih]; ring

theorem odd_inverse (hq : q = 2^w) (x : ZMod q) (hx : x.val % 2 = 1) :
    inverse x w = x⁻¹ := by
  have he : 1-x = (2:ZMod q) * (-(x.val/2 : ℕ) : ZMod q) := by
    have ht := congrArg (fun z : ℕ ↦ (z : ZMod q)) (show x.val = 1 + 2*(x.val/2) by omega)
    simp only [ZMod.natCast_zmod_val,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at ht
    conv_lhs => rw [ht]
    ring
  have hz : (2:ZMod q)^w = 0 := by
    rw [← Nat.cast_ofNat,← Nat.cast_pow,← hq,ZMod.natCast_self]
  have h := identity x w
  rw [he,mul_pow,hz,zero_mul] at h
  exact (ZMod.inv_eq_of_mul_eq_one q x _ (sub_eq_zero.mp h).symm).symm

def invCost (w a : ℕ) :=
  w*(1*w*(0+mulCost w (0+(a+scaleCost w)+adder w) 0+adder w))

theorem inverse_size (hq : q = 2^w) {f : X → ZMod q} (hf : Has S w f a) :
    Has S w (fun x ↦ inverse (f x) w) (invCost w a) := by
  let g := fun k (_ : Unit) (x : X) ↦ inverse (f x) k
  have h := iterate (S := S) (w := w) (a := 0+mulCost w (0+(a+scaleCost w)+adder w) 0+adder w)
    g w (fun _ ↦ constant 0)
  have hs : Builds S (S ∪ state w (g w)) (invCost w a) := by
    unfold invCost
    rw [← Fintype.card_unit]
    apply h
    intro l _ i
    have hf' : Has (S ∪ state w (g l)) w f a := by
      simpa only [zero_add] using Builds.series (.wires Set.subset_union_left) hf
    have hm := plus hq (constant 1) (negate hq hf')
    simp only [← sub_eq_add_neg] at hm
    exact plus hq (constant 1) (multiply hq hm (read i))
  simpa only [add_zero] using! Builds.series hs (read ())

omit [NeZero q] in
theorem odd_bit (hw : 0 < w) {f : X → ZMod q} (hf : Has S w f a) :
    Builds S {fun x ↦ decide ((f x).val % 2 = 1)} a := by
  have he (x : X) : decide ((f x).val % 2 = 1) = (word w (f x)).getLsbD 0 := by
    rw [word,BitVec.getLsbD_ofNat,Nat.testBit_eq_decide_div_mod_eq]
    simp [hw]
  simp only [he]
  simpa only [add_zero] using Builds.series hf
    (.wires (Set.singleton_subset_iff.mpr ⟨⟨0,hw⟩,rfl⟩ :
      {fun x ↦ (word w (f x)).getLsbD 0} ⊆ wires w f))

def dotCost (d w a b : ℕ) := d*(mulCost w a b + adder w)

theorem dot (hq : q = 2^w) {f g : Fin n → X → ZMod q}
    (hf : ∀ i, Has S w (f i) a) (hg : ∀ i, Has S w (g i) b) :
    Has S w (fun x ↦ ∑ i, f i x * g i x) (dotCost n w a b) := by
  have ht := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _
    (fun i ↦ multiply hq (hf i) (hg i)) Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at ht
  exact ht

def remCost (d w : ℕ) := 0+(dotCost d w 0 0+scaleCost w)+adder w

local notation "Mat" => Matrix (Fin n) (Fin r) (ZMod q)
local notation "Rev" => Matrix (Fin r) (Fin n) (ZMod q)

theorem residual (hq : q = 2^w) (A : X → Mat) (R : X → Rev)
    (ha : ∀ i j, Has S w (fun x ↦ A x i j) 0)
    (hr : ∀ i j, Has S w (fun x ↦ R x i j) 0) (i j : Fin n) :
    Has S w (fun x ↦ remMat (A x) (R x) i j) (remCost r w) := by
  simp only [remMat,Matrix.sub_apply,sub_eq_add_neg,Matrix.mul_apply]
  exact plus hq (constant _) (negate hq (dot hq (ha i) (fun t ↦ hr t j)))

def rowCost (n r w : ℕ) := dotCost n w (remCost r w) 0
def changeCost (n r w : ℕ) :=
  mulCost w (mulCost w (remCost n w) (invCost w (rowCost n r w))) (remCost r w)
def stepCost (n r w : ℕ) :=
  0 + Gates.Plan.selectCost r w (changeCost n r w) (rowCost n r w) + adder w

def deltaAt (A : Mat) (R : Rev) (w : ℕ) (i : Fin n) (u b : Fin r) (v : Fin n) :=
  remMat R A u b * inverse ((remMat A R * A) i b) w * remMat A R i v

theorem pivot_step (hq : q = 2^w) (A : Mat) (R : Rev) (i : Fin n) (u b : Fin r)
    (v : Fin n) (hb : b ∈ choices A R i) :
    step A R i b u v = R u v + deltaAt A R w i u b v := by
  unfold deltaAt
  rw [odd_inverse hq _ (Finset.mem_filter.mp hb).2,step,Matrix.add_apply]
  congr 1
  simp [remMat,Matrix.mul_apply,Matrix.single_apply,ite_and,ite_mul,mul_ite]

set_option maxHeartbeats 800000 in
theorem stage (hq : q = 2^w) (hw : 0 < w) (A : X → Mat)
    (ha : ∀ i j, Has S w (fun x ↦ A x i j) 0)
    (l : ℕ) (hl : l < n)
    (hr : ∀ i j, Has S w (fun x ↦ compute (A x) l i j) 0) (u : Fin r) (v : Fin n) :
    Has S w (fun x ↦ compute (A x) (l+1) u v) (stepCost n r w) := by
  let R := fun x ↦ compute (A x) l
  let i : Fin n := ⟨l,hl⟩
  let test := fun b x ↦ ((remMat (A x) (R x) * A x) i b).val % 2 = 1
  have hp (b : Fin r) : Has S w (fun x ↦ (remMat (A x) (R x) * A x) i b)
      (rowCost n r w) := by
    simp only [Matrix.mul_apply]
    exact dot hq (residual hq A R ha hr i) (fun j ↦ ha j b)
  have hd (b : Fin r) : Has S w (fun x ↦ deltaAt (A x) (R x) w i u b v)
      (changeCost n r w) :=
    multiply hq (multiply hq (residual hq R A hr ha u b) (inverse_size hq (hp b)))
      (residual hq A R ha hr i v)
  have he (x : X) : compute (A x) (l+1) u v = R x u v +
      (if h : (Gates.Plan.pool test x).Nonempty then
        deltaAt (A x) (R x) w i u ((Gates.Plan.pool test x).min' h) v else 0) := by
    rw [compute,dite_eq_left hl]
    change (if h : (choices (A x) (R x) i).Nonempty then
        step (A x) (R x) i ((choices (A x) (R x) i).min' h) else R x) u v =
      R x u v + (if h : (choices (A x) (R x) i).Nonempty then
        deltaAt (A x) (R x) w i u ((choices (A x) (R x) i).min' h) v else 0)
    split
    · exact pivot_step hq _ _ _ _ _ _ (Finset.min'_mem _ _)
    · simp
  simp only [he]
  have ht := Gates.Plan.choose_word test hq (fun b x ↦ deltaAt (A x) (R x) w i u b v)
    (fun b ↦ odd_bit hw (hp b)) hd
  exact plus hq (hr u v) ht

def computeCost (n r w : ℕ) := n*(r*n*w*stepCost n r w)

theorem compute_size (hq : q = 2^w) (hw : 0 < w) (A : X → Mat)
    (ha : ∀ i j, Has S w (fun x ↦ A x i j) 0) (i : Fin r) (j : Fin n) :
    Has S w (fun x ↦ compute (A x) n i j) (computeCost n r w) := by
  let f := fun l (t : Fin r × Fin n) (x : X) ↦ compute (A x) l t.1 t.2
  have ht := iterate (S := S) (w := w) (a := stepCost n r w) f n (fun _ ↦ constant 0)
  have hh : Builds S (S ∪ state w (f n)) (computeCost n r w) := by
    simp only [Fintype.card_prod,Fintype.card_fin] at ht
    apply ht
    intro l hl t
    have h (u v) : Has (S ∪ state w (f l)) w (fun x ↦ A x u v) 0 := by
      simpa only [zero_add] using Builds.series (.wires Set.subset_union_left) (ha u v)
    exact stage hq hw A h l hl (fun u v ↦ read (u,v)) t.1 t.2
  simpa only [add_zero] using! Builds.series hh (read (i,j))

def startCost (n r w : ℕ) :=
  mulCost w (computeCost n r w) (computeCost n r w + scaleCost w)

theorem start_size (hq : q = 2^w) (hw : 0 < w) (u v : Fin n) (W : ℕ)
    (t : Fraction.Index r) :
    Has (batch q n r w) w (fun x ↦ (start x.1 u v W t : ZMod q)) (startCost n r w) := by
  have h := compute_size hq hw (fun x : BatchTranscript (ZMod q) n r ↦ x.1) (input (q := q) (n := n) (m := r) (w := w)).mask
  simp only [start,Int.cast_mul,Carry.cast_lift]
  exact multiply hq (h t.1 u) (times hq (h t.2 v) (W : ZMod q))

open Tensor.Frame (reduce fromMatrix)
local notation "Raw" => BatchTranscript (ZMod q) n r
local notation "Basis" => Matrix (Fraction.Index r) (Fraction.Index r) ℤ

def quotient (A : Mat) (u v : Fin n) (W : ℕ) (B : Basis) (j : Fin (r*r)) :=
  let P := fromMatrix (start A u v W) B
  ((P.num j / (P.den : ℤ) : ℤ) : ZMod q)

def outputCost (n r w a b : ℕ) :=
  startCost n r w + (dotCost (r*r) w b a + scaleCost w) + adder w

set_option maxHeartbeats 600000 in
theorem reduced_size (hq : q = 2^w) (hw : 0 < w) (u v : Fin n) (W : ℕ)
    (B : Mat → Basis)
    (hb : ∀ i j, Has (batch q n r w) w (fun x ↦ (B x.1 i j : ZMod q)) a)
    (hd : ∀ j, Has (batch q n r w) w (fun x ↦ quotient x.1 u v W (B x.1) j) b)
    (t : Fraction.Index r) :
    Has (batch q n r w) w (fun x ↦
      (reduce (fromMatrix (start x.1 u v W) (B x.1)) t : ZMod q)) (outputCost n r w a b) := by
  have ht := dot hq hd (fun j ↦ hb t (finProdFinEquiv.symm j))
  simp only [reduce,Int.cast_sub,Int.cast_sum,Int.cast_mul]
  simp only [sub_eq_add_neg]
  exact plus hq (start_size hq hw u v W t) (negate hq ht)

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tensor (widthPoly width_eval)
open Tensor.Frame.Systematic (dimPoly dim_eval)

noncomputable def outputPoly (A B : Polynomial ℕ) :=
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
  mul g (g+v) + (r*r*(mul B A+u)+v) + u

set_option maxHeartbeats 600000 in
theorem output_eval (A B : Polynomial ℕ) (k : ℕ) :
    (outputPoly A B).eval k =
      outputCost (dimension k) (Tensor.width k) (width k) (A.eval k) (B.eval k) := by
  simp only [outputPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_zero,
    width_eval,dim_eval]
  rfl

local notation "R" => Tensor.width

variable (L : ∀ k, Tensor.Frame.Pivot.Input k → Tensor.Frame.Pivot.Square k)

def MatrixSize : Prop :=
  ∃ A : Polynomial ℕ, ∀ᶠ k in Filter.atTop, ∀ i j,
    Has (Gates.Plan.src k (R k)) (width k)
      (fun x ↦ (L k x.1 i j : ZMod (modulus k))) (A.eval k)

def QuotientSize : Prop :=
  ∃ B : Polynomial ℕ, ∀ᶠ k in Filter.atTop, ∀ j,
    Has (Gates.Plan.src k (R k)) (width k)
      (fun x ↦ quotient x.1 (first k) (second k) (2^levelAt k) (L k x.1) j) (B.eval k)

theorem digits_size (ha : MatrixSize L) (hb : QuotientSize L) :
    DigitSize (Tensor.Frame.compile (widthAt := R) (countAt := fun k ↦ R k * R k)
      (proposal L)) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  refine ⟨outputPoly A B,?_⟩
  filter_upwards [hA,hB] with k h₁ h₂
  intro t
  rw [output_eval]
  exact reduced_size (show modulus k = 2^width k by unfold modulus; rfl)
    (by unfold width scale; positivity) (first k) (second k) (2^levelAt k) (L k) h₁ h₂ t

section Planted
open Tensor.Frame Tensor.Frame.Target Tensor.Frame.Target.Planted Tensor.Frame.Systematic
open Gates.Accept

variable (P : Polynomial ℕ)
  (A : ∀ k, Target.Input (d k) (dimension k) (widthPoly.eval k) →
    Proposal (dimension k) (widthPoly.eval k))

set_option maxHeartbeats 800000 in
theorem circular (O : ∀ k, ViewObserver k) {B : Polynomial ℕ}
    (hl : HardAt Gates.helpers) (hd : Small O B)
    (hs : ∀ᶠ k in Filter.atTop, 2 ≤ ((P.eval k : ℕ) : ℝ) *
      Pr[= true | experiment (check (A k) (Planted.budget.eval k))].toReal)
    (hm : MatrixSize (Assemble.buildMatrix (searchFor P A)))
    (hq : QuotientSize (Assemble.buildMatrix (searchFor P A))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (O k))) :=
  Gates.Accept.circular P A O hl hd hs (digits_size _ hm hq)

end Planted
end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Elimination
