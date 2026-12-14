module
public import FormalProof4FHE.HasteBoots.WhirPlane
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirTaylor
open WhirPlane
open WhirCounting (jet Regular plug)
open Polynomial Finset
open scoped Classical
noncomputable section

variable {F E : Type} [Field F] [Field E]
abbrev Form (F : Type) [Field F] := F[X] → F[X][X]
def val (f : Form F) (p : F[X]) := (f p).eval p.derivative
def sep (f : Form F) : Form F := fun p => (f p).derivative

/-- Expressions in the two coordinates P and V, evaluated at P but
with V still formal. The indices bound total degree and V degree. -/
inductive Expr : ℕ → ℕ → Form F → Prop where
  | const (r : F[X]) : Expr 0 0 (fun _ => C r)
  | y : Expr 1 0 (fun p => C p)
  | v : Expr 1 1 (fun _ => X)
  | add {t u f g} : Expr t u f → Expr t u g → Expr t u (f+g)
  | mul {t u a b f g} : Expr t u f → Expr a b g → Expr (t+a) (u+b) (f*g)
  | raise {t u a b f} : Expr t u f → t ≤ a → u ≤ b → Expr a b f

variable {t u a b : ℕ} {f g : Form F}

theorem Expr.zero : Expr t u (0 : Form F) := by
  simpa using! (Expr.const (0 : F[X])).raise (Nat.zero_le t) (Nat.zero_le u)

theorem Expr.neg (h : Expr t u f) : Expr t u (-f) := by
  rw [← neg_one_mul f]
  simpa only [map_neg,map_one,zero_add] using! (Expr.const (-1)).mul h

theorem Expr.sub (h : Expr t u f) (k : Expr t u g) : Expr t u (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem Expr.pow (h : Expr t u f) (n : ℕ) : Expr (n*t) (n*u) (f^n) := by
  induction n with
  | zero =>
    simp only [zero_mul,pow_zero]
    simpa using! (Expr.const (1 : F[X]))
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul,Nat.succ_mul]
    exact ih.mul h

theorem Expr.sum {I : Type} (s : Finset I) (r : I → Form F)
    (h : ∀ i ∈ s, Expr t u (r i)) : Expr t u (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Expr.zero (F := F) (t := t) (u := u))
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Expr.coordinates (h : Expr t u f) (φ : F[X] →+* E) :
    ∃ q : Plane E, q ∈ space E true t u ∧
      ∀ p y, MvPolynomial.eval (pair φ p y) q = φ ((f p).eval y) := by
  induction h with
  | const r =>
    exact ⟨MvPolynomial.C (φ r),mem_space.mpr (by simp [width]),by simp⟩
  | y =>
    refine ⟨MvPolynomial.X 0,mem_space.mpr ?_,by simp [pair]⟩
    simp [width,MvPolynomial.degreeOf_X]
  | v =>
    exact ⟨MvPolynomial.X 1,mem_space.mpr (by simp [width]),by simp [pair]⟩
  | add _ _ ih ik =>
    obtain ⟨p,hp,ep⟩ := ih
    obtain ⟨q,hq,eq⟩ := ik
    exact ⟨p+q,Submodule.add_mem _ hp hq,by simp [ep,eq]⟩
  | mul _ _ ih ik =>
    obtain ⟨p,hp,ep⟩ := ih
    obtain ⟨q,hq,eq⟩ := ik
    refine ⟨p*q,mem_space.mpr ?_,by simp [ep,eq]⟩
    obtain ⟨d,e⟩ := mem_space.mp hp
    obtain ⟨d',e'⟩ := mem_space.mp hq
    exact ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add d d'),
      (MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add e e')⟩
  | raise _ ha hb ih =>
    obtain ⟨q,hq,eq⟩ := ih
    exact ⟨q,mem_space.mpr ⟨(mem_space.mp hq).1.trans ha,(mem_space.mp hq).2.trans hb⟩,eq⟩


theorem Expr.realize (h : Expr t u f) (φ : F[X] →+* E) :
    ∃ q : Plane E, q ∈ space E true t u ∧
      ∀ p, MvPolynomial.eval (pair φ p p.derivative) q = φ (val f p) := by
  obtain ⟨q,deg,eq⟩ := h.coordinates φ
  exact ⟨q,deg,fun p => eq p _⟩

theorem sep_mul (f g : Form F) : sep (f*g) = sep f*g + f*sep g := by
  funext p
  simp [sep,derivative_mul]

theorem Expr.partial (h : Expr t u f) :
    Expr (t-1) (u-1) (sep f) ∧ (sep f ≠ 0 → 0 < t ∧ 0 < u) := by
  induction h with
  | const r =>
    rw [show sep (fun _ : F[X] => C r) = 0 by funext p; simp [sep]]
    exact ⟨zero,by simp⟩
  | y =>
    rw [show sep (fun p : F[X] => C p) = 0 by funext p; simp [sep]]
    exact ⟨zero,by simp⟩
  | v =>
    rw [show sep (fun _ : F[X] => X) = (fun _ => C (1 : F[X])) by funext p; simp [sep]]
    exact ⟨const 1,by simp⟩
  | @add t u f g _ _ ih ik =>
    rw [show sep (f+g) = sep f + sep g by funext p; simp [sep]]
    refine ⟨ih.1.add ik.1,fun ne => ?_⟩
    by_cases z : sep f = 0
    · exact ik.2 (by simpa [z] using ne)
    exact ih.2 z
  | @mul t u a b f g hf hg ih ik =>
    rw [sep_mul]
    have left : Expr (t+a-1) (u+b-1) (sep f*g) := by
      by_cases z : sep f = 0
      · rw [z,zero_mul]; exact zero
      have := ih.2 z
      exact (ih.1.mul hg).raise (by omega) (by omega)
    have right : Expr (t+a-1) (u+b-1) (f*sep g) := by
      by_cases z : sep g = 0
      · rw [z,mul_zero]; exact zero
      have := ik.2 z
      exact (hf.mul ik.1).raise (by omega) (by omega)
    refine ⟨left.add right,fun ne => ?_⟩
    by_cases z : sep f = 0
    · have := ik.2 (fun eq => ne (by simp [eq,z]))
      omega
    have := ih.2 z
    omega
  | raise _ _ _ ih =>
    exact ⟨ih.1.raise (by omega) (by omega),fun ne => by have := ih.2 ne; omega⟩

theorem Expr.chain (h : Expr t u f) :
    ∃ r, Expr t (u+1) r ∧ ∀ p, derivative (val f p) =
      val r p + p.derivative.derivative * val (sep f) p := by
  induction h with
  | const x => exact ⟨_,(const x.derivative).raise le_rfl (by decide),by simp [val,sep]⟩
  | y => exact ⟨_,v,by simp [val,sep]⟩
  | v => exact ⟨_,zero,by simp [val,sep]⟩
  | add _ _ ih ik =>
    obtain ⟨r,hr,er⟩ := ih
    obtain ⟨s,hs,es⟩ := ik
    refine ⟨_,hr.add hs,fun p => ?_⟩
    simp only [val,sep,Pi.add_apply,eval_add,map_add] at *
    rw [er,es]
    ring
  | mul hf hg ih ik =>
    obtain ⟨r,hr,er⟩ := ih
    obtain ⟨s,hs,es⟩ := ik
    refine ⟨_,((hr.mul hg).raise le_rfl (by omega)).add
      ((hf.mul hs).raise le_rfl (by omega)),fun p => ?_⟩
    simp only [val,sep,Pi.mul_apply,Pi.add_apply,eval_add,eval_mul,derivative_mul] at *
    rw [er,es]
    ring
  | raise _ ha _ ih =>
    obtain ⟨r,hr,eq⟩ := ih
    exact ⟨_,hr.raise ha (by omega),eq⟩


@[simp] theorem val_mul (f g : Form F) (p : F[X]) : val (f*g) p = val f p * val g p := by
  simp [val]
@[simp] theorem val_sub (f g : Form F) (p : F[X]) : val (f-g) p = val f p - val g p := by
  simp [val]
@[simp] theorem val_const (x p : F[X]) : val (fun _ => C x) p = x := eval_C
@[simp] theorem val_pow (f : Form F) (n : ℕ) (p : F[X]) : val (f^n) p = val f p ^ n := by
  simp [val]

/-- Differentiation along the equation with a single factor of the
separant clearing the denominator introduced by P''. -/
theorem scaled (hf : Expr a b f) (ha : 0 < a) (hb : 0 < b) (hg : Expr t u g) :
    ∃ r, Expr (t+(a-1)) (u+b) r ∧ ∀ p, val f p = 0 →
      val r p = val (sep f) p * derivative (val g p) := by
  obtain ⟨x,hx,ex⟩ := hf.chain
  obtain ⟨y,hy,ey⟩ := hg.chain
  have term : Expr (t+(a-1)) (u+b) (x * sep g) := by
    by_cases z : sep g = 0
    · rw [z,mul_zero]; exact Expr.zero
    have := hg.partial.2 z
    exact (hx.mul hg.partial.1).raise (by omega) (by omega)
  refine ⟨_,((hy.mul hf.partial.1).raise le_rfl (by omega)).sub term,fun p root => ?_⟩
  have eq := ex p
  rw [root,map_zero] at eq
  rw [val_sub,val_mul,val_mul,ey]
  linear_combination val (sep g) p * eq

def tau (n : ℕ) := 2*n-3
def iter (l : ℕ) (p : F[X]) := derivative^[l] p

theorem iter_succ (l : ℕ) (p : F[X]) : iter (l+1) p = derivative (iter l p) :=
  Function.iterate_succ_apply' _ _ _

theorem step (S N P : F[X]) (m : ℕ) (pos : 0 < m) (eq : N = P*S^m) :
    S*derivative N*S - C (m : F) * N * (S*derivative S) =
      derivative P * S^(m+2) := by
  rw [eq,derivative_mul,derivative_pow]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [Nat.succ_sub_one,pow_add,pow_succ S r]
  ring

/-- Reconstruct the l-th derivative with denominator S^(2l−3).
No division in the polynomial ring is required. -/
theorem numerator (hf : Expr a b f) (ha : 0 < a) (hb : 0 < b)
    (l : ℕ) (hl : 2 ≤ l) :
    ∃ r, Expr (1+tau l*(a-1)) (tau l*(b-1)+l) r ∧
      ∀ p, val f p = 0 → val r p = iter l p * val (sep f) p ^ tau l := by
  induction l, hl using Nat.le_induction with
  | base =>
    obtain ⟨x,hx,ex⟩ := hf.chain
    refine ⟨_,hx.neg.raise ?_ ?_,fun p root => ?_⟩
    · simp [tau]; omega
    · simp [tau]; omega
    have eq := ex p
    rw [root,map_zero] at eq
    rw [show tau 2 = 1 from rfl,pow_one,show iter 2 p = p.derivative.derivative from rfl,
      show val (-x) p = -val x p by simp [val]]
    exact neg_eq_of_add_eq_zero_right eq.symm
  | succ l hl ih =>
    obtain ⟨r,hr,er⟩ := ih
    obtain ⟨u,hu,eu⟩ := scaled hf ha hb hr
    obtain ⟨v,hv,ev⟩ := scaled hf ha hb hf.partial.1
    have next : tau (l+1) = tau l + 2 := by unfold tau; omega
    refine ⟨_,((hu.mul hf.partial.1).raise ?_ ?_).sub
      ((((Expr.const (tau l : F[X])).mul hr).mul hv).raise ?_ ?_),fun p root => ?_⟩
    all_goals try rw [next,add_mul]; omega
    simp only [val_sub,val_mul,val_const,eu p root,ev p root,iter_succ,next]
    have h := step (val (sep f) p) (val r p) (iter l p) (tau l)
      (by unfold tau; omega) (er p root)
    simpa using h


variable {D : ℕ}

/-- All derivative numerators with a common denominator. -/
theorem padded (hf : Expr a b f) (ha : 0 < a) (hb : 0 < b) (l : ℕ) (hl : l ≤ D) :
    ∃ r, Expr (1+tau D*(a-1)) (tau D*(b-1)+D) r ∧
      ∀ p, val f p = 0 → val r p = iter l p * val (sep f) p ^ tau D := by
  have ex : ∃ r, Expr (1+tau l*(a-1)) (tau l*(b-1)+l) r ∧
      ∀ p, val f p = 0 → val r p = iter l p * val (sep f) p ^ tau l := by
    by_cases h : 2 ≤ l
    · exact numerator hf ha hb l h
    interval_cases l
    · exact ⟨_,by simpa [tau] using (Expr.y (F := F)),by simp [val,tau,iter]⟩
    exact ⟨_,by simpa [tau] using (Expr.v (F := F)),by simp [val,tau,iter]⟩
  obtain ⟨r,hr,eq⟩ := ex
  have nm : tau l + (tau D - tau l) = tau D := by unfold tau; omega
  have deg (k : ℕ) : tau l*k + (tau D - tau l)*k = tau D*k := by rw [← add_mul,nm]
  refine ⟨_,(hr.mul (hf.partial.1.pow (tau D - tau l))).raise ?_ ?_,fun p root => ?_⟩
  · rw [add_assoc,deg]
  · rw [add_right_comm,deg]; omega
  rw [val_mul,val_pow,eq p root,mul_assoc,← pow_add,nm]

def weight (x : F) (l : ℕ) : F[X] := C (l.factorial : F)⁻¹ * (C x-X)^l

theorem taylor_sum (x : F) (p : F[X]) (hp : p.natDegree ≤ D)
    (fact : ∀ l ≤ D, (l.factorial : F) ≠ 0) :
    ∑ l ∈ range (D+1), weight x l * iter l p = C (p.eval x) := by
  let q := p.map C
  have deg : (taylor X q).natDegree < D+1 := by
    rw [natDegree_taylor]
    exact Nat.lt_succ_of_le (natDegree_map_le.trans hp)
  have eq := (taylor X q).eval_eq_sum_range' deg (C x-X)
  rw [taylor_eval_sub,show q = p.map C from rfl,eval_map,eval₂_at_apply] at eq
  rw [eq]
  apply sum_congr rfl
  intro l hl
  have coeff : C (l.factorial : F) * (taylor X q).coeff l = iter l p := by
    rw [taylor_coeff,_root_.map_natCast]
    have h := congrFun (factorial_smul_hasseDeriv (R := F[X]) (k := l)) q
    rw [LinearMap.smul_apply,nsmul_eq_mul] at h
    have v := congrArg (eval X) h
    unfold q at v
    rw [eval_mul,eval_natCast,iterate_derivative_map,eval_map,eval₂_C_X] at v
    exact v
  rw [← coeff,weight]
  have unit : C (l.factorial : F)⁻¹ * C (l.factorial : F) = 1 := by
    rw [← map_mul,inv_mul_cancel₀ (fact l (Nat.le_of_lt_succ (mem_range.mp hl))),map_one]
  linear_combination ((C x-X)^l * (taylor X q).coeff l) * unit


theorem test (hf : Expr a b f) (ha : 0 < a) (hb : 0 < b)
    (fact : ∀ l ≤ D, (l.factorial : F) ≠ 0) (x y : F) :
    ∃ r, Expr (1+tau D*(a-1)) (tau D*(b-1)+D) r ∧
      ∀ p : F[X], p.natDegree ≤ D → val f p = 0 → val (sep f) p ≠ 0 →
        (p.eval x = y ↔ val r p = 0) := by
  choose! r hr er using (fun l (hl : l ≤ D) => padded hf ha hb l hl)
  let terms : ℕ → Form F := fun l => (fun _ => C (weight x l)) * r l
  have total : Expr (1+tau D*(a-1)) (tau D*(b-1)+D) (∑ l ∈ range (D+1), terms l) := by
    apply Expr.sum
    intro l hl
    exact ((Expr.const (weight x l)).mul (hr l (Nat.le_of_lt_succ
      (mem_range.mp hl)))).raise (by omega) (by omega)
  have last := (Expr.const (C y)).mul (hf.partial.1.pow (tau D))
  refine ⟨_,total.sub (last.raise (by omega) (by omega)),fun p hp root reg => ?_⟩
  have eq : val (∑ l ∈ range (D+1), terms l) p = C (p.eval x) * val (sep f) p ^ tau D := by
    rw [← taylor_sum x p hp fact,sum_mul]
    unfold val
    rw [Finset.sum_apply,eval_finsetSum]
    apply sum_congr rfl
    intro l hl
    change val (terms l) p = _
    unfold terms
    rw [val_mul,val_const,er l (Nat.le_of_lt_succ (mem_range.mp hl)) p root]
    exact (mul_assoc _ _ _).symm
  rw [val_sub,eq,val_mul,val_const,val_pow,← sub_mul,mul_eq_zero,
    or_iff_left (pow_ne_zero _ reg),sub_eq_zero]
  exact C_injective.eq_iff.symm

open WhirInterpolation (Fixed)
variable {A m B J : ℕ}

def stage (a : Fixed D A m B J → F) (i : ℕ) : Form F :=
  fun p => (hasseDeriv i (jet a)).map (evalRingHom p)

theorem stage_expr (a : Fixed D A m B J → F) (i : ℕ) :
    Expr (J-i) (B-i) (stage a i) := by
  let term : Fixed D A m B J → Form F := fun j p =>
    monomial (j.2.1.1.val-i)
      ((j.2.1.1.val.choose i : F[X]) *
        (monomial j.2.1.2.val (a j) * p^(j.1.val-j.2.1.1.val)))
  have eq : stage a i = ∑ j, term j := by
    funext p
    simp only [stage,jet,map_sum,Polynomial.map_sum,hasseDeriv_monomial,map_monomial,
      coe_evalRingHom,eval_mul,eval_natCast,eval_monomial,Finset.sum_apply,term]
  rw [eq]
  apply Expr.sum
  intro j _
  let v := j.2.1.1.val
  by_cases hi : i ≤ v
  · have h := (((Expr.const (v.choose i : F[X])).mul
        ((Expr.const (monomial j.2.1.2.val (a j))).mul (Expr.y.pow (j.1.val-v)))).mul
          (Expr.v.pow (v-i)))
    have hv := j.2.1.1.isLt
    have ht := j.1.isLt
    refine Expr.raise ?_ (a := J-i) (b := B-i) (t := 0+(0+(j.1.val-v)*1)+(v-i)*1)
      (u := 0+(0+(j.1.val-v)*0)+(v-i)*1) ?_ ?_
    · convert h using 1
      funext p
      simp [term,v,← C_mul_X_pow_eq_monomial]
    · unfold v at *; omega
    unfold v at *; omega
  have z : term j = 0 := by
    funext p
    unfold v at hi
    simp [term,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]
  rw [z]
  exact Expr.zero


theorem reconstruction (φ : F[X] →+* E) (inj : Function.Injective φ)
    (a : Fixed D A m B J → F) (i : ℕ) (hi : i < B) (bj : B ≤ J)
    (fact : ∀ l ≤ D, (l.factorial : F) ≠ 0) : Reconstruct φ a i := by
  intro x y
  obtain ⟨r,hr,er⟩ := test (stage_expr a i) (by omega) (by omega) fact x y
  obtain ⟨q,hq,eq⟩ := hr.realize φ
  obtain ⟨tot,part⟩ := mem_space.mp hq
  refine ⟨q,mem_space.mpr ⟨tot,le_min ((compatible true q rfl).trans tot) part⟩,?_⟩
  intro p hp reg
  have ne : val (sep (stage a i)) p ≠ 0 := by
    unfold val sep stage
    rw [derivative_map]
    exact reg.2
  rw [eq,← map_zero φ,inj.eq_iff]
  exact er p hp reg.1 ne

open WhirClassicalRounds
variable {n k α β : ℕ} {agr : ℚ}

theorem geometry (c : Certificate n k agr) (fact : ∀ l ≤ k-1, (l.factorial : F) ≠ 0) :
    WhirCounting.Geometry F c := by
  let E := FractionRing F[X]
  have inj : Function.Injective (algebraMap F[X] E) := IsFractionRing.injective _ _
  apply WhirPlane.geometry _ inj
  intro a nz i hi
  exact reconstruction _ inj a i (hi.trans_le (WhirCounting.bounds a nz).2.1)
    (numeric c).1.2.2.2.1 fact

open NativeFields (goldilocksModulus)
open WhirGoldFour (K)

def small (_c : Certificate n k agr) := k-1 < goldilocksModulus

theorem sizes :
    (∀ i, small (main13 i)) ∧ (∀ i, small (main14 i)) ∧
    (∀ i, small (key13 i)) ∧ (∀ i, small (key14 i)) ∧ (∀ i, small (aux14 i)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals intro i; fin_cases i <;> unfold small <;> decide +kernel

theorem factorial [CharP F goldilocksModulus] (d : ℕ) (h : d < goldilocksModulus) :
    (d.factorial : F) ≠ 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ,Nat.cast_mul]
    refine mul_ne_zero ?_ (ih (by omega))
    intro zero
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) h
      ((CharP.cast_eq_zero_iff F goldilocksModulus (d+1)).mp zero)

theorem gold_geometry [CharP F goldilocksModulus] (c : Certificate n k agr) (h : small c) :
    WhirCounting.Geometry F c :=
  geometry c fun l hl => factorial l (hl.trans_lt h)

theorem gold_list [CharP F goldilocksModulus]
    (c : Certificate (2^(α+β)) k agr) (limit : c.B ≤ 21) (h : small c)
    (xs ys : Fin (2^(α+β)) → F) (distinct : Function.Injective xs)
    (s : Finset F[X]) (close : ∀ p ∈ s, WhirCounting.Close k c.A xs ys p) :
    s.card ≤ LiftWhirAndGkr.bjListSize α β :=
  WhirCounting.gold_list c limit xs ys distinct (gold_geometry c h) s close

theorem gold_scalar (c : Certificate n k agr) (xs : Fin n → K)
    (distinct : Function.Injective xs) (size : WhirIncidence.fits c) (big : WhirFiber.large c)
    (limit : c.B ≤ 21) (h : small c) (res : WhirFiber.Residual c xs) :
    WhirAgreement.ScalarEstimate c xs :=
  WhirFiber.gold_scalar c xs distinct size big limit (gold_geometry c h) res

end
end FormalProof4FHE.HasteBoots.WhirTaylor
