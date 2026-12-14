module
public import FormalProof4FHE.HasteBoots.WhirSpace

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirJointGeometry
open WhirSpace WhirIncidence WhirLine WhirInterpolation WhirAgreement
open WhirCounting (jet Regular plug)
open WhirTaylor (tau step iter iter_succ weight taylor_sum)
open Polynomial Finset
open scoped Classical
noncomputable section

variable {F E : Type} [Field F] [Field E]
abbrev Form (F : Type) [Field F] := F → F[X] → F[X][X]
def val (f : Form F) (z : F) (p : F[X]) := (f z p).eval p.derivative
def sep (f : Form F) : Form F := fun z p => (f z p).derivative

/-- Track the challenge degree separately from the total jet degree
and the degree in the first derivative. -/
inductive Expr : ℕ → ℕ → ℕ → Form F → Prop where
  | const (r : F[X]) : Expr 0 0 0 (fun _ _ => C r)
  | challenge : Expr 1 0 0 (fun z _ => C (C z))
  | y : Expr 0 1 0 (fun _ p => C p)
  | v : Expr 0 1 1 (fun _ _ => X)
  | add {w t u f g} : Expr w t u f → Expr w t u g → Expr w t u (f+g)
  | mul {w t u h a b f g} : Expr w t u f → Expr h a b g → Expr (w+h) (t+a) (u+b) (f*g)
  | raise {w t u h a b f} : Expr w t u f → w ≤ h → t ≤ a → u ≤ b → Expr h a b f

variable {w t u Z a b : ℕ} {f g : Form F}

theorem Expr.zero : Expr w t u (0 : Form F) := by
  simpa using! (Expr.const (0 : F[X])).raise (Nat.zero_le w) (Nat.zero_le t) (Nat.zero_le u)

theorem Expr.neg (h : Expr w t u f) : Expr w t u (-f) := by
  rw [← neg_one_mul f]
  simpa only [map_neg,map_one,zero_add] using! (Expr.const (-1)).mul h

theorem Expr.sub (h : Expr w t u f) (k : Expr w t u g) : Expr w t u (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem Expr.pow (h : Expr w t u f) (n : ℕ) : Expr (n*w) (n*t) (n*u) (f^n) := by
  induction n with
  | zero =>
    simp only [zero_mul,pow_zero]
    simpa using! (Expr.const (1 : F[X]))
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    exact ih.mul h

theorem Expr.sum {I : Type} (s : Finset I) (r : I → Form F)
    (h : ∀ i ∈ s, Expr w t u (r i)) : Expr w t u (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Expr.zero (F := F) (w := w) (t := t) (u := u))
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem sep_mul (f g : Form F) : sep (f*g) = sep f*g + f*sep g := by
  funext z p
  simp [sep,derivative_mul]

theorem Expr.partial (h : Expr w t u f) :
    Expr w (t-1) (u-1) (sep f) ∧ (sep f ≠ 0 → 0 < t ∧ 0 < u) := by
  induction h with
  | const r =>
    rw [show sep (fun _ : F => fun _ : F[X] => C r) = 0 by funext z p; simp [sep]]
    exact ⟨zero,by simp⟩
  | challenge =>
    rw [show sep (fun z (_ : F[X]) => C (C z)) = (0 : Form F) by funext z p; simp [sep]]
    exact ⟨zero,by simp⟩
  | y =>
    rw [show sep (fun _ : F => fun p : F[X] => C p) = 0 by funext z p; simp [sep]]
    exact ⟨zero,by simp⟩
  | v =>
    rw [show sep (fun _ : F => fun _ : F[X] => X) = (fun _ _ => C (1 : F[X])) by funext z p; simp [sep]]
    exact ⟨const 1,by simp⟩
  | @add w t u f g _ _ ih ik =>
    rw [show sep (f+g) = sep f + sep g by funext z p; simp [sep]]
    refine ⟨ih.1.add ik.1,fun ne => ?_⟩
    by_cases z : sep f = 0
    · exact ik.2 (by simpa [z] using ne)
    exact ih.2 z
  | @mul w t u h a b f g hf hg ih ik =>
    rw [sep_mul]
    have left : Expr (w+h) (t+a-1) (u+b-1) (sep f*g) := by
      by_cases z : sep f = 0
      · rw [z,zero_mul]; exact zero
      have := ih.2 z
      exact (ih.1.mul hg).raise (by omega) (by omega) (by omega)
    have right : Expr (w+h) (t+a-1) (u+b-1) (f*sep g) := by
      by_cases z : sep g = 0
      · rw [z,mul_zero]; exact zero
      have := ik.2 z
      exact (hf.mul ik.1).raise (by omega) (by omega) (by omega)
    refine ⟨left.add right,fun ne => ?_⟩
    by_cases z : sep f = 0
    · have := ik.2 (fun eq => ne (by simp [eq,z]))
      omega
    have := ih.2 z
    omega
  | raise _ _ _ _ ih =>
    exact ⟨ih.1.raise (by omega) (by omega) (by omega),fun ne => by have := ih.2 ne; omega⟩

theorem Expr.chain (h : Expr w t u f) :
    ∃ r, Expr w t (u+1) r ∧ ∀ z p, derivative (val f z p) =
      val r z p + p.derivative.derivative * val (sep f) z p := by
  induction h with
  | const x => exact ⟨_,(const x.derivative).raise le_rfl le_rfl (by decide),by simp [val,sep]⟩
  | challenge => exact ⟨_,zero,by simp [val,sep]⟩
  | y => exact ⟨_,v,by simp [val,sep]⟩
  | v => exact ⟨_,zero,by simp [val,sep]⟩
  | add _ _ ih ik =>
    obtain ⟨r,hr,er⟩ := ih
    obtain ⟨s,hs,es⟩ := ik
    refine ⟨_,hr.add hs,fun z p => ?_⟩
    simp only [val,sep,Pi.add_apply,eval_add,map_add] at *
    rw [er,es]
    ring
  | mul hf hg ih ik =>
    obtain ⟨r,hr,er⟩ := ih
    obtain ⟨s,hs,es⟩ := ik
    refine ⟨_,((hr.mul hg).raise le_rfl le_rfl (by omega)).add
      ((hf.mul hs).raise le_rfl le_rfl (by omega)),fun z p => ?_⟩
    simp only [val,sep,Pi.mul_apply,Pi.add_apply,eval_add,eval_mul,derivative_mul] at *
    rw [er,es]
    ring
  | raise _ hw ha _ ih =>
    obtain ⟨r,hr,eq⟩ := ih
    exact ⟨_,hr.raise hw ha (by omega),eq⟩


@[simp] theorem val_mul (f g : Form F) (z : F) (p : F[X]) : val (f*g) z p = val f z p * val g z p := by
  simp [val]
@[simp] theorem val_sub (f g : Form F) (z : F) (p : F[X]) : val (f-g) z p = val f z p - val g z p := by
  simp [val]
@[simp] theorem val_const (x : F[X]) (z : F) (p : F[X]) : val (fun _ _ => C x) z p = x := eval_C
@[simp] theorem val_pow (f : Form F) (n : ℕ) (z : F) (p : F[X]) : val (f^n) z p = val f z p ^ n := by
  simp [val]

/-- Differentiation along the equation with a single factor of the
separant clearing the denominator introduced by P''. -/
theorem scaled (hf : Expr Z a b f) (ha : 0 < a) (hb : 0 < b) (hg : Expr w t u g) :
    ∃ r, Expr (w+Z) (t+(a-1)) (u+b) r ∧ ∀ z p, val f z p = 0 →
      val r z p = val (sep f) z p * derivative (val g z p) := by
  obtain ⟨x,hx,ex⟩ := hf.chain
  obtain ⟨y,hy,ey⟩ := hg.chain
  have term : Expr (w+Z) (t+(a-1)) (u+b) (x * sep g) := by
    by_cases z : sep g = 0
    · rw [z,mul_zero]; exact Expr.zero
    have := hg.partial.2 z
    exact (hx.mul hg.partial.1).raise (by omega) (by omega) (by omega)
  refine ⟨_,((hy.mul hf.partial.1).raise le_rfl le_rfl (by omega)).sub term,fun z p root => ?_⟩
  have eq := ex z p
  rw [root,map_zero] at eq
  rw [val_sub,val_mul,val_mul,ey]
  linear_combination val (sep g) z p * eq

/-- Reconstruct the l-th derivative with denominator S^(2l−3).
No division in the polynomial ring is required. -/
theorem numerator (hf : Expr Z a b f) (ha : 0 < a) (hb : 0 < b)
    (l : ℕ) (hl : 2 ≤ l) :
    ∃ r, Expr (tau l*Z) (1+tau l*(a-1)) (tau l*(b-1)+l) r ∧
      ∀ z p, val f z p = 0 → val r z p = iter l p * val (sep f) z p ^ tau l := by
  induction l, hl using Nat.le_induction with
  | base =>
    obtain ⟨x,hx,ex⟩ := hf.chain
    refine ⟨_,hx.neg.raise ?_ ?_ ?_,fun z p root => ?_⟩
    · simp [tau]
    · simp [tau]; omega
    · simp [tau]; omega
    have eq := ex z p
    rw [root,map_zero] at eq
    rw [show tau 2 = 1 from rfl,pow_one,show iter 2 p = p.derivative.derivative from rfl,
      show val (-x) z p = -val x z p by simp [val]]
    exact neg_eq_of_add_eq_zero_right eq.symm
  | succ l hl ih =>
    obtain ⟨r,hr,er⟩ := ih
    obtain ⟨u,hu,eu⟩ := scaled hf ha hb hr
    obtain ⟨v,hv,ev⟩ := scaled hf ha hb hf.partial.1
    have next : tau (l+1) = tau l + 2 := by unfold tau; omega
    refine ⟨_,((hu.mul hf.partial.1).raise ?_ ?_ ?_).sub
      ((((Expr.const (tau l : F[X])).mul hr).mul hv).raise ?_ ?_ ?_),fun z p root => ?_⟩
    all_goals try rw [next,add_mul]; omega
    simp only [val_sub,val_mul,val_const,eu z p root,ev z p root,iter_succ,next]
    have h := step (val (sep f) z p) (val r z p) (iter l p) (tau l)
      (by unfold tau; omega) (er z p root)
    simpa using h


variable {D : ℕ}

/-- All derivative numerators with a common denominator. -/
theorem padded (hf : Expr Z a b f) (ha : 0 < a) (hb : 0 < b) (l : ℕ) (hl : l ≤ D) :
    ∃ r, Expr (tau D*Z) (1+tau D*(a-1)) (tau D*(b-1)+D) r ∧
      ∀ z p, val f z p = 0 → val r z p = iter l p * val (sep f) z p ^ tau D := by
  have ex : ∃ r, Expr (tau l*Z) (1+tau l*(a-1)) (tau l*(b-1)+l) r ∧
      ∀ z p, val f z p = 0 → val r z p = iter l p * val (sep f) z p ^ tau l := by
    by_cases h : 2 ≤ l
    · exact numerator hf ha hb l h
    interval_cases l
    · exact ⟨_,by simpa [tau] using (Expr.y (F := F)),by simp [val,tau,iter]⟩
    exact ⟨_,by simpa [tau] using (Expr.v (F := F)),by simp [val,tau,iter]⟩
  obtain ⟨r,hr,eq⟩ := ex
  have nm : tau l + (tau D - tau l) = tau D := by unfold tau; omega
  have deg (k : ℕ) : tau l*k + (tau D - tau l)*k = tau D*k := by rw [← add_mul,nm]
  refine ⟨_,(hr.mul (hf.partial.1.pow (tau D - tau l))).raise ?_ ?_ ?_,fun z p root => ?_⟩
  · rw [deg]
  · rw [add_assoc,deg]
  · rw [add_right_comm,deg]; omega
  rw [val_mul,val_pow,eq z p root,mul_assoc,← pow_add,nm]

theorem test (hf : Expr Z a b f) (ha : 0 < a) (hb : 0 < b)
    (fact : ∀ l ≤ D, (l.factorial : F) ≠ 0) (x y v : F) :
    ∃ r, Expr (1+tau D*Z) (1+tau D*(a-1)) (tau D*(b-1)+D) r ∧
      ∀ z : F, ∀ p : F[X], p.natDegree ≤ D → val f z p = 0 → val (sep f) z p ≠ 0 →
        (p.eval x = y + z*v ↔ val r z p = 0) := by
  choose! r hr er using (fun l (hl : l ≤ D) => padded hf ha hb l hl)
  let terms : ℕ → Form F := fun l => (fun _ _ => C (weight x l)) * r l
  have total : Expr (tau D*Z) (1+tau D*(a-1)) (tau D*(b-1)+D) (∑ l ∈ range (D+1), terms l) := by
    apply Expr.sum
    intro l hl
    exact ((Expr.const (weight x l)).mul (hr l (Nat.le_of_lt_succ
      (mem_range.mp hl)))).raise (by omega) (by omega) (by omega)
  let line : Form F := fun z _ => C (C y) + C (C z) * C (C v)
  have lineDeg : Expr 1 0 0 line :=
    ((Expr.const (C y)).raise (by decide) le_rfl le_rfl).add (Expr.challenge.mul (Expr.const (C v)))
  have last := lineDeg.mul (hf.partial.1.pow (tau D))
  refine ⟨_,(total.raise (Nat.le_add_left _ 1) le_rfl le_rfl).sub (last.raise (by omega) (by omega) (by omega)),fun z p hp root reg => ?_⟩
  have eq : val (∑ l ∈ range (D+1), terms l) z p = C (p.eval x) * val (sep f) z p ^ tau D := by
    rw [← taylor_sum x p hp fact,sum_mul]
    unfold val
    rw [Finset.sum_apply,Finset.sum_apply,eval_finsetSum]
    apply sum_congr rfl
    intro l hl
    change val (terms l) z p = _
    unfold terms
    rw [val_mul,val_const,er l (Nat.le_of_lt_succ (mem_range.mp hl)) z p root]
    exact (mul_assoc _ _ _).symm
  rw [val_sub,eq,val_mul,show val line z p = C (y + z*v) by simp [val,line],val_pow,← sub_mul,mul_eq_zero,
    or_iff_left (pow_ne_zero _ reg),sub_eq_zero]
  exact C_injective.eq_iff.symm


def triple (φ : F[X] →+* E) (z : F) (p y : F[X]) : Fin 3 → E :=
  ![φ (C z),φ p,φ y]

theorem Expr.coordinates (h : Expr w t u f) (φ : F[X] →+* E) :
    ∃ q : Poly E, deg q ≤ ![w,t,u] ∧ ∀ z p y,
      MvPolynomial.eval (triple φ z p y) q = φ ((f z p).eval y) := by
  induction h with
  | const r =>
    refine ⟨MvPolynomial.C (φ r),?_,by simp⟩
    intro j; simp [deg]
  | challenge =>
    refine ⟨MvPolynomial.X 0,?_,by simp [triple]⟩
    intro j; fin_cases j <;> simp [deg,MvPolynomial.degreeOf_X]
  | y =>
    refine ⟨MvPolynomial.X 1,?_,by simp [triple]⟩
    intro j; fin_cases j <;> simp [deg,MvPolynomial.degreeOf_X]
  | v =>
    refine ⟨MvPolynomial.X 2,?_,by simp [triple]⟩
    intro j; fin_cases j <;> simp [deg,MvPolynomial.degreeOf_X]
  | add _ _ ih ik =>
    obtain ⟨p,hp,ep⟩ := ih
    obtain ⟨q,hq,eq⟩ := ik
    refine ⟨p+q,?_,by simp [ep,eq]⟩
    intro j
    exact (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le (hp j) (hq j))
  | mul _ _ ih ik =>
    obtain ⟨p,hp,ep⟩ := ih
    obtain ⟨q,hq,eq⟩ := ik
    refine ⟨p*q,((deg_mul_le _ _).trans (add_le_add hp hq)).trans ?_,by simp [ep,eq]⟩
    intro j
    fin_cases j <;> exact le_rfl
  | raise _ _ _ _ ih =>
    obtain ⟨q,hq,eq⟩ := ih
    refine ⟨q,hq.trans ?_,eq⟩
    intro j
    fin_cases j <;> simp <;> omega

theorem coeff_expr (q : F[X]) (h : q.natDegree ≤ Z) :
    Expr Z 0 0 (fun z _ => C (C (q.eval z))) := by
  let term : ℕ → Form F := fun i => (fun _ _ => C (C (q.coeff i))) * (fun z _ => C (C z))^i
  have eq : (fun z (_ : F[X]) => C (C (q.eval z))) = ∑ i ∈ range (Z+1), term i := by
    funext z p
    rw [q.eval_eq_sum_range' (Nat.lt_succ_of_le h)]
    simp [term]
  rw [eq]
  apply Expr.sum
  intro i hi
  have := mem_range.mp hi
  exact ((Expr.const _).mul (Expr.challenge.pow i)).raise (by omega) (by simp) (by simp)

variable {A m B J n L d : ℕ}
def stage (q : VectorP F D A m B J) (i : ℕ) : Form F :=
  fun z p => (hasseDeriv i (jet (Coeff q z))).map (evalRingHom p)

theorem stage_expr (q : VectorP F D A m B J) (i : ℕ)
    (weight : ∀ j, Weight j.1.val Z (q j)) :
    Expr Z (J-i) (B-i) (stage q i) := by
  let term : Fixed D A m B J → Form F := fun j z p =>
    monomial (j.2.1.1.val-i)
      ((j.2.1.1.val.choose i : F[X]) *
        (monomial j.2.1.2.val ((q j).eval z) * p^(j.1.val-j.2.1.1.val)))
  have eq : stage q i = ∑ j, term j := by
    funext z p
    simp only [stage,jet,map_sum,Polynomial.map_sum,hasseDeriv_monomial,map_monomial,
      coe_evalRingHom,eval_mul,eval_natCast,eval_monomial,Finset.sum_apply,term,Coeff]
  rw [eq]
  apply Expr.sum
  intro j _
  let v := j.2.1.1.val
  by_cases hi : i ≤ v
  · have degq : (q j).natDegree ≤ Z := by
      by_cases z : q j = 0
      · simp [z]
      have := weight j z
      omega
    have h := ((((coeff_expr _ degq).mul (Expr.const
        ((v.choose i : F[X]) * X ^ j.2.1.2.val))).mul
          (Expr.y.pow (j.1.val-v))).mul (Expr.v.pow (v-i)))
    have hv := j.2.1.1.isLt
    have ht := j.1.isLt
    have h' := h.raise (h := Z) (a := J-i) (b := B-i)
      (by simp) (by unfold v at *; omega) (by unfold v at *; omega)
    convert h' using 1
    funext z p
    simp only [term,v,Pi.mul_apply,Pi.pow_apply,← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_natCast]
    ring
  have zero : term j = 0 := by
    funext z p
    unfold v at hi
    simp [term,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]
  rw [zero]
  exact Expr.zero


def coords (φ : F[X] →+* E) (p : Point F) := triple φ p.1 p.2 p.2.derivative

theorem path_eq (φ : F[X] →+* E) (r : Graph F) (z : F) :
    coords φ (z,atZ r z) =
      path ![0,φ r.1,φ r.1.derivative] ![0,φ r.2,φ r.2.derivative] (φ (C z)) := by
  funext j
  fin_cases j <;> simp [coords,triple,path,atZ,derivative_add]

def bounds (D J B Z i : ℕ) : Box :=
  ![1+tau D*Z,1+tau D*(J-i-1),tau D*(B-i-1)+D]

def cost (D J B Z i : ℕ) :=
  let t := 1+(2*D-3)*Z
  let u := 1+(2*D-3)*(J-i-1)
  let v := (2*D-3)*(B-i-1)+D
  Z*(u*v+v*u)+(J-i)*(t*v+v*t)+(B-i)*(t*u+u*t)

def total (D J B Z : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => total D J B Z i + cost D J B Z i

theorem stage_cover (xs f g : Fin n → F)
    (q : VectorP F D A m B J) (weight : ∀ j, Weight j.1.val Z (q j))
    (bj : B ≤ J) (hd : 0 < D) (fact : ∀ l ≤ D, (l.factorial : F) ≠ 0)
    (i : ℕ) (hi : i < B) (s : Finset (Point F))
    (info : ∀ p ∈ s, p.2.natDegree ≤ D ∧ Regular (jet (Coeff q p.1)) i p.2)
    (off : ∀ p ∈ s, ∀ r, low D r → L ≤ (common xs f g r).card →
      WhirFiber.branch q i r → ¬ onGraph r p) :
    cover s (cost D J B Z i) (surface xs f g D L) := by
  by_cases ne : s.Nonempty
  case neg => exact ⟨0,Fin.elim0,Fin.elim0,fun j => Fin.elim0 j,
    fun p hp => (ne ⟨p,hp⟩).elim,by simp⟩
  let E := FractionRing F[X]
  let φ := algebraMap F[X] E
  have inj : Function.Injective φ := IsFractionRing.injective _ _
  have one : Set.InjOn (coords φ) s := by
    intro p _ r _ eq
    exact Prod.ext (C_injective (inj (congrFun eq 0))) (inj (congrFun eq 1))
  have h := stage_expr q i weight
  obtain ⟨Q,hQ,eq⟩ := h.coordinates φ
  have reg (p) (hp : p ∈ s) : val (stage q i) p.1 p.2 = 0 ∧ val (sep (stage q i)) p.1 p.2 ≠ 0 := by
    simp only [val,sep,stage,derivative_map]
    exact (info p hp).2
  have nz : Q ≠ 0 := by
    intro zero
    obtain ⟨p,hp⟩ := ne
    have flat : stage q i p.1 p.2 = 0 := by
      apply Polynomial.funext
      intro y
      apply inj
      rw [← eq,zero,map_zero,eval_zero,map_zero]
    apply (reg p hp).2
    simp [val,sep,flat]
  have vanish (p) (hp : p ∈ s) : MvPolynomial.eval (coords φ p) Q = 0 :=
    (eq _ _ _).trans ((congrArg φ (reg p hp).1).trans (map_zero φ))
  have tests : Tests xs f g (coords φ) s (bounds D J B Z i) := by
    intro j
    obtain ⟨r,hr,er⟩ := test h (by omega) (by omega) fact (xs j) (f j) (g j)
    obtain ⟨v,hv,ev⟩ := hr.coordinates φ
    refine ⟨v,hv,fun p hp => ?_⟩
    unfold coords
    rw [ev,← map_zero φ,inj.eq_iff]
    exact er _ _ (info p hp).1 (reg p hp).1 (reg p hp).2
  have outside : Outside xs f g D L (coords φ) s Q := by
    intro t sub existsP r lo many same
    refine ⟨![0,φ r.1,φ r.1.derivative],![0,φ r.2,φ r.2.derivative],?_,?_⟩
    · intro p hp
      refine ⟨φ (C p.1),?_⟩
      rw [← path_eq,show (p.1,atZ r p.1) = p from Prod.ext rfl (same p hp).symm]
    by_contra! all
    obtain ⟨p,hp⟩ := existsP
    apply off p (sub hp) r lo many _ (same p hp)
    refine ⟨fun z => ?_,p.1,?_⟩
    · have root := all (φ (C z))
      rw [← path_eq,coords,eq,← map_zero φ,inj.eq_iff] at root
      exact root
    rw [← show p.2 = atZ r p.1 from same p hp]
    exact (info p (sub hp)).2
  have pos (j) : 0 < bounds D J B Z i j := by
    fin_cases j <;> simp [bounds]; omega
  obtain ⟨m,v,b,ok,all,sz⟩ := surface_cover one nz vanish tests outside pos
  exact ⟨m,v,b,ok,all,sz.trans (mix_mono hQ le_rfl le_rfl)⟩

theorem joint (xs f g : Fin n → F) (distinct : Function.Injective xs)
    (q : VectorP F D A m B J) (weight : ∀ j, Weight j.1.val Z (q j))
    (bj : B ≤ J) (hd : 0 < D) (fact : ∀ l ≤ D, (l.factorial : F) ≠ 0)
    (db : d ≤ B) (dl : D < L) (la : L ≤ A) (an : A ≤ n)
    (s : Finset (Point F))
    (info : ∀ p ∈ s, close xs f g D A p ∧
      (∃ i < d, Regular (jet (Coeff q p.1)) i p.2) ∧
      ∀ r, low D r → L ≤ (common xs f g r).card →
        (∃ i < d, WhirFiber.branch q i r) → ¬ onGraph r p) :
    (s.image Prod.fst).card * (A-D) * (A-L+1) ≤
      (n-L+1)*(n-D)*total D J B Z d := by
  let t := fun i => s.filter fun p => Regular (jet (Coeff q p.1)) i p.2
  have small : (s.image Prod.fst).card ≤ ∑ i ∈ range d, ((t i).image Prod.fst).card := by
    refine (card_le_card (show s.image Prod.fst ⊆ (range d).biUnion
      (fun i => (t i).image Prod.fst) from ?_)).trans card_biUnion_le
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi,r⟩ := (info p hp).2.1
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_image_of_mem _ (mem_filter.mpr ⟨hp,r⟩)⟩
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small)).trans ?_
  suffices ∀ a ≤ d, (∑ i ∈ range a, ((t i).image Prod.fst).card) * (A-D) * (A-L+1) ≤
      (n-L+1)*(n-D)*total D J B Z a from this d le_rfl
  intro a
  induction a with
  | zero => simp [total]
  | succ i ih =>
    intro hi
    have good (p) (hp : p ∈ t i) := info p (mem_filter.mp hp).1
    have cov := stage_cover xs f g q weight bj hd fact i (by omega) (t i)
      (fun p hp => ⟨(good p hp).1.1,(mem_filter.mp hp).2⟩)
      (L := L) (fun p hp r lo many br => (good p hp).2.2 r lo many ⟨i,hi,br⟩)
    have count := off_count xs f g distinct (t i) (fun p hp => (good p hp).1.1)
      (frequency xs f g _ (fun p hp => (good p hp).1)) dl la an cov
    rw [sum_range_succ,add_mul,add_mul,total,mul_add _ (total _ _ _ _ _) _]
    exact Nat.add_le_add (ih (by omega)) count

end
end FormalProof4FHE.HasteBoots.WhirJointGeometry
