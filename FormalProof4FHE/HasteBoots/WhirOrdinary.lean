module
public import FormalProof4FHE.HasteBoots.WhirJointGeometry

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirOrdinary
open WhirTaylor (Form Expr sep iter iter_succ step weight taylor_sum)
open WhirPlane WhirIncidence WhirAgreement WhirLine WhirInterpolation
open Polynomial Finset
open scoped Classical
noncomputable section

variable {F E : Type} [Field F] [Field E] {t u a b D : ℕ} {f g : Form F}

/-- For the ordinary equation, the first coordinate is a constant
challenge. The second is the candidate polynomial itself. -/
def val (f : Form F) (z : F) (p : F[X]) := (f (C z)).eval p

theorem chain (h : Expr t u f) :
    ∃ r, Expr t u r ∧ ∀ z p, derivative (val f z p) =
      val r z p + p.derivative * val (sep f) z p := by
  induction h with
  | const x => exact ⟨_,(Expr.const x.derivative).raise le_rfl (by decide),by simp [val,sep]⟩
  | y => exact ⟨_,Expr.zero,by simp [val,sep]⟩
  | v => exact ⟨_,Expr.zero,by simp [val,sep]⟩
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
    refine ⟨_,(hr.mul hg).add (hf.mul hs),fun z p => ?_⟩
    simp only [val,sep,Pi.mul_apply,Pi.add_apply,eval_add,eval_mul,derivative_mul] at *
    rw [er,es]
    ring
  | raise _ ha _ ih =>
    obtain ⟨r,hr,eq⟩ := ih
    exact ⟨_,hr.raise ha (by omega),eq⟩

@[simp] theorem val_mul (f g : Form F) (z : F) (p : F[X]) : val (f*g) z p = val f z p * val g z p := by
  simp [val]
@[simp] theorem val_sub (f g : Form F) (z : F) (p : F[X]) : val (f-g) z p = val f z p - val g z p := by
  simp [val]
@[simp] theorem val_const (x : F[X]) (z : F) (p : F[X]) : val (fun _ => C x) z p = x := eval_C
@[simp] theorem val_pow (f : Form F) (n : ℕ) (z : F) (p : F[X]) : val (f^n) z p = val f z p ^ n := by
  simp [val]

/-- Differentiation along the equation with a single factor of the
separant clearing the denominator introduced by P'. -/
theorem scaled (hf : Expr a b f) (ha : 0 < a) (hb : 0 < b) (hg : Expr t u g) :
    ∃ r, Expr (t+(a-1)) (u+(b-1)) r ∧ ∀ z p, val f z p = 0 →
      val r z p = val (sep f) z p * derivative (val g z p) := by
  obtain ⟨x,hx,ex⟩ := chain hf
  obtain ⟨y,hy,ey⟩ := chain hg
  have term : Expr (t+(a-1)) (u+(b-1)) (x * sep g) := by
    by_cases z : sep g = 0
    · rw [z,mul_zero]; exact Expr.zero
    have := hg.partial.2 z
    exact (hx.mul hg.partial.1).raise (by omega) (by omega)
  refine ⟨_,((hy.mul hf.partial.1).raise le_rfl (by omega)).sub term,fun z p root => ?_⟩
  have eq := ex z p
  rw [root,map_zero] at eq
  rw [val_sub,val_mul,val_mul,ey]
  linear_combination val (sep g) z p * eq

def tau (n : ℕ) := 2*n-1

/-- Reconstruct the l-th derivative with denominator S^(2l−1).
No division in the polynomial ring is required. -/
theorem numerator (hf : Expr a b f) (ha : 0 < a) (hb : 0 < b)
    (l : ℕ) (hl : 1 ≤ l) :
    ∃ r, Expr (1+tau l*(a-1)) (1+tau l*(b-1)) r ∧
      ∀ z p, val f z p = 0 → val r z p = iter l p * val (sep f) z p ^ tau l := by
  induction l, hl using Nat.le_induction with
  | base =>
    obtain ⟨x,hx,ex⟩ := chain hf
    refine ⟨_,hx.neg.raise ?_ ?_,fun z p root => ?_⟩
    · simp [tau]; omega
    · simp [tau]; omega
    have eq := ex z p
    rw [root,map_zero] at eq
    rw [show tau 1 = 1 from rfl,pow_one,show iter 1 p = p.derivative from rfl,
      show val (-x) z p = -val x z p by simp [val]]
    exact neg_eq_of_add_eq_zero_right eq.symm
  | succ l hl ih =>
    obtain ⟨r,hr,er⟩ := ih
    obtain ⟨u,hu,eu⟩ := scaled hf ha hb hr
    obtain ⟨v,hv,ev⟩ := scaled hf ha hb hf.partial.1
    have next : tau (l+1) = tau l + 2 := by unfold tau; omega
    refine ⟨_,((hu.mul hf.partial.1).raise ?_ ?_).sub
      ((((Expr.const (tau l : F[X])).mul hr).mul hv).raise ?_ ?_),fun z p root => ?_⟩
    all_goals try rw [next,add_mul]; omega
    simp only [val_sub,val_mul,val_const,eu z p root,ev z p root,iter_succ,next]
    have h := step (val (sep f) z p) (val r z p) (iter l p) (tau l)
      (by unfold tau; omega) (er z p root)
    simpa using h

/-- All derivative numerators with a common denominator. -/
theorem padded (hf : Expr a b f) (ha : 0 < a) (hb : 0 < b) (l : ℕ) (hl : l ≤ D) :
    ∃ r, Expr (1+tau D*(a-1)) (1+tau D*(b-1)) r ∧
      ∀ z p, val f z p = 0 → val r z p = iter l p * val (sep f) z p ^ tau D := by
  have ex : ∃ r, Expr (1+tau l*(a-1)) (1+tau l*(b-1)) r ∧
      ∀ z p, val f z p = 0 → val r z p = iter l p * val (sep f) z p ^ tau l := by
    by_cases h : 1 ≤ l
    · exact numerator hf ha hb l h
    have eq : l = 0 := by omega
    subst l
    refine ⟨fun _ => X,by simpa [tau] using (Expr.v (F := F)),by simp [val,tau,iter]⟩
  obtain ⟨r,hr,eq⟩ := ex
  have nm : tau l + (tau D - tau l) = tau D := by unfold tau; omega
  have deg (k : ℕ) : tau l*k + (tau D - tau l)*k = tau D*k := by rw [← add_mul,nm]
  refine ⟨_,(hr.mul (hf.partial.1.pow (tau D - tau l))).raise ?_ ?_,fun z p root => ?_⟩
  · rw [add_assoc,deg]
  · rw [add_assoc,deg]
  rw [val_mul,val_pow,eq z p root,mul_assoc,← pow_add,nm]

theorem test (hf : Expr a b f) (ha : 0 < a) (hb : 0 < b)
    (fact : ∀ l ≤ D, (l.factorial : F) ≠ 0) (x y w : F) :
    ∃ r, Expr (1+tau D*(a-1)) (1+tau D*(b-1)) r ∧
      ∀ z : F, ∀ p : F[X], p.natDegree ≤ D → val f z p = 0 → val (sep f) z p ≠ 0 →
        (p.eval x = y + z*w ↔ val r z p = 0) := by
  choose! r hr er using (fun l (hl : l ≤ D) => padded hf ha hb l hl)
  let terms : ℕ → Form F := fun l => (fun _ => C (weight x l)) * r l
  have total : Expr (1+tau D*(a-1)) (1+tau D*(b-1)) (∑ l ∈ range (D+1), terms l) := by
    apply Expr.sum
    intro l hl
    exact ((Expr.const (weight x l)).mul (hr l (Nat.le_of_lt_succ
      (mem_range.mp hl)))).raise (by omega) (by omega)
  let line : Form F := fun p => C (C y) + C p * C (C w)
  have lineDeg : Expr 1 0 line :=
    ((Expr.const (C y)).raise (by decide) le_rfl).add (Expr.y.mul (Expr.const (C w)))
  have last := lineDeg.mul (hf.partial.1.pow (tau D))
  refine ⟨_,total.sub (last.raise (by omega) (by omega)),fun z p hp root reg => ?_⟩
  have eq : val (∑ l ∈ range (D+1), terms l) z p = C (p.eval x) * val (sep f) z p ^ tau D := by
    rw [← taylor_sum x p hp fact,sum_mul]
    unfold val
    rw [Finset.sum_apply,eval_finsetSum]
    apply sum_congr rfl
    intro l hl
    change val (terms l) z p = _
    unfold terms
    rw [val_mul,val_const,er l (Nat.le_of_lt_succ (mem_range.mp hl)) z p root]
    exact (mul_assoc _ _ _).symm
  rw [val_sub,eq,val_mul,show val line z p = C (y + z*w) by simp [val,line],val_pow,← sub_mul,mul_eq_zero,
    or_iff_left (pow_ne_zero _ reg),sub_eq_zero]
  exact C_injective.eq_iff.symm

variable {n A m B J Z d : ℕ}

theorem challenge (q : F[X]) (h : q.natDegree ≤ Z) :
    Expr Z 0 (fun z : F[X] => C (q.eval₂ C z)) := by
  let term : ℕ → Form F := fun i => (fun _ => C (C (q.coeff i))) * (fun z => C z)^i
  have eq : (fun z : F[X] => C (q.eval₂ C z)) = ∑ i ∈ range (Z+1), term i := by
    funext z
    rw [eval₂_eq_sum_range' C (Nat.lt_succ_of_le h)]
    simp [term]
  rw [eq]
  apply Expr.sum
  intro i hi
  have := mem_range.mp hi
  exact ((Expr.const _).mul (Expr.y.pow i)).raise (by omega) (by simp)

theorem stage (q : VectorP F D A m B J) (h : ∀ j, Weight j.1.val Z (q j)) (d i : ℕ) :
    ∃ r, Expr (Z+J) J r ∧ ∀ z : F, r (C z) = hasseDeriv i (headEq q d z) := by
  let term (j : Fixed D A m B J) : Form F :=
    let b := j.2.1.1.val
    let t := j.1.val-b
    if b = d then
      (fun z : F[X] => C ((q j).eval₂ C z)) *
        (fun _ => C ((t.choose i : F[X]) * X ^ j.2.1.2.val)) *
        (fun _ => X)^(t-i)
    else 0
  refine ⟨∑ j, term j,?_,?_⟩
  · apply Expr.sum
    intro j _
    have deg : (q j).natDegree ≤ Z := by
      by_cases eq : q j = 0
      · simp [eq]
      have := h j eq
      omega
    unfold term
    dsimp only
    split
    · have := j.1.isLt
      exact (((challenge _ deg).mul (Expr.const _)).mul (Expr.v.pow _)).raise
        (by omega) (by omega)
    exact Expr.zero
  intro z
  simp only [headEq,WhirCounting.jet,finsetSum_coeff,map_sum,Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  simp only [term, coeff_monomial, Finsupp.single_apply, Coeff]
  split
  · rw [hasseDeriv_monomial]
    simp only [Pi.mul_apply,Pi.pow_apply,eval₂_at_apply,
      ← C_mul_X_pow_eq_monomial,map_mul,map_natCast]
    ring
  simp

theorem restrict_graph (h : Expr t u f) (r : Graph F) :
    ∃ q : F[X][X], q.natDegree ≤ t ∧ ∀ z, q.eval (C z) = val f z (atZ r z) := by
  induction h with
  | const x => exact ⟨C x,by simp,by simp⟩
  | y => exact ⟨X,by simp,by simp [val]⟩
  | v => exact ⟨C r.1 + X * C r.2,by compute_degree!,by intro z; simp only [val,atZ,eval_add,eval_mul,eval_C,eval_X]⟩
  | add _ _ ih ik =>
    obtain ⟨p,hp,ep⟩ := ih
    obtain ⟨q,hq,eq⟩ := ik
    exact ⟨p+q,natDegree_add_le_of_degree_le hp hq,by simp [ep,eq,val]⟩
  | mul _ _ ih ik =>
    obtain ⟨p,hp,ep⟩ := ih
    obtain ⟨q,hq,eq⟩ := ik
    exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),by simp [ep,eq]⟩
  | raise _ ht _ ih =>
    obtain ⟨p,hp,ep⟩ := ih
    exact ⟨p,hp.trans ht,ep⟩

def cost (D t : ℕ) := t * (1+tau D*(t-1))

theorem stage_cover (xs y w : Fin n → F) (s : Finset (Point F))
    (ht : 0 < t) (hu : 0 < u) (hd : 0 < D)
    (fact : ∀ l ≤ D, (l.factorial : F) ≠ 0) (h : Expr t u f)
    (good : ∀ p ∈ s, p.2.natDegree ≤ D ∧ val f p.1 p.2 = 0 ∧ val (sep f) p.1 p.2 ≠ 0)
    (line : ∀ v ⊆ s, thin xs y w D (D+1) v t) :
    cover s (cost D t) (curve xs y w D (D+1)) := by
  by_cases ne : s.Nonempty
  case neg => exact ⟨0,Fin.elim0,Fin.elim0,fun j => Fin.elim0 j,
    fun p hp => (ne ⟨p,hp⟩).elim,by simp⟩
  let E := FractionRing F[X]
  let φ := algebraMap F[X] E
  have inj : Function.Injective φ := IsFractionRing.injective _ _
  let coords := fun p : Point F => pair φ (C p.1) p.2
  have one : Set.InjOn coords s := by
    intro p _ r _ eq
    exact Prod.ext (C_injective (inj (congrFun eq 0))) (inj (congrFun eq 1))
  obtain ⟨q,hq,eq⟩ := h.coordinates φ
  have nz : q ≠ 0 := by
    intro zero
    obtain ⟨p,hp⟩ := ne
    have flat : f (C p.1) = 0 := by
      apply Polynomial.funext
      intro x
      apply inj
      rw [← eq,zero,map_zero,eval_zero,map_zero]
    apply (good p hp).2.2
    simp [val,sep,flat]
  have vanish (p) (hp : p ∈ s) : MvPolynomial.eval (coords p) q = 0 :=
    (eq _ _).trans ((congrArg φ (good p hp).2.1).trans (map_zero φ))
  let M := 1+tau D*(t-1)
  have tests (j : Fin n) : ∃ r : Plane E, r ∈ space E true M M ∧
      ∀ p ∈ s, agrees xs y w p j ↔ MvPolynomial.eval (coords p) r = 0 := by
    obtain ⟨r,hr,er⟩ := test h ht hu fact (xs j) (y j) (w j)
    obtain ⟨v,hv,ev⟩ := hr.coordinates φ
    have bound := (mem_space.mp hv).1
    refine ⟨v,mem_space.mpr ⟨bound,(compatible true v rfl).trans bound⟩,fun p hp => ?_⟩
    obtain ⟨dp,root,reg⟩ := good p hp
    unfold coords
    rw [ev,← map_zero φ,inj.eq_iff]
    exact er _ _ dp root reg
  have pos : 0 < M := by unfold M; omega
  have mt : t ≤ M := by
    have e := Nat.le_mul_of_pos_left (t-1) (show 0 < tau D by unfold tau; omega)
    unfold M; omega
  obtain ⟨m,v,b,ok,all,size⟩ := cover_aux coords (agrees xs y w) true pos pos
    (fun _ => le_rfl) q nz s one vanish tests
  refine ⟨m,v,b,?_,all,?_⟩
  · intro i
    obtain ⟨sub,bp,prop,lb⟩ := ok i
    refine ⟨sub,bp,fun r lo L same => (line _ sub r lo L same).trans (mt.trans (lb rfl)),?_⟩
    intro j out
    exact (prop j).resolve_left (fun hit => out (mem_filter.mpr ⟨mem_univ _,hit⟩))
  simp only [mixed,ite_true,Nat.sub_self,mul_zero,add_zero] at size
  exact size.trans (Nat.mul_le_mul_right _ (mem_space.mp hq).1)

theorem thin_of_off (xs y w : Fin n → F) (s : Finset (Point F))
    (h : Expr t u f)
    (root : ∀ p ∈ s, val f p.1 p.2 = 0)
    (off : ∀ p ∈ s, ∀ r, low D r → D+1 ≤ (common xs y w r).card →
      (∀ z, val f z (atZ r z) = 0) → ¬ onGraph r p) :
    thin xs y w D (D+1) s t := by
  intro r lo many same
  obtain ⟨q,deg,eq⟩ := restrict_graph h r
  by_cases ne : s.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp ne]
  have nz : q ≠ 0 := by
    intro zero
    obtain ⟨p,hp⟩ := ne
    exact off p hp r lo many (fun z => by rw [← eq,zero,eval_zero]) (same p hp)
  have one : Set.InjOn (fun p : Point F => C p.1) s := by
    intro p hp v hv e
    have fst := C_injective e
    exact Prod.ext fst ((same p hp).trans (by rw [fst]; exact (same v hv).symm))
  rw [← card_image_of_injOn one]
  refine (card_le_degree_of_subset_roots ?_).trans deg
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  rw [mem_roots nz,IsRoot,eq,← show p.2 = atZ r p.1 from same p hp]
  exact root p hp

def regular (Q : F[X][X]) (i : ℕ) (p : F[X]) :=
  (hasseDeriv i Q).eval p = 0 ∧ (derivative (hasseDeriv i Q)).eval p ≠ 0

theorem split (Q : F[X][X]) (nz : Q ≠ 0) (p : F[X]) (root : Q.eval p = 0)
    (char : ∀ i : ℕ, 0 < i → i ≤ Q.natDegree → (i : F) ≠ 0) :
    ∃ i < Q.natDegree, regular Q i p := by
  by_contra h
  have allZero (i : ℕ) (hi : i ≤ Q.natDegree) : (hasseDeriv i Q).eval p = 0 := by
    induction i with
    | zero => simpa using root
    | succ i ih =>
      have z : (derivative (hasseDeriv i Q)).eval p = 0 := by
        by_contra ne
        exact h ⟨i,hi,ih (by omega),ne⟩
      have eq := LinearMap.congr_fun (hasseDeriv_comp (R := F[X]) 1 i) Q
      simp only [LinearMap.comp_apply,hasseDeriv_one',LinearMap.smul_apply,
        Nat.choose_one_right,Nat.add_comm 1 i] at eq
      rw [eq,nsmul_eq_mul,eval_mul,eval_natCast] at z
      have unit : ((i+1 : ℕ) : F[X]) ≠ 0 := by
        simpa using (show C ((i+1 : ℕ) : F) ≠ 0 from C_ne_zero.mpr (char _ (by omega) hi))
      exact (mul_eq_zero.mp z).resolve_left unit
  have w := allZero Q.natDegree le_rfl
  rw [hasseDeriv_natDegree_eq_C,eval_C] at w
  exact (leadingCoeff_ne_zero.mpr nz) w

theorem count_off (xs y w : Fin n → F) (distinct : Function.Injective xs)
    (hd : 0 < D) (ha : D < A) (hn : A ≤ n) (hj : 0 < J)
    (fact : ∀ l ≤ D, (l.factorial : F) ≠ 0)
    (char : ∀ i : ℕ, 0 < i → i ≤ J → (i : F) ≠ 0)
    (q : VectorP F D A m B J) (h : ∀ j, Weight j.1.val Z (q j)) (d : ℕ)
    (deg : ∀ z, (headEq q d z).natDegree ≤ J)
    (s : Finset (Point F)) (info : ∀ p ∈ s, close xs y w D A p)
    (nz : ∀ p ∈ s, headEq q d p.1 ≠ 0)
    (root : ∀ p ∈ s, (headEq q d p.1).eval p.2 = 0)
    (off : ∀ p ∈ s, ∀ r, low D r → D+1 ≤ (common xs y w r).card →
      (∀ z, (headEq q d z).eval (atZ r z) = 0) → ¬ onGraph r p) :
    s.card * (A-D) ≤ J*((n-D)*cost D (Z+J)) := by
  let part := fun i => s.filter fun p => regular (headEq q d p.1) i p.2
  have size : s.card ≤ ∑ i ∈ range J, (part i).card := by
    refine (card_le_card (show s ⊆ (range J).biUnion part from ?_)).trans card_biUnion_le
    intro p hp
    obtain ⟨i,hi,r⟩ := split _ (nz _ hp) _ (root _ hp)
      (fun j hj le => char _ hj (le.trans (deg _)))
    exact mem_biUnion.mpr ⟨i,mem_range.mpr (hi.trans_le (deg _)),mem_filter.mpr ⟨hp,r⟩⟩
  obtain ⟨f,hf,eq⟩ := stage q h d 0
  have zero (z : F) : f (C z) = headEq q d z := by simpa using eq z
  refine (Nat.mul_le_mul_right _ size).trans ?_
  rw [sum_mul]
  have each (i : ℕ) : (part i).card * (A-D) ≤ (n-D)*cost D (Z+J) := by
    have good (p) (hp : p ∈ part i) := info p (mem_filter.mp hp).1
    obtain ⟨r,hr,er⟩ := stage q h d i
    have pieces : cover (part i) (cost D (Z+J)) (curve xs y w D (D+1)) := by
      apply stage_cover xs y w _ (by omega) hj hd fact hr
      · intro p hp
        refine ⟨(good p hp).1,?_⟩
        simp only [val,sep,er]
        exact (mem_filter.mp hp).2
      intro v sub
      apply thin_of_off xs y w v hf
      · intro p hp
        rw [val,zero]
        exact root p (mem_filter.mp (sub hp)).1
      intro p hp a lo many sol
      apply off p (mem_filter.mp (sub hp)).1 a lo many
      simpa only [val,zero] using sol
    have b := curve_cover_bound xs y w distinct (part i) (fun p hp => (good p hp).1)
      (frequency xs y w _ good) (Nat.lt_succ_self _) ha hn pieces
    rwa [show A-(D+1)+1 = A-D by omega,show n-(D+1)+1 = n-D by omega] at b
  simpa only [sum_const,card_range,smul_eq_mul] using
    (sum_le_sum (s := range J) (fun i _ => each i))

def budget (n D A J Z : ℕ) :=
  (Z + (n-(D+1)+1)*J)*(A-D) + J*((n-D)*cost D (Z+J))

variable [Fintype F]

/-- Reserve one extra challenge per solution graph, for instance
where the folded claim holds despite a false claim on the slope. -/
def refined (xs f g : Fin n → F) (D : ℕ) (extra : Graph F → Finset F) (p : Point F) :=
  ∃ u v : F[X], u.natDegree ≤ D ∧ v.natDegree ≤ D ∧ p.2 = u + C p.1 * v ∧
    matchesAt xs (f + p.1 • g) p.2 = matchesAt xs f u ∩ matchesAt xs g v ∧
    p.1 ∉ extra (u,v)

theorem ordinary_extra (extra : Graph F → Finset F) (one : ∀ r, (extra r).card ≤ 1)
    (xs y w : Fin n → F) (distinct : Function.Injective xs)
    (hd : 0 < D) (ha : D < A) (hn : A ≤ n) (hj : 0 < J)
    (fact : ∀ l ≤ D, (l.factorial : F) ≠ 0)
    (char : ∀ i : ℕ, 0 < i → i ≤ J → (i : F) ≠ 0)
    (q : VectorP F D A m B J) (h : ∀ j, Weight j.1.val Z (q j)) (d : ℕ)
    (deg : ∀ z, (headEq q d z).natDegree ≤ J)
    (bad : Finset F) (sz : bad.card ≤ Z) (nz : ∀ z ∉ bad, headEq q d z ≠ 0)
    (size : Z + (J+1)^2 < Fintype.card F) :
    ∃ exc : Finset F, exc.card * (A-D) ≤ budget n D A J Z ∧
      ∀ p : Point F, close xs y w D A p → p.1 ∉ exc → (headEq q d p.1).eval p.2 = 0 →
        refined xs y w D extra p := by
  obtain ⟨pts,rs,info,good,all⟩ := WhirFiber.partition xs y w D A (D+1)
    (fun p => p.1 ∉ bad ∧ (headEq q d p.1).eval p.2 = 0)
    (fun r => ∀ z, (headEq q d z).eval (atZ r z) = 0)
  have graphs := ordinary_graph_count (headEq q d) bad J (by omega) nz deg rs
    (fun r hr => ((info r).mp hr).2.2)
  have off := count_off xs y w distinct hd ha hn hj fact char q h d deg pts
    (fun p hp => (good p hp).1) (fun p hp => nz _ (good p hp).2.1.1)
    (fun p hp => (good p hp).2.1.2) (fun p hp => (good p hp).2.2)
  refine ⟨bad ∪ rs.biUnion (fun r => errors xs y w r ∪ extra r) ∪ pts.image Prod.fst,?_,?_⟩
  · have bound : (rs.biUnion (fun r => errors xs y w r ∪ extra r)).card ≤ (n-(D+1)+1)*J := by
      refine card_biUnion_le.trans ((sum_le_sum fun r hr =>
        (card_union_le _ _).trans (Nat.add_le_add (errors_count xs y w r ((info r).mp hr).2.1) (one r))).trans ?_)
      rw [sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ graphs
    have b := (card_union_le bad _).trans (Nat.add_le_add sz bound)
    have full := (card_union_le _ (pts.image Prod.fst)).trans (Nat.add_le_add b card_image_le)
    refine (Nat.mul_le_mul_right _ full).trans ?_
    rw [add_mul]
    exact Nat.add_le_add_left off _
  intro p hp out root
  simp only [mem_union,not_or] at out
  rcases all p hp ⟨out.1.1,root⟩ with h|⟨r,hr,e⟩
  · exact (out.2 (mem_image_of_mem _ h)).elim
  have no : p.1 ∉ errors xs y w r := fun hit => out.1.2 (mem_biUnion.mpr ⟨r,hr,mem_union_left _ hit⟩)
  have lo := ((info r).mp hr).1
  refine ⟨r.1,r.2,lo.1,lo.2,e,?_,fun hit => out.1.2 (mem_biUnion.mpr ⟨r,hr,mem_union_right _ hit⟩)⟩
  rw [show p.2 = _ from e]
  exact exact_graph xs y w r p.1 no

theorem ordinary (xs y w : Fin n → F) (distinct : Function.Injective xs)
    (hd : 0 < D) (ha : D < A) (hn : A ≤ n) (hj : 0 < J)
    (fact : ∀ l ≤ D, (l.factorial : F) ≠ 0)
    (char : ∀ i : ℕ, 0 < i → i ≤ J → (i : F) ≠ 0)
    (q : VectorP F D A m B J) (h : ∀ j, Weight j.1.val Z (q j)) (d : ℕ)
    (deg : ∀ z, (headEq q d z).natDegree ≤ J)
    (bad : Finset F) (sz : bad.card ≤ Z) (nz : ∀ z ∉ bad, headEq q d z ≠ 0)
    (size : Z + (J+1)^2 < Fintype.card F) :
    ∃ exc : Finset F, exc.card * (A-D) ≤ budget n D A J Z ∧
      ∀ p : Point F, close xs y w D A p → p.1 ∉ exc → (headEq q d p.1).eval p.2 = 0 →
        explained xs y w D p := by
  obtain ⟨exc,b,ok⟩ := ordinary_extra (fun _ => ∅) (by simp) xs y w distinct hd ha hn hj
    fact char q h d deg bad sz nz size
  refine ⟨exc,b,fun p hp out root => ?_⟩
  obtain ⟨a,v,da,dv,e,m,_⟩ := ok p hp out root
  exact ⟨a,v,da,dv,e,m⟩

open WhirClassicalRounds
open WhirGoldFour (K)
open NativeFields (goldilocksModulus)

variable {k : ℕ} {agr : ℚ}

/-- Counts of ordinary exceptions, regular points outside graphs,
and accidental agreements on the graphs, rounded down separately. -/
def allowance (n D A J Z B d : ℕ) :=
  let L := threshold D A
  budget n D A J Z / (A-D) +
    ((n-L+1)*(n-D)*(WhirJointGeometry.total D J B Z d)) / ((A-D)*(A-L+1)) +
    ((n-D)*(degrees D J Z B B).1 / (L-D)) * (n-L+1)

def fits (c : Certificate n k agr) : Bool :=
  decide (c.J < goldilocksModulus) &&
    (List.range (c.B+1)).all fun d =>
      decide (allowance n (k-1) c.A c.J c.Z c.B d < n^2*2^32)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 2000000 in
theorem sizes :
    (∀ i, fits (main13 i) = true) ∧ (∀ i, fits (main14 i) = true) ∧
    (∀ i, fits (key13 i) = true) ∧ (∀ i, fits (key14 i) = true) ∧
    (∀ i, fits (aux14 i) = true) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals intro i; fin_cases i <;> decide +kernel

/-- The line estimate needs the Goldilocks characteristic and enough
    field elements for the exceptional sets. A larger extension works
    with the very same certificates. -/
theorem gold_extra_of_card [CharP F goldilocksModulus]
    (card : WhirParameters.goldExt4Size ≤ Fintype.card F)
    (extra : Graph F → Finset F) (one : ∀ r, (extra r).card ≤ 1)
    (c : Certificate n k agr) (xs : Fin n → F) (distinct : Function.Injective xs)
    (small : WhirTaylor.small c) (size : WhirIncidence.fits c) (large : WhirFiber.large c)
    (check : fits c = true) (f g : Fin n → F) :
    ∃ exc : Finset F, exc.card < n^2*2^32 ∧ ∀ z ∉ exc, ∀ p : F[X], p.natDegree ≤ k-1 →
      c.A ≤ (matchesAt xs (f + z • g) p).card → refined xs f g (k-1) extra (z,p) := by
  let y : Fin n → F[X] := fun i => C (f i) + X * C (g i)
  have deg (i : Fin n) : (y i).natDegree ≤ 1 := by unfold y; compute_degree!
  obtain ⟨q,hq,vanish⟩ := line_interpolant c.valid c.degree c.positive xs y distinct deg
  have nz (z) : Coeff q z ≠ 0 := (vanish z).1
  obtain ⟨d,hd,bad,sz,top,nzHead⟩ := peak q hq nz
  have h := (numeric c).1
  have hk := c.degree
  have hj := h.2.2.1
  have ha : k-1 < c.A := by omega
  let L := threshold (k-1) c.A
  have hl : k-1 < L := by have : k ≤ L := h.2.2.2.2.1; omega
  have la : L ≤ c.A := h.2.2.2.2.2
  simp only [fits,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at check
  have char (i : ℕ) (hi : 0 < i) (le : i ≤ c.J) : (i : F) ≠ 0 := by
    intro zero
    exact Nat.not_dvd_of_pos_of_lt hi (le.trans_lt check.1)
      ((CharP.cast_eq_zero_iff F goldilocksModulus i).mp zero)
  have hdeg (z) : (headEq q d z).natDegree ≤ c.J :=
    ((WhirCounting.bounds (Coeff q z) (nz z)).2.2 d).trans (Nat.sub_le _ _)
  obtain ⟨pre,bp,ord⟩ := ordinary_extra extra one xs f g distinct (by omega) ha h.2.1 hj
    (fun i li => WhirTaylor.factorial _ (li.trans_lt small)) char q hq d hdeg bad sz nzHead
    (lt_of_lt_of_le size card)
  obtain ⟨pts,rs,info,good,all⟩ := WhirFiber.partition xs f g (k-1) c.A L
    (fun p => ∃ i < d, WhirCounting.Regular (WhirCounting.jet (Coeff q p.1)) i p.2)
    (fun r => ∃ i < d, WhirFiber.branch q i r)
  have off := WhirJointGeometry.joint xs f g distinct q hq h.2.2.2.1 (by omega)
    (fun i li => WhirTaylor.factorial _ (li.trans_lt small)) hd hl la h.2.1 pts good
  have count := WhirFiber.graphs_count c xs f g distinct (WhirTaylor.gold_geometry c small)
    (lt_of_lt_of_le large.1 card) q hq nz hd h.2.2.2.2.1 (la.trans h.2.1) rs
    (fun r hr => (info r).mp hr)
  refine ⟨pre ∪ pts.image Prod.fst ∪ rs.biUnion (fun r => errors xs f g r ∪ extra r),?_,?_⟩
  · refine lt_of_le_of_lt ?_ (check.2 d (Nat.lt_succ_of_le hd))
    have err : (rs.biUnion (fun r => errors xs f g r ∪ extra r)).card ≤ rs.card*(n-L+1) := by
      refine card_biUnion_le.trans ?_
      simpa only [sum_const,smul_eq_mul] using
        sum_le_sum (s := rs) (fun r hr => (card_union_le _ _).trans (Nat.add_le_add (errors_count xs f g r ((info r).mp hr).2.1) (one r)))
    rw [mul_assoc] at off
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add ((Nat.le_div_iff_mul_le (by omega)).mpr bp)
        ((Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mpr off)))
      (err.trans (Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (by omega)).mpr count))))
  intro z ok p dp many
  simp only [mem_biUnion,mem_union,not_or] at ok
  have solution := (vanish z).2 p (by omega) (matchesAt xs (f + z • g) p) many (by
    intro i hi
    rw [(mem_filter.mp hi).2]
    simp only [y,eval_add,eval_mul,eval_X,eval_C,Pi.add_apply,Pi.smul_apply,smul_eq_mul])
  have cp : close xs f g (k-1) c.A (z,p) := ⟨dp,many⟩
  rcases WhirIncidence.split q z p (top z)
      (fun i hi le => char i hi (le.trans (hd.trans h.2.2.2.1))) solution with tail|reg
  · exact ord _ cp ok.1.1 tail
  rcases all _ cp reg with mem|⟨r,hr,eq⟩
  · exact (ok.1.2 (mem_image_of_mem _ mem)).elim
  have lo := ((info r).mp hr).1
  refine ⟨r.1,r.2,lo.1,lo.2,eq,?_,fun hit => ok.2 ⟨r,hr,Or.inr hit⟩⟩
  dsimp only
  rw [show p = _ from eq]
  exact exact_graph xs f g r z (fun hit => ok.2 ⟨r,hr,Or.inl hit⟩)

theorem gold_line_of_card [CharP F goldilocksModulus]
    (card : WhirParameters.goldExt4Size ≤ Fintype.card F)
    (c : Certificate n k agr) (xs : Fin n → F) (distinct : Function.Injective xs)
    (small : WhirTaylor.small c) (size : WhirIncidence.fits c) (large : WhirFiber.large c)
    (check : fits c = true) :
    Line (code xs (k-1) c.A) (n^2*2^32-1) := by
  apply line_of_full
  intro f g
  obtain ⟨exc,b,ok⟩ := gold_extra_of_card card (fun _ => ∅) (by simp) c xs distinct
    small size large check f g
  refine ⟨exc,by omega,fun z hz p dp many => ?_⟩
  obtain ⟨a,v,da,dv,e,m,_⟩ := ok z hz p dp many
  exact ⟨a,v,da,dv,e,m⟩

theorem gold_extra (extra : Graph K → Finset K) (one : ∀ r, (extra r).card ≤ 1)
    (c : Certificate n k agr) (xs : Fin n → K) (distinct : Function.Injective xs)
    (small : WhirTaylor.small c) (size : WhirIncidence.fits c) (large : WhirFiber.large c)
    (check : fits c = true) (f g : Fin n → K) :
    ∃ exc : Finset K, exc.card < n^2*2^32 ∧ ∀ z ∉ exc, ∀ p : K[X], p.natDegree ≤ k-1 →
      c.A ≤ (matchesAt xs (f + z • g) p).card → refined xs f g (k-1) extra (z,p) :=
  gold_extra_of_card WhirGoldFour.card.ge extra one c xs distinct small size large check f g

theorem gold_full (c : Certificate n k agr) (xs : Fin n → K) (distinct : Function.Injective xs)
    (small : WhirTaylor.small c) (size : WhirIncidence.fits c) (large : WhirFiber.large c)
    (check : fits c = true) (f g : Fin n → K) :
    ∃ exc : Finset K, exc.card < n^2*2^32 ∧ ∀ z ∉ exc, Full xs (k-1) c.A f g z := by
  obtain ⟨exc,b,ok⟩ := gold_extra (fun _ => ∅) (by simp) c xs distinct small size large check f g
  refine ⟨exc,b,fun z hz p dp many => ?_⟩
  obtain ⟨a,v,da,dv,e,m,_⟩ := ok z hz p dp many
  exact ⟨a,v,da,dv,e,m⟩

theorem gold_line (c : Certificate n k agr) (xs : Fin n → K) (distinct : Function.Injective xs)
    (small : WhirTaylor.small c) (size : WhirIncidence.fits c) (large : WhirFiber.large c)
    (check : fits c = true) :
    Line (code xs (k-1) c.A) (n^2*2^32-1) := by
  apply line_of_full
  intro f g
  obtain ⟨exc,b,ok⟩ := gold_full c xs distinct small size large check f g
  exact ⟨exc,by omega,ok⟩


def Checked (c : Certificate n k agr) :=
  WhirTaylor.small c ∧ WhirIncidence.fits c ∧ WhirFiber.large c ∧ fits c = true

theorem all_checked :
    (∀ i, Checked (main13 i)) ∧ (∀ i, Checked (main14 i)) ∧
    (∀ i, Checked (key13 i)) ∧ (∀ i, Checked (key14 i)) ∧
    (∀ i, Checked (aux14 i)) := by
  obtain ⟨a,b,c,d,e⟩ := WhirTaylor.sizes
  obtain ⟨f,g,h,i,j⟩ := WhirIncidence.sizes
  obtain ⟨l,m,o,p,q⟩ := WhirFiber.sizes
  obtain ⟨r,s,t,u,v⟩ := sizes
  exact ⟨fun x => ⟨a x,f x,l x,r x⟩,fun x => ⟨b x,g x,m x,s x⟩,
    fun x => ⟨c x,h x,o x,t x⟩,fun x => ⟨d x,i x,p x,u x⟩,fun x => ⟨e x,j x,q x,v x⟩⟩

open WhirParameters LiftWhirAndGkr
variable {R : Type} [Fintype R]

theorem affine {a β : ℕ} (bits : a + β ≤ 20)
    (c : Certificate (2^(a+β)) k agr) (xs : Fin (2^(a+β)) → K)
    (distinct : Function.Injective xs) (ok : Checked c)
    (offset : Fin (2^(a+β)) → K) (rows : R → Fin (2^(a+β)) → K) :
    ∃ exc : Finset (R → K),
      (exc.card : ℚ) / Fintype.card (R → K) ≤ errBeyondJohnson a β goldExt4Size ∧
      ∀ t ∉ exc, ∀ p : K[X], p.natDegree < k → c.A ≤ (matchesAt xs (offset + mix rows t) p).card →
        ∃ b : K[X], ∃ u : R → K[X], b.natDegree < k ∧ (∀ j, (u j).natDegree < k) ∧
          p = b + mix u t ∧
          ∀ i, i ∈ matchesAt xs (offset + mix rows t) p ↔
            b.eval (xs i) = offset i ∧ ∀ j, (u j).eval (xs i) = rows j i :=
  gold_affine_full_of_line bits c xs distinct
    (gold_line c xs distinct ok.1 ok.2.1 ok.2.2.1 ok.2.2.2) offset rows

theorem folds {a β : ℕ}
    (c : Certificate (2^(a+β)) k agr) (xs : Fin (2^(a+β)) → K)
    (distinct : Function.Injective xs) (ok : Checked c)
    (h : ℕ) (f : Cube h → Fin (2^(a+β)) → K) :
    ∃ exc : Finset (Fin h → K),
      (exc.card : ℚ) / Fintype.card (Fin h → K) ≤ h * errBeyondJohnson a β goldExt4Size ∧
      ∀ t ∉ exc, ∀ p : K[X], p.natDegree < k → c.A ≤ (matchesAt xs (tensor h f t) p).card →
        ∃ u : Cube h → K[X], (∀ j, (u j).natDegree < k) ∧ p = tensor h u t ∧
          ∀ i, i ∈ matchesAt xs (tensor h f t) p ↔ ∀ j, (u j).eval (xs i) = f j i :=
  gold_tensor_full_of_line c xs distinct
    (gold_line c xs distinct ok.1 ok.2.1 ok.2.2.1 ok.2.2.2) h f

end
end FormalProof4FHE.HasteBoots.WhirOrdinary
