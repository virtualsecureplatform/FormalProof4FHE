module
public import FormalProof4FHE.HasteBoots.WhirEtaAgreement
public import FormalProof4FHE.HasteBoots.WhirEtaInterpolation

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirEtaGeometry
open WhirEtaAgreement WhirIncidence WhirLine WhirInterpolation
open WhirAuxLinear (poly degree evaluate)
open Finset hiding val
open scoped Classical
noncomputable section

section
open WhirSpace MvPolynomial
variable {F K : Type} [Field F] [Field K] {n δ : ℕ} {xs : Fin n → K} {y : Rows K n δ}
  {x : Point K → Fin 3 → F} {s : Finset (Point K)} {c : Box} {p q : Poly F}

def Tests (xs : Fin n → K) (y : Rows K n δ) (x : Point K → Fin 3 → F) (s : Finset (Point K)) (c : Box) :=
  ∀ j, ∃ r : Poly F, deg r ≤ c ∧ ∀ i ∈ s, hit xs y i j ↔ eval (x i) r = 0

theorem is_curve (test : Tests xs y x s c)
    {t : Finset (Point K)} (sub : t ⊆ s) {w : ℕ}
    (sects : Sections x p q c t w) : cut (hit xs y) t w := by
  obtain ⟨P,_,lies,bd⟩ := sects
  intro j hj
  obtain ⟨r,dr,eq⟩ := test j
  refine bd _ (filter_subset _ _) ⟨r,dr,?_,fun i hi =>
    (eq i (sub (mem_filter.mp hi).1)).mp (mem_filter.mp hi).2⟩
  intro inside
  exact hj (mem_filter.mpr ⟨mem_univ _,fun i hi =>
    (eq i (sub hi)).mpr (RingHom.mem_ker.mp (lies i hi inside))⟩)

theorem prime_surface (inj : Set.InjOn x s) (hp : Prime p)
    (zero : ∀ i ∈ s, eval (x i) p = 0) (test : Tests xs y x s c)
    (pos : ∀ k, 0 < c k) :
    sheet xs y s (mix (deg p) c c) := by
  intro j hj
  obtain ⟨r,dr,eq⟩ := test j
  have proper : ¬ p ∣ r := by
    rintro ⟨u,rfl⟩
    apply hj
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => (eq i hi).mpr (by simp [zero i hi])⟩
  let t := slice s (hit xs y) j
  have sub : t ⊆ s := filter_subset _ _
  obtain ⟨m,parts,w,ok,all,cost⟩ := components x t (inj.mono sub) hp proper
    (fun i hi => ⟨zero i (sub hi),(eq i (sub hi)).mp (mem_filter.mp hi).2⟩) pos
  exact ⟨m,parts,w,fun i => ⟨(ok i).1,(ok i).2.1,
    is_curve test ((ok i).1.trans sub) (ok i).2.2⟩,all,
    cost.trans (mix_mono le_rfl dr le_rfl)⟩

theorem surface_cover (inj : Set.InjOn x s) (nz : p ≠ 0)
    (zero : ∀ i ∈ s, eval (x i) p = 0) (test : Tests xs y x s c)
    (pos : ∀ k, 0 < c k) :
    cover s (mix (deg p) c c) (sheet xs y) := by
  induction p using UniqueFactorizationMonoid.induction_on_prime generalizing s with
  | h₁ => exact (nz rfl).elim
  | h₂ p unit =>
    exact ⟨0,Fin.elim0,Fin.elim0,fun j => Fin.elim0 j,
      fun i hi => ((unit.map (eval (x i))).ne_zero (zero i hi)).elim,by simp⟩
  | h₃ a p na hp ih =>
    let t := s.filter fun i => eval (x i) p = 0
    let u := s.filter fun i => eval (x i) a = 0
    have parts : s = t ∪ u := by
      ext i
      simp only [t,u,mem_filter,mem_union]
      have z := zero i
      rw [map_mul,mul_eq_zero] at z
      tauto
    have tests (v : Finset (Point K)) (h : v ⊆ s) : Tests xs y x v c := by
      intro j
      obtain ⟨r,dr,eq⟩ := test j
      exact ⟨r,dr,fun i hi => eq i (h hi)⟩
    have st : t ⊆ s := filter_subset _ _
    have su : u ⊆ s := filter_subset _ _
    have first := prime_surface (inj.mono st) hp (fun _ hi => (mem_filter.mp hi).2)
      (tests _ st) pos
    have rest := ih (inj.mono su) na (fun _ hi => (mem_filter.mp hi).2)
      (tests _ su)
    rw [deg_mul hp.ne_zero na,mix_add]
    refine WhirPlane.prepend ?_ (mix_pos hp pos) first rest
    rw [parts]
    ext i
    simp only [mem_union]

end

open Polynomial
variable {F : Type} [Field F] {n A D J B m Z δ : ℕ}
section
open WhirJointGeometry WhirSpace
open WhirCounting (jet Regular)
open WhirTaylor (tau weight taylor_sum)
variable {a b : ℕ} {f : Form F}

theorem test (hf : Expr Z a b f) (ha : 0 < a) (hb : 0 < b)
    (fact : ∀ l ≤ D, (l.factorial : F) ≠ 0) (x : F) (y : F[X]) (dy : y.natDegree ≤ δ) :
    ∃ r, Expr (δ+tau D*Z) (1+tau D*(a-1)) (tau D*(b-1)+D) r ∧
      ∀ z : F, ∀ p : F[X], p.natDegree ≤ D → val f z p = 0 → val (sep f) z p ≠ 0 →
        (p.eval x = y.eval z ↔ val r z p = 0) := by
  choose! r hr er using (fun l (hl : l ≤ D) => padded hf ha hb l hl)
  let terms : ℕ → Form F := fun l => (fun _ _ => C (weight x l)) * r l
  have total : Expr (tau D*Z) (1+tau D*(a-1)) (tau D*(b-1)+D) (∑ l ∈ range (D+1), terms l) := by
    apply Expr.sum
    intro l hl
    exact ((Expr.const (weight x l)).mul (hr l (Nat.le_of_lt_succ
      (mem_range.mp hl)))).raise (by omega) (by omega) (by omega)
  let line : Form F := fun z _ => C (C (y.eval z))
  have last := (coeff_expr y dy).mul (hf.partial.1.pow (tau D))
  refine ⟨_,(total.raise (Nat.le_add_left _ δ) le_rfl le_rfl).sub (last.raise (by omega) (by omega) (by omega)),fun z p hp root reg => ?_⟩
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
  rw [val_sub,eq,val_mul,show val line z p = C (y.eval z) by simp [val,line],val_pow,← sub_mul,mul_eq_zero,
    or_iff_left (pow_ne_zero _ reg),sub_eq_zero]
  exact C_injective.eq_iff.symm


def bounds (δ D J B Z i : ℕ) : Box :=
  ![δ+tau D*Z,1+tau D*(J-i-1),tau D*(B-i-1)+D]

def cost (δ D J B Z i : ℕ) :=
  let t := δ+(2*D-3)*Z
  let u := 1+(2*D-3)*(J-i-1)
  let v := (2*D-3)*(B-i-1)+D
  Z*(u*v+v*u)+(J-i)*(t*v+v*t)+(B-i)*(t*u+u*t)

theorem stage_cover (positive : 0 < δ) (xs : Fin n → F) (y : Rows F n δ)
    (q : VectorP F D A m B J) (weight : ∀ j, Weight j.1.val Z (q j))
    (bj : B ≤ J) (hd : 0 < D) (fact : ∀ l ≤ D, (l.factorial : F) ≠ 0)
    (i : ℕ) (hi : i < B) (s : Finset (Point F))
    (info : ∀ p ∈ s, p.2.natDegree ≤ D ∧ Regular (jet (Coeff q p.1)) i p.2)
    : cover s (cost δ D J B Z i) (sheet xs y) := by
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
  have tests : Tests xs y (coords φ) s (bounds δ D J B Z i) := by
    intro j
    obtain ⟨r,hr,er⟩ := test h (by omega) (by omega) fact (xs j) (poly (fun l => y l j)) (degree _)
    obtain ⟨v,hv,ev⟩ := hr.coordinates φ
    refine ⟨v,hv,fun p hp => ?_⟩
    unfold WhirJointGeometry.coords
    rw [ev,← map_zero φ,inj.eq_iff]
    simpa only [hit,batch,WhirAuxLinear.evaluate,val] using er _ _ (info p hp).1 (reg p hp).1 (reg p hp).2
  have pos (j) : 0 < bounds δ D J B Z i j := by
    fin_cases j <;> simp [bounds] <;> omega
  obtain ⟨m,v,b,ok,all,sz⟩ := surface_cover one nz vanish tests pos
  exact ⟨m,v,b,ok,all,sz.trans (mix_mono hQ le_rfl le_rfl)⟩


end

section
open WhirOrdinary WhirPlane
open WhirTaylor (Form Expr sep weight taylor_sum)
variable {t u a b : ℕ} {f : Form F}

theorem ordinary_test (positive : 0 < δ) (hf : Expr a b f) (ha : 0 < a) (hb : 0 < b)
    (fact : ∀ l ≤ D, (l.factorial : F) ≠ 0) (x : F) (y : F[X]) (dy : y.natDegree ≤ δ) :
    ∃ r, Expr (δ+tau D*(a-1)) (1+tau D*(b-1)) r ∧
      ∀ z : F, ∀ p : F[X], p.natDegree ≤ D → val f z p = 0 → val (sep f) z p ≠ 0 →
        (p.eval x = y.eval z ↔ val r z p = 0) := by
  choose! r hr er using (fun l (hl : l ≤ D) => padded hf ha hb l hl)
  let terms : ℕ → Form F := fun l => (fun _ => C (weight x l)) * r l
  have total : Expr (1+tau D*(a-1)) (1+tau D*(b-1)) (∑ l ∈ range (D+1), terms l) := by
    apply Expr.sum
    intro l hl
    exact ((Expr.const (weight x l)).mul (hr l (Nat.le_of_lt_succ
      (mem_range.mp hl)))).raise (by omega) (by omega)
  let line : Form F := fun z => C (y.eval₂ C z)
  have last := (challenge y dy).mul (hf.partial.1.pow (tau D))
  refine ⟨_,(total.raise (by omega) le_rfl).sub (last.raise (by omega) (by omega)),fun z p hp root reg => ?_⟩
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
  rw [val_sub,eq,val_mul,show val line z p = C (y.eval z) by simp [val,line,eval₂_at_apply],val_pow,← sub_mul,mul_eq_zero,
    or_iff_left (pow_ne_zero _ reg),sub_eq_zero]
  exact C_injective.eq_iff.symm

def ordinaryCost (δ D t : ℕ) := t * (δ+tau D*(t-1))

theorem ordinary_cover (positive : 0 < δ) (xs : Fin n → F) (y : Rows F n δ) (s : Finset (Point F))
    (ht : 0 < t) (hu : 0 < u)
    (fact : ∀ l ≤ D, (l.factorial : F) ≠ 0) (h : Expr t u f)
    (good : ∀ p ∈ s, p.2.natDegree ≤ D ∧ val f p.1 p.2 = 0 ∧ val (sep f) p.1 p.2 ≠ 0)
    : cover s (ordinaryCost δ D t) (cut (hit xs y)) := by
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
  let M := δ+tau D*(t-1)
  have tests (j : Fin n) : ∃ r : Plane E, r ∈ space E true M M ∧
      ∀ p ∈ s, hit xs y p j ↔ MvPolynomial.eval (coords p) r = 0 := by
    obtain ⟨r,hr,er⟩ := ordinary_test positive h ht hu fact (xs j) (poly (fun l => y l j)) (degree _)
    obtain ⟨v,hv,ev⟩ := hr.coordinates φ
    have bound := (mem_space.mp hv).1
    refine ⟨v,mem_space.mpr ⟨bound,(compatible true v rfl).trans bound⟩,fun p hp => ?_⟩
    obtain ⟨dp,root,reg⟩ := good p hp
    unfold coords
    rw [ev,← map_zero φ,inj.eq_iff]
    simpa only [hit,batch,WhirAuxLinear.evaluate,val] using er _ _ dp root reg
  have pos : 0 < M := by unfold M; omega
  obtain ⟨m,v,b,ok,all,size⟩ := cover_aux coords (hit xs y) true pos pos
    (fun _ => le_rfl) q nz s one vanish tests
  refine ⟨m,v,b,?_,all,?_⟩
  · intro i
    obtain ⟨sub,bp,prop,_⟩ := ok i
    refine ⟨sub,bp,?_⟩
    intro j out
    exact (prop j).resolve_left (fun hit => out (mem_filter.mpr ⟨mem_univ _,hit⟩))
  simp only [mixed,ite_true,Nat.sub_self,mul_zero,add_zero] at size
  exact size.trans (Nat.mul_le_mul_right _ (mem_space.mp hq).1)


end

end
end FormalProof4FHE.HasteBoots.WhirEtaGeometry
