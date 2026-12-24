module
public import FormalProof4FHE.HasteBoots.WhirFiber
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPlane
open MvPolynomial Finset Module
open scoped Classical
noncomputable section

variable {F : Type} [Field F]
abbrev Plane (F : Type) [Field F] := MvPolynomial (Fin 2) F

def width (e : Bool) (p : Plane F) := if e then p.totalDegree else degreeOf 0 p
def shape (e : Bool) (t u : ℕ) : Set (Fin 2 →₀ ℕ) :=
  {m | m 0 + (if e then m 1 else 0) ≤ t ∧ m 1 ≤ u}
abbrev space (F : Type) [Field F] (e : Bool) (t u : ℕ) :=
  restrictSupport F (shape e t u)

theorem mem_space {e : Bool} {t u : ℕ} {p : Plane F} :
    p ∈ space F e t u ↔ width e p ≤ t ∧ degreeOf 1 p ≤ u := by
  have eq (m : Fin 2 →₀ ℕ) : (m.sum fun _ i => i) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
  cases e <;> simp only [space,mem_restrictSupport_iff,Set.subset_def,shape,Set.mem_ofPred_eq,
    mem_coe,width,Bool.false_eq_true,ite_false,ite_true,add_zero,degreeOf_le_iff,
    totalDegree,Finset.sup_le_iff,eq,forall_and]

def indices (e : Bool) (t u : ℕ) :=
  Σ i : Fin (u+1), Fin (t-(if e then i.val else 0)+1)

def coords (e : Bool) (t u : ℕ) (h : e = true → u ≤ t) :
    shape e t u ≃ indices e t u where
  toFun m := ⟨⟨m.val 1,Nat.lt_succ_of_le m.property.2⟩,
    ⟨m.val 0,Nat.lt_succ_of_le (Nat.le_sub_of_add_le m.property.1)⟩⟩
  invFun i := ⟨Finsupp.equivFunOnFinite.symm ![i.2.val,i.1.val],by
    have := i.1.isLt
    have := i.2.isLt
    simp [shape]
    cases e <;> simp at * <;> omega⟩
  left_inv m := by
    apply Subtype.ext
    ext j
    fin_cases j <;> simp
  right_inv i := by
    rcases i with ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    rfl


instance (e : Bool) (t u : ℕ) : Module.Finite F (space F e t u) := by
  have h : (shape e t u).Finite := by
    let _ : Fintype (indices e (t+u) u) := by unfold indices; infer_instance
    let _ := Fintype.ofEquiv _ (coords e (t+u) u (by omega)).symm
    exact (Set.toFinite (shape e (t+u) u)).subset (fun _ hx => ⟨hx.1.trans (by omega),hx.2⟩)
  let _ := h.fintype
  exact Module.Finite.of_basis (basisRestrictSupport F _)

theorem dimension (F : Type) [Field F] (e : Bool) (t u : ℕ) (h : e = true → u ≤ t) :
    finrank F (space F e t u) * 2 + (if e then (u+1)*u else 0) =
      (u+1)*(t+1)*2 := by
  let _ : Fintype (indices e t u) := by unfold indices; infer_instance
  let _ := Fintype.ofEquiv _ (coords e t u h).symm
  rw [finrank_eq_card_basis (basisRestrictSupport F (shape e t u)),
    Fintype.card_congr (coords e t u h)]
  unfold indices
  simp only [Fintype.card_sigma,Fintype.card_fin]
  cases e
  · simp
  simp only [ite_true]
  have sum : (∑ i : Fin (u+1), (t-i.val+1)) + ∑ i : Fin (u+1), i.val = (u+1)*(t+1) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i : Fin (u+1), (t+1) := sum_congr rfl fun i _ => by have := h rfl; omega
      _ = _ := by simp
  have val : (∑ i : Fin (u+1), i.val)*2 = (u+1)*u := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i),sum_range_id_mul_two,Nat.add_sub_cancel]
  omega

theorem width_mul (e : Bool) {p q : Plane F} (hp : p ≠ 0) (hq : q ≠ 0) :
    width e (p*q) = width e p + width e q := by
  cases e <;> simp [width,totalDegree_mul_of_isDomain hp hq,degreeOf_mul_eq hp hq]



theorem width_le (e : Bool) (p : Plane F) : width e p ≤ p.totalDegree := by
  cases e
  · exact degreeOf_le_totalDegree p 0
  exact le_rfl

variable {I : Type} [Fintype I]

def sample (x : I → Fin 2 → F) (e : Bool) (t u : ℕ) :
    space F e t u →ₗ[F] (I → F) :=
  LinearMap.pi fun i => (aeval (x i)).toLinearMap.comp (space F e t u).subtype

theorem indicator (x : I → Fin 2 → F) (inj : Function.Injective x) (i : I) :
    ∃ p : Plane F, ∀ j, eval (x j) p = if j = i then 1 else 0 := by
  have diff (j : I) (h : j ≠ i) : ∃ a, x i a ≠ x j a := by
    by_contra! eq
    exact h (inj (funext eq).symm)
  let a := fun j => if h : j ≠ i then (diff j h).choose else 0
  have ne (j) (h : j ≠ i) : x i (a j) ≠ x j (a j) := by
    simp only [a,dite_eq_left h]
    exact (diff j h).choose_spec
  refine ⟨∏ j ∈ univ.erase i, (X (a j) - C (x j (a j))) * C ((x i (a j) - x j (a j))⁻¹),?_⟩
  intro j
  rw [map_prod]
  split
  · subst j
    apply prod_eq_one
    intro k hk
    simp [sub_ne_zero.mpr (ne k (mem_erase.mp hk).1)]
  rename_i h
  exact prod_eq_zero (mem_erase.mpr ⟨h,mem_univ j⟩) (by simp)

theorem onto (x : I → Fin 2 → F) (inj : Function.Injective x) :
    ∃ N, ∀ e t u, N ≤ t → N ≤ u → Function.Surjective (sample x e t u) := by
  choose p hp using indicator x inj
  refine ⟨univ.sup (fun i => (p i).totalDegree),?_⟩
  intro e t u ht hu y
  have mem (i) : p i ∈ space F e t u := by
    have b := Finset.le_sup (f := fun j => (p j).totalDegree) (mem_univ i)
    exact mem_space.mpr ⟨(width_le _ _).trans (b.trans ht),
      (degreeOf_le_totalDegree _ _).trans (b.trans hu)⟩
  refine ⟨∑ i, y i • (⟨p i,mem i⟩ : space F e t u),?_⟩
  ext j
  simp [sample,aeval_eq_eval,hp]

theorem mul_mem {e : Bool} {t u : ℕ} (p : Plane F) {q : Plane F}
    (h : q ∈ space F e t u) :
    p*q ∈ space F e (t + width e p) (u + degreeOf 1 p) := by
  obtain ⟨a,b⟩ := mem_space.mp h
  have w : width e (p*q) ≤ width e p + width e q := by
    cases e
    · exact degreeOf_mul_le _ _ _
    exact totalDegree_mul _ _
  exact mem_space.mpr ⟨w.trans (by omega),(degreeOf_mul_le _ _ _).trans (by omega)⟩



abbrev shift (e : Bool) (t u : ℕ) (p : Plane F) :=
  space F e (t + width e p) (u + degreeOf 1 p)

def syzygy (e : Bool) (t u : ℕ) (p q : Plane F) :
    space F e t u →ₗ[F] (shift e t u q × shift e t u p) where
  toFun a := (⟨q*a.val,mul_mem q a.property⟩,⟨p*a.val,mul_mem p a.property⟩)
  map_add' _ _ := by ext1 <;> apply Subtype.ext <;> simp [mul_add]
  map_smul' _ _ := by ext1 <;> apply Subtype.ext <;> simp

def relation (e : Bool) (t u : ℕ) (p q : Plane F) :
    (shift e t u q × shift e t u p) →ₗ[F]
      space F e (t + width e q + width e p) (u + degreeOf 1 q + degreeOf 1 p) where
  toFun a := ⟨p*a.1.val-q*a.2.val,by
    apply Submodule.sub_mem _ (mul_mem p a.1.property)
    rw [add_right_comm t,add_right_comm u]
    exact mul_mem q a.2.property⟩
  map_add' _ _ := by apply Subtype.ext; simp [mul_add]; ring
  map_smul' _ _ := by apply Subtype.ext; simp [smul_sub]

theorem kernel (e : Bool) (t u : ℕ) {p q : Plane F} (hp : Prime p) (hq : ¬ p ∣ q) :
    LinearMap.ker (relation e t u p q) ≤ LinearMap.range (syzygy e t u p q) := by
  rintro ⟨a,b⟩ h
  have eq : p*a.val = q*b.val := sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp h))
  obtain ⟨r,hr⟩ := (hp.dvd_or_dvd (show p ∣ q*b.val by rw [← eq]; exact dvd_mul_right _ _)).resolve_left hq
  have mem : r ∈ space F e t u := by
    by_cases zero : r = 0
    · rw [zero]; exact Submodule.zero_mem _
    have hb := mem_space.mp b.property
    rw [hr,width_mul _ hp.ne_zero zero,degreeOf_mul_eq hp.ne_zero zero] at hb
    exact mem_space.mpr ⟨by omega,by omega⟩
  refine ⟨⟨r,mem⟩,Prod.ext (Subtype.ext ?_) (Subtype.ext hr.symm)⟩
  change q*r = a.val
  apply mul_left_cancel₀ hp.ne_zero
  rw [eq,hr,mul_left_comm]

omit [Fintype I] in
theorem positions (x : I → Fin 2 → F) (e : Bool) (t u : ℕ) {p q : Plane F}
    (zero : ∀ i, eval (x i) p = 0 ∧ eval (x i) q = 0) :
    LinearMap.range (relation e t u p q) ≤ LinearMap.ker
      (sample x e (t + width e q + width e p) (u + degreeOf 1 q + degreeOf 1 p)) := by
  rintro _ ⟨a,rfl⟩
  apply LinearMap.mem_ker.mpr
  ext i
  change aeval (x i) (p*a.1.val - q*a.2.val) = 0
  simp [aeval_eq_eval,(zero i).1,(zero i).2]

theorem rank_bound (x : I → Fin 2 → F) (e : Bool) (N : ℕ) {p q : Plane F}
    (hp : Prime p) (hq : ¬ p ∣ q)
    (zero : ∀ i, eval (x i) p = 0 ∧ eval (x i) q = 0)
    (surj : Function.Surjective (sample x e (N + width e q + width e p)
      (N + degreeOf 1 q + degreeOf 1 p))) :
    Fintype.card I + (finrank F (shift e N N q) + finrank F (shift e N N p)) ≤
      finrank F (space F e (N + width e q + width e p) (N + degreeOf 1 q + degreeOf 1 p)) +
      finrank F (space F e N N) := by
  have ker := Submodule.finrank_mono (kernel e N N hp hq)
  have image := Submodule.finrank_mono (positions x e N N zero)
  have a := LinearMap.finrank_range_add_finrank_ker (relation e N N p q)
  have b := LinearMap.finrank_range_add_finrank_ker (syzygy e N N p q)
  have c := LinearMap.finrank_range_add_finrank_ker
    (sample x e (N + width e q + width e p) (N + degreeOf 1 q + degreeOf 1 p))
  rw [LinearMap.range_eq_top.mpr surj] at c
  simp only [finrank_top,finrank_pi] at c
  rw [finrank_prod] at a
  omega


/-- The mixed area for two rectangles (false) or two triangles
truncated by a bound on the second exponent (true). -/
def mixed (e : Bool) (a r b c : ℕ) := a*c+r*(b - if e then c else 0)

theorem compatible (e : Bool) (p : Plane F) (h : e = true) :
    degreeOf 1 p ≤ width e p := by
  subst e
  exact degreeOf_le_totalDegree _ _

theorem difference (F : Type) [Field F] (e : Bool) (N a r b c : ℕ)
    (ha : e = true → r ≤ a) (hb : e = true → c ≤ b) :
    finrank F (space F e (N+b+a) (N+c+r)) + finrank F (space F e N N) =
    mixed e a r b c +
      (finrank F (space F e (N+b) (N+c)) + finrank F (space F e (N+a) (N+r))) := by
  have d0 := dimension F e N N (by simp)
  have d1 := dimension F e (N+a) (N+r) (fun h => Nat.add_le_add_left (ha h) N)
  have d2 := dimension F e (N+b) (N+c) (fun h => Nat.add_le_add_left (hb h) N)
  have d3 := dimension F e (N+b+a) (N+c+r)
    (fun h => Nat.add_le_add (Nat.add_le_add_left (hb h) N) (ha h))
  cases e <;> simp only [mixed,Bool.false_eq_true,ite_false,ite_true,Nat.sub_zero] at *
  · nlinarith only [d0,d1,d2,d3]
  nlinarith only [d0,d1,d2,d3,congrArg (fun i => r*i) (Nat.sub_add_cancel (hb trivial))]

theorem mixed_mono (e : Bool) {a r b c B C : ℕ} (ha : e = true → r ≤ a)
    (hb : b ≤ B) (hc : c ≤ C) (fit : e = true → C ≤ B) :
    mixed e a r b c ≤ mixed e a r B C := by
  cases e <;> simp only [mixed,Bool.false_eq_true,ite_false,ite_true,Nat.sub_zero] at *
  · gcongr
  have z := Nat.mul_le_mul_right (C-c) (ha trivial)
  nlinarith only [z,congrArg (fun i => r*i) (Nat.sub_add_cancel (fit trivial)),
    congrArg (fun i => r*i) (Nat.sub_add_cancel (hc.trans (fit trivial))),
    congrArg (fun i => r*i) (Nat.sub_add_cancel hc),
    congrArg (fun i => a*i) (Nat.sub_add_cancel hc),
    Nat.mul_le_mul_left r (Nat.sub_le_sub_right hb c)]

/-- An affine intersection bound over the original field. No assumption
on the characteristic, algebraic closure or transversality is needed. -/
theorem intersection (x : I → Fin 2 → F) (inj : Function.Injective x) (e : Bool)
    {p q : Plane F} (hp : Prime p) (hq : ¬ p ∣ q)
    (zero : ∀ i, eval (x i) p = 0 ∧ eval (x i) q = 0) :
    Fintype.card I ≤ mixed e (width e p) (degreeOf 1 p) (width e q) (degreeOf 1 q) := by
  obtain ⟨N,surj⟩ := onto x inj
  have a := rank_bound x e N hp hq zero (surj _ _ _ (by omega) (by omega))
  rw [difference F e N _ _ _ _ (compatible e p) (compatible e q)] at a
  exact Nat.le_of_add_le_add_right a



open WhirIncidence (cover)

variable {V R : Type}

/-- A finite collection of points on a plane curve, with every test
realized by a polynomial of the indicated shape. -/
def Chart (s : Finset V) (hit : V → R → Prop) (F : Type) [Field F]
    (e : Bool) (a r b c : ℕ) :=
  ∃ (x : V → Fin 2 → F) (p : Plane F), Set.InjOn x s ∧ p ≠ 0 ∧
    p ∈ space F e a r ∧ (∀ i ∈ s, eval (x i) p = 0) ∧
    ∀ j, ∃ q : Plane F, q ∈ space F e b c ∧ ∀ i ∈ s, hit i j ↔ eval (x i) q = 0

def proper (hit : V → R → Prop) (s : Finset V) (w : ℕ) :=
  ∀ j, (∀ i ∈ s, hit i j) ∨ (s.filter fun i => hit i j).card ≤ w

theorem proper_prime (x : V → Fin 2 → F) (hit : V → R → Prop)
    (s : Finset V) (inj : Set.InjOn x s) (e : Bool)
    {p : Plane F} (hp : Prime p) (zero : ∀ i ∈ s, eval (x i) p = 0)
    {b c : ℕ} (fit : e = true → c ≤ b)
    (test : ∀ j, ∃ q : Plane F, q ∈ space F e b c ∧ ∀ i ∈ s, hit i j ↔ eval (x i) q = 0) :
    proper hit s (mixed e (width e p) (degreeOf 1 p) b c) := by
  intro j
  obtain ⟨q,hq,eq⟩ := test j
  by_cases div : p ∣ q
  · left
    intro i hi
    obtain ⟨t,rfl⟩ := div
    exact (eq i hi).mpr (by rw [map_mul,zero i hi,zero_mul])
  right
  let u := s.filter fun i => hit i j
  have sub (i : u) := (mem_filter.mp i.property).1
  have inj' : Function.Injective (fun i : u => x i.val) :=
    fun i k h => Subtype.ext (inj (sub i) (sub k) h)
  have count := intersection _ inj' e hp div fun i =>
    ⟨zero i (sub i),(eq i (sub i)).mp (mem_filter.mp i.property).2⟩
  rw [Fintype.card_coe] at count
  exact count.trans (mixed_mono e (compatible e p) (mem_space.mp hq).1 (mem_space.mp hq).2 fit)

theorem prepend {s t u : Finset V} {piece : Finset V → ℕ → Prop} {a b : ℕ}
    (parts : s = t ∪ u) (pos : 0 < a) (first : piece t a) (rest : cover u b piece) :
    cover s (a+b) piece := by
  subst s
  obtain ⟨m,v,w,info,all,cost⟩ := rest
  refine ⟨m+1,Fin.cons t v,Fin.cons a w,?_,?_,?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact ⟨subset_union_left,pos,first⟩
    | succ i =>
      simp only [Fin.cons_succ]
      exact ⟨(info i).1.trans subset_union_right,(info i).2⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact ⟨0,h⟩
    obtain ⟨j,hj⟩ := all i h
    exact ⟨j.succ,by simpa using hj⟩
  rw [Fin.sum_univ_succ]
  simpa using cost



theorem prime_pos (e : Bool) {p : Plane F} (hp : Prime p) {b c : ℕ}
    (hb : 0 < b) (hc : 0 < c) :
    0 < mixed e (width e p) (degreeOf 1 p) b c := by
  have pos : 0 < p.totalDegree := by
    by_contra! h
    have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    have nz : p.coeff 0 ≠ 0 := by
      intro zero
      exact hp.ne_zero (eq.trans (by rw [zero,map_zero]))
    exact hp.not_isUnit (eq.symm ▸ (isUnit_iff_ne_zero.mpr nz).map C)
  by_cases h : 0 < width e p
  · exact (Nat.mul_pos h hc).trans_le (Nat.le_add_right _ _)
  cases e
  · have second : 0 < degreeOf 1 p := by
      by_contra! le
      apply Nat.ne_of_gt pos
      apply (totalDegree_eq_zero_iff _ _).mpr
      intro m hm j
      change ¬ 0 < degreeOf 0 p at h
      fin_cases j
      · exact Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp (Nat.le_of_not_gt h) m hm)
      exact Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp le m hm)
    simp only [mixed,Bool.false_eq_true,ite_false,Nat.sub_zero]
    exact (Nat.mul_pos second hb).trans_le (Nat.le_add_left _ _)
  exact (h pos).elim

theorem cover_aux (x : V → Fin 2 → F) (hit : V → R → Prop)
    (e : Bool) {b c : ℕ} (hb : 0 < b) (hc : 0 < c) (fit : e = true → c ≤ b)
    (p : Plane F) (nz : p ≠ 0) (s : Finset V) (inj : Set.InjOn x s)
    (zero : ∀ i ∈ s, eval (x i) p = 0)
    (test : ∀ j, ∃ q : Plane F, q ∈ space F e b c ∧ ∀ i ∈ s, hit i j ↔ eval (x i) q = 0) :
    cover s (mixed e (width e p) (degreeOf 1 p) b c)
      (fun t w => proper hit t w ∧ (e = true → c ≤ w)) := by
  induction p using UniqueFactorizationMonoid.induction_on_prime generalizing s with
  | h₁ => exact (nz rfl).elim
  | h₂ p unit =>
    refine ⟨0,Fin.elim0,Fin.elim0,fun j => Fin.elim0 j,?_,by simp⟩
    intro i hi
    exact ((unit.map (eval (x i))).ne_zero (zero i hi)).elim
  | h₃ a p na prime ih =>
    let t := s.filter fun i => eval (x i) p = 0
    let u := s.filter fun i => eval (x i) a = 0
    have parts : s = t ∪ u := by
      ext i
      simp only [t,u,mem_filter,mem_union]
      have z := zero i
      rw [map_mul,mul_eq_zero] at z
      tauto
    have sub (v : Finset V) (h : v ⊆ s) (j : R) :
        ∃ q : Plane F, q ∈ space F e b c ∧ ∀ i ∈ v, hit i j ↔ eval (x i) q = 0 := by
      obtain ⟨q,hq,good⟩ := test j
      exact ⟨q,hq,fun i hi => good i (h hi)⟩
    have st : t ⊆ s := filter_subset _ _
    have su : u ⊆ s := filter_subset _ _
    have first := proper_prime x hit t (inj.mono st) e prime
      (fun _ hi => (mem_filter.mp hi).2) fit (sub _ st)
    have rest := ih na u (inj.mono su) (fun _ hi => (mem_filter.mp hi).2) (sub _ su)
    rw [width_mul _ prime.ne_zero na,degreeOf_mul_eq prime.ne_zero na,
      show mixed e (width e p + width e a) (degreeOf 1 p + degreeOf 1 a) b c =
        mixed e (width e p) (degreeOf 1 p) b c + mixed e (width e a) (degreeOf 1 a) b c by
          unfold mixed; ring]
    refine prepend parts (prime_pos e prime hb hc) ⟨first,?_⟩ rest
    intro he
    subst e
    have w := prime_pos true prime (b := 1) (c := 1) (by decide) (by decide)
    simp [mixed] at w
    exact (Nat.le_mul_of_pos_left _ w).trans (Nat.le_add_right _ _)

theorem cover_chart {s : Finset V} {hit : V → R → Prop} {e : Bool} {a r b c : ℕ}
    (chart : Chart s hit F e a r b c) (hb : 0 < b) (hc : 0 < c) (fit : e = true → c ≤ b) :
    cover s (mixed e a r b c) (proper hit) := by
  obtain ⟨x,p,inj,nz,deg,zero,test⟩ := chart
  obtain ⟨m,t,w,ok,all,cost⟩ := cover_aux x hit e hb hc fit p nz s inj zero test
  obtain ⟨d,h⟩ := mem_space.mp deg
  exact ⟨m,t,w,fun j => ⟨(ok j).1,(ok j).2.1,(ok j).2.2.1⟩,all,
    cost.trans (by unfold mixed; gcongr)⟩


open WhirCounting (jet Regular plug)
open WhirInterpolation (Fixed)
open scoped Polynomial
variable {D A m B J i : ℕ}
variable {E : Type} [Field E]

def pair (φ : Polynomial F →+* E) (a b : Polynomial F) : Fin 2 → E := ![φ a,φ b]

def equation (φ : Polynomial F →+* E) (a : Fixed D A m B J → F) (i : ℕ) : Plane E :=
  ∑ j, let v := j.2.1.1.val
       C (φ ((v.choose i : Polynomial F) * Polynomial.monomial j.2.1.2.val (a j))) *
         X 0 ^ (j.1.val-v) * X 1 ^ (v-i)

theorem evaluate (φ : Polynomial F →+* E) (a : Fixed D A m B J → F) (i : ℕ) (p q : Polynomial F) :
    eval (pair φ p q) (equation φ a i) =
      φ (((Polynomial.hasseDeriv i (jet a)).map (Polynomial.evalRingHom p)).eval q) := by
  simp only [equation,jet,map_sum,Polynomial.hasseDeriv_monomial,Polynomial.map_sum,
    Polynomial.map_monomial,Polynomial.coe_evalRingHom,Polynomial.eval_monomial,
    Polynomial.eval_finsetSum,eval_C,eval_X,map_mul,map_pow,map_natCast]
  apply sum_congr rfl
  intro j _
  simp only [pair,Matrix.cons_val_zero,Matrix.cons_val_one,mul_assoc]

theorem equation_ne (φ : Polynomial F →+* E) (inj : Function.Injective φ)
    (a : Fixed D A m B J → F) (i : ℕ) {p : Polynomial F} (h : Regular (jet a) i p) :
    equation φ a i ≠ 0 := by
  intro zero
  have all (x : Polynomial F) :
      (Polynomial.hasseDeriv i (jet a)).map (Polynomial.evalRingHom x) = 0 := by
    apply Polynomial.funext
    intro y
    apply inj
    rw [← evaluate,zero,map_zero,Polynomial.eval_zero,map_zero]
  have eq : Polynomial.hasseDeriv i (jet a) = 0 := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    apply Polynomial.funext
    intro x
    simpa using congrArg (fun r : Polynomial (Polynomial F) => r.coeff j) (all x)
  apply h.2
  simp [plug,eq]

theorem equation_size (φ : Polynomial F →+* E) (a : Fixed D A m B J → F) (i : ℕ) :
    equation φ a i ∈ space E true (J-i) (B-i) := by
  apply Submodule.sum_mem
  intro j _
  dsimp only
  by_cases le : i ≤ j.2.1.1.val
  · apply mem_space.mpr
    have hv := j.2.1.1.isLt
    have ht := j.1.isLt
    constructor
    · unfold width
      simp only [ite_true]
      refine (totalDegree_mul _ _).trans ((Nat.add_le_add_right (totalDegree_mul _ _) _).trans ?_)
      rw [totalDegree_C,totalDegree_X_pow,totalDegree_X_pow]
      omega
    refine (degreeOf_mul_le _ _ _).trans ((Nat.add_le_add_right (degreeOf_mul_le _ _ _) _).trans ?_)
    rw [degreeOf_C,degreeOf_X_pow_of_ne _ (by decide),degreeOf_X_self_pow]
    omega
  simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge le)]


def first (D J i : ℕ) := 1+(2*D-3)*(J-i-1)
def second (D J B i : ℕ) := min (first D J i) ((2*D-3)*(B-i-1)+D)

/-- Residual Taylor reconstruction. For each evaluation test find one
bounded polynomial in the candidate's value and first derivative. -/
def Reconstruct (φ : Polynomial F →+* E) (a : Fixed D A m B J → F) (i : ℕ) :=
  ∀ x y : F, ∃ q : Plane E, q ∈ space E true (first D J i) (second D J B i) ∧
    ∀ p : Polynomial F, p.natDegree ≤ D → Regular (jet a) i p →
      (p.eval x = y ↔ eval (pair φ p p.derivative) q = 0)

theorem fixed_chart (φ : Polynomial F →+* E) (inj : Function.Injective φ)
    (a : Fixed D A m B J → F) (i : ℕ) (recov : Reconstruct φ a i)
    (s : Finset (Polynomial F)) (good : ∀ p ∈ s, p.natDegree ≤ D ∧ Regular (jet a) i p)
    (nonempty : s.Nonempty) :
    Chart s (fun p (t : F × F) => p.eval t.1 = t.2) E true
      (J-i) (B-i) (first D J i) (second D J B i) := by
  obtain ⟨p,hp⟩ := nonempty
  refine ⟨fun r => pair φ r r.derivative,equation φ a i,?_,
    equation_ne φ inj a i (good p hp).2,equation_size φ a i,?_,?_⟩
  · intro u _ v _ eq
    exact inj (congrFun eq 0)
  · intro r hr
    rw [evaluate]
    exact (congrArg φ (good r hr).2.1).trans (map_zero _)
  rintro ⟨x,y⟩
  obtain ⟨q,hq,ok⟩ := recov x y
  exact ⟨q,hq,fun r hr => ok r (good r hr).1 (good r hr).2⟩

theorem curve_cover (φ : Polynomial F →+* E) (inj : Function.Injective φ)
    (a : Fixed D A m B J → F) (i : ℕ) (pos : 0 < D) (recov : Reconstruct φ a i) :
    WhirCounting.CurveCover (jet a) (D+1) i (WhirCounting.fiber D J B i) := by
  intro s good
  by_cases ne : s.Nonempty
  · have chart := fixed_chart φ inj a i recov s (fun p hp =>
      ⟨Nat.le_of_lt_succ (good p hp).1,(good p hp).2⟩) ne
    obtain ⟨r,parts,w,ok,all,cost⟩ := cover_chart chart (by unfold first; omega)
      (by unfold second first; omega) (fun _ => min_le_left _ _)
    refine ⟨r,parts,w,?_,all,cost⟩
    intro j
    refine ⟨(ok j).1,(ok j).2.1,?_⟩
    intro x y
    rcases (ok j).2.2 (x,y) with full|small
    · exact Or.inl full
    right
    intro u sub hits
    exact (card_le_card (fun p hp => mem_filter.mpr ⟨sub hp,hits p hp⟩)).trans small
  exact ⟨0,Fin.elim0,Fin.elim0,fun j => Fin.elim0 j,fun p hp => (ne ⟨p,hp⟩).elim,by simp⟩

open WhirClassicalRounds
variable {n k : ℕ} {agr : ℚ}

def Taylor (φ : Polynomial F →+* E) (c : Certificate n k agr) :=
  ∀ a : Fixed (k-1) c.A c.m c.B c.J → F, a ≠ 0 →
    ∀ i < (jet a).natDegree, Reconstruct φ a i

theorem geometry (φ : Polynomial F →+* E) (inj : Function.Injective φ)
    (c : Certificate n k agr) (h : Taylor φ c) : WhirCounting.Geometry F c := by
  intro a nz i hi
  have hk := c.degree
  have cover := curve_cover φ inj a i (by omega) (h a nz i hi)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at cover
  exact cover

open WhirGoldFour (K)

theorem gold_scalar (φ : Polynomial K →+* E) (inj : Function.Injective φ)
    (c : Certificate n k agr) (xs : Fin n → K)
    (distinct : Function.Injective xs) (size : WhirIncidence.fits c) (big : WhirFiber.large c)
    (limit : c.B ≤ 21) (recov : Taylor φ c) (res : WhirFiber.Residual c xs) :
    WhirAgreement.ScalarEstimate c xs :=
  WhirFiber.gold_scalar c xs distinct size big limit (geometry φ inj c recov) res

end
end FormalProof4FHE.HasteBoots.WhirPlane
