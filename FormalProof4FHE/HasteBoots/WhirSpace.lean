module
public import FormalProof4FHE.HasteBoots.WhirTaylor
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirSpace
open MvPolynomial Finset Module
open scoped Classical
noncomputable section

abbrev Box := Fin 3 → ℕ
abbrev Poly (F : Type) [Field F] := MvPolynomial (Fin 3) F
variable {F : Type} [Field F] {a b c : Box}

def deg (p : Poly F) : Box := fun i => degreeOf i p
def shape (a : Box) : Set (Fin 3 →₀ ℕ) := {m | ∀ i, m i ≤ a i}
abbrev space (F : Type) [Field F] (a : Box) := restrictSupport F (shape a)
def volume (a : Box) := (a 0+1)*(a 1+1)*(a 2+1)

def coords (a : Box) : shape a ≃ ((i : Fin 3) → Fin (a i+1)) where
  toFun m i := ⟨m.val i,Nat.lt_succ_of_le (m.property i)⟩
  invFun f := ⟨Finsupp.equivFunOnFinite.symm (fun i => (f i).val),
    fun i => Nat.le_of_lt_succ (f i).isLt⟩
  left_inv m := by apply Subtype.ext; ext; rfl
  right_inv _ := rfl

instance (a : Box) : Fintype (shape a) := Fintype.ofEquiv _ (coords a).symm
instance (a : Box) : Module.Finite F (space F a) :=
  Module.Finite.of_basis (basisRestrictSupport F (shape a))

theorem dimension (F : Type) [Field F] (a : Box) : finrank F (space F a) = volume a := by
  rw [finrank_eq_card_basis (basisRestrictSupport F (shape a)),Fintype.card_congr (coords a)]
  simp [Fintype.card_pi,Fin.prod_univ_succ,volume,mul_assoc]

theorem mem_space {p : Poly F} : p ∈ space F a ↔ deg p ≤ a := by
  simp only [space,mem_restrictSupport_iff,Set.subset_def,shape,Set.mem_ofPred_eq,mem_coe,
    Pi.le_def,deg,degreeOf_le_iff]
  exact ⟨fun h i m hm => h m hm i,fun h _ hm i => h i _ hm⟩

theorem deg_mul {p q : Poly F} (hp : p ≠ 0) (hq : q ≠ 0) : deg (p*q) = deg p + deg q :=
  funext fun _ => degreeOf_mul_eq hp hq

theorem deg_mul_le (p q : Poly F) : deg (p*q) ≤ deg p + deg q :=
  fun _ => degreeOf_mul_le _ _ _

theorem mul_mem (p : Poly F) {q : Poly F} (h : q ∈ space F a) :
    p*q ∈ space F (a + deg p) := by
  rw [add_comm]
  exact mem_space.mpr ((deg_mul_le _ _).trans (add_le_add le_rfl (mem_space.mp h)))

def syzygy (a : Box) (p q : Poly F) :
    space F a →ₗ[F] (space F (a+deg q) × space F (a+deg p)) where
  toFun x := (⟨q*x.val,mul_mem q x.property⟩,⟨p*x.val,mul_mem p x.property⟩)
  map_add' _ _ := by ext1 <;> apply Subtype.ext <;> simp [mul_add]
  map_smul' _ _ := by ext1 <;> apply Subtype.ext <;> simp

def relation (a : Box) (p q : Poly F) :
    (space F (a+deg q) × space F (a+deg p)) →ₗ[F] space F (a+deg q+deg p) where
  toFun x := ⟨p*x.1.val-q*x.2.val,by
    apply Submodule.sub_mem _ (mul_mem p x.1.property)
    rw [add_right_comm]
    exact mul_mem q x.2.property⟩
  map_add' _ _ := by apply Subtype.ext; simp [mul_add]; ring
  map_smul' _ _ := by apply Subtype.ext; simp [smul_sub]

theorem kernel (a : Box) {p q : Poly F} (hp : Prime p) (hq : ¬ p ∣ q) :
    LinearMap.ker (relation a p q) ≤ LinearMap.range (syzygy a p q) := by
  rintro ⟨x,y⟩ h
  have eq : p*x.val = q*y.val := sub_eq_zero.mp (congrArg Subtype.val (LinearMap.mem_ker.mp h))
  obtain ⟨r,hr⟩ := (hp.dvd_or_dvd (show p ∣ q*y.val by rw [← eq]; exact dvd_mul_right _ _)).resolve_left hq
  have mem : r ∈ space F a := by
    by_cases zero : r = 0
    · rw [zero]; exact Submodule.zero_mem _
    have hb := mem_space.mp y.property
    rw [hr,deg_mul hp.ne_zero zero,add_comm] at hb
    exact mem_space.mpr (le_of_add_le_add_right hb)
  refine ⟨⟨r,mem⟩,Prod.ext (Subtype.ext ?_) (Subtype.ext hr.symm)⟩
  change q*r = x.val
  apply mul_left_cancel₀ hp.ne_zero
  rw [eq,hr,mul_left_comm]

def mix (a b c : Box) :=
  a 0*(b 1*c 2+b 2*c 1) + a 1*(b 0*c 2+b 2*c 0) + a 2*(b 0*c 1+b 1*c 0)

def intercept (a b c : Box) := volume (a+b+c) + volume a

theorem difference (a b c d : Box) (N : ℕ) :
    volume (a+N • d+b+c) + volume (a+N • d) ≤
      volume (a+N • d+b) + volume (a+N • d+c) + N*mix c b d + intercept a b c := by
  simp only [volume,mix,intercept,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring_nf
  omega


def reduce (a : Box) (I : Ideal (Poly F)) : space F a →ₗ[F] (Poly F ⧸ I) :=
  (Ideal.Quotient.mkₐ F I).toLinearMap.comp (space F a).subtype

theorem rank (a : Box) {p q : Poly F} (hp : Prime p) (hq : ¬ p ∣ q)
    (I : Ideal (Poly F)) (pi : p ∈ I) (qi : q ∈ I) :
    finrank F (LinearMap.range (reduce (a+deg q+deg p) I)) +
      (volume (a+deg q) + volume (a+deg p)) ≤ volume (a+deg q+deg p) + volume a := by
  have vanish : LinearMap.range (relation a p q) ≤
      LinearMap.ker (reduce (a+deg q+deg p) I) := by
    rintro _ ⟨x,rfl⟩
    apply LinearMap.mem_ker.mpr
    change Ideal.Quotient.mk I (p*x.1.val-q*x.2.val) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.sub_mem (I.mul_mem_right _ pi) (I.mul_mem_right _ qi))
  have h := Submodule.finrank_mono (kernel a hp hq)
  have v := Submodule.finrank_mono vanish
  have r := LinearMap.finrank_range_add_finrank_ker (relation a p q)
  have s := LinearMap.finrank_range_add_finrank_ker (syzygy a p q)
  have t := LinearMap.finrank_range_add_finrank_ker (reduce (a+deg q+deg p) I)
  rw [finrank_prod,dimension,dimension] at r
  rw [dimension] at s t
  omega

theorem slope {p q : Poly F} (hp : Prime p) (hq : ¬ p ∣ q)
    (I : Ideal (Poly F)) (pi : p ∈ I) (qi : q ∈ I) (d : Box) (w : ℕ)
    (lower : ∃ a, ∀ N : ℕ, N*w ≤ finrank F (LinearMap.range
      (reduce (a+N • d+deg q+deg p) I))) :
    w ≤ mix (deg p) (deg q) d := by
  obtain ⟨a,h⟩ := lower
  let N := intercept a (deg q) (deg p) + 1
  have hi := (Nat.add_le_add_right (h N) _).trans (rank _ hp hq I pi qi)
  have le := hi.trans (difference a (deg q) (deg p) d N)
  by_contra! bad
  have low := Nat.mul_le_mul_left N (show mix (deg p) (deg q) d + 1 ≤ w from bad)
  rw [mul_add,mul_one] at low
  omega

variable {V : Type} {J : Type} [Fintype J]

/-- A component of a two-equation intersection cannot be just a
rational point. Exhibit a chain of three strict prime inclusions
ending at the point ideal. -/
def specialize (x : Fin 3 → F) (k : ℕ) : Poly F →+* Poly F :=
  eval₂Hom C (fun i => if i.val < k then C (x i) else X i)

theorem compose (x : Fin 3 → F) {k l : ℕ} (h : k ≤ l) :
    (specialize x l).comp (specialize x k) = specialize x l := by
  ext i
  · simp [specialize]
  simp only [RingHom.comp_apply,specialize,eval₂Hom_X']
  split
  · rename_i hi
    simp [show i.val < l by omega]
  simp

theorem strict (x : Fin 3 → F) (k : Fin 3) :
    RingHom.ker (specialize x k.val) < RingHom.ker (specialize x (k.val+1)) := by
  have eq := compose x (Nat.le_succ k.val)
  refine lt_of_le_not_ge ?_ ?_
  · intro p hp
    rw [RingHom.mem_ker] at *
    rw [← eq,RingHom.comp_apply,hp,map_zero]
  intro bad
  have mem : X k - C (x k) ∈ RingHom.ker (specialize x (k.val+1)) := by
    simp [RingHom.mem_ker,specialize]
  have zero := RingHom.mem_ker.mp (bad mem)
  simp [specialize,sub_eq_zero] at zero
  have h := congrArg (degreeOf k) zero
  simp at h



def locus (p q : Poly F) := Ideal.span ({p,q} : Set (Poly F))

theorem height_two {P : Ideal (Poly F)} {p q : Poly F}
    (h : P ∈ (locus p q).minimalPrimes) : P.height ≤ 2 := by
    have mem : P ∈ (Ideal.span (↑({p,q} : Finset _) : Set (Poly F))).minimalPrimes := by
      simpa [locus] using h
    refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset mem).trans ?_
    have sz : ({p,q} : Finset _).card ≤ 2 := by
      exact (card_insert_le _ _).trans (by simp)
    exact_mod_cast sz

theorem free_coordinate {p q : Poly F} {P : Ideal (Poly F)}
    (h : P ∈ (locus p q).minimalPrimes) (x : Fin 3 → F) :
    ∃ i, X i - C (x i) ∉ P := by
  by_contra! all
  have eq : (Ideal.Quotient.mk P).comp (specialize x 3) = Ideal.Quotient.mk P := by
    apply ringHom_ext
    · intro r; simp [specialize]
    intro i
    simp only [RingHom.comp_apply,specialize,eval₂Hom_X',ite_eq_left i.isLt]
    exact (Ideal.Quotient.eq.mpr (all i)).symm
  have sub : RingHom.ker (specialize x 3) ≤ P := by
    intro f hf
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← eq,RingHom.comp_apply,RingHom.mem_ker.mp hf,map_zero]
  have ub := height_two h
  have ker (k : ℕ) : (RingHom.ker (specialize x k)).IsPrime := RingHom.ker_isPrime _
  have step (i : Fin 3) := Ideal.height_add_one_le_of_lt_of_isPrime (strict x i)
  have lower (k : ℕ) (hk : k ≤ 3) : (k : ℕ∞) ≤ (RingHom.ker (specialize x k)).height := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      exact (add_le_add_left (ih (by omega)) 1).trans (step ⟨k,hk⟩)
  have bot := (lower 3 le_rfl).trans ((Ideal.height_mono sub).trans ub)
  norm_num at bot

theorem separator {P : J → Ideal (Poly F)} (pr : ∀ i, (P i).IsPrime)
    (inc : ∀ i j, P i ≤ P j → i = j) (i : J) :
    ∃ b : Poly F, b ∉ P i ∧ ∀ j, j ≠ i → b ∈ P j := by
  have diff (j) (h : j ≠ i) : ∃ p, p ∈ P j ∧ p ∉ P i := by
    by_contra! bad
    exact h (inc j i (fun _ hx => bad _ hx))
  choose! b mem ne using diff
  refine ⟨∏ j ∈ univ.erase i, b j,?_,fun j hj => ?_⟩
  · have := pr i
    intro hit
    obtain ⟨j,hj,e⟩ := Ideal.IsPrime.prod_mem_iff.mp hit
    exact ne j (mem_erase.mp hj).1 e
  have := pr j
  exact Ideal.IsPrime.prod_mem_iff.mpr ⟨j,mem_erase.mpr ⟨hj,mem_univ j⟩,mem j hj⟩



variable {U : Type} [Fintype U]

theorem indicator (x : U → Fin 3 → F) (inj : Function.Injective x) (i : U) :
    ∃ p : Poly F, ∀ j, eval (x j) p = if j = i then 1 else 0 := by
  have diff (j : U) (h : j ≠ i) : ∃ a, x i a ≠ x j a := by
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

def series (r : Poly F) (b : U → Poly F) {N : ℕ} (u : Fin N → U → F) :=
  ∑ i, r ^ i.val * ∑ j, C (u i j) * b j

theorem peel {P : Ideal (Poly F)} (prime : P.IsPrime)
    (x : U → Fin 3 → F) (lies : ∀ j, P ≤ RingHom.ker (eval (x j)))
    {r : Poly F} (out : r ∉ P) (van : ∀ j, eval (x j) r = 0)
    {b : U → Poly F} (delta : ∀ j k, eval (x k) (b j) = if k = j then 1 else 0)
    (N : ℕ) (u : Fin N → U → F) (mem : series r b u ∈ P) : u = 0 := by
  induction N with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    let v := fun i : Fin n => u i.succ
    have eq : series r b u = (∑ j, C (u 0 j) * b j) + r * series r b v := by
      unfold series
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ',mul_assoc,v]
      rw [← Finset.mul_sum]
    rw [eq] at mem
    have z (j : U) : u 0 j = 0 := by
      have h := RingHom.mem_ker.mp (lies j mem)
      simpa [map_sum,van,delta] using h
    simp only [z,map_zero,zero_mul,sum_const_zero,zero_add] at mem
    have tail := ih v ((prime.mem_or_mem mem).resolve_left out)
    funext i j
    cases i using Fin.cases with
    | zero => exact z j
    | succ i => exact congrFun (congrFun tail i) j



variable {T : J → Type} [∀ j, Fintype (T j)]

def encode (r s : J → Poly F) (b : ∀ j, T j → Poly F) (N : ℕ) :
    (∀ j, Fin N → T j → F) →ₗ[F] Poly F where
  toFun u := ∑ j, s j * series (r j) (b j) (u j)
  map_add' u v := by simp [series,add_mul,mul_add,sum_add_distrib]
  map_smul' y u := by
    simp only [series,Pi.smul_apply,smul_eq_mul,map_mul,RingHom.id_apply,
      MvPolynomial.smul_eq_C_mul,mul_sum]
    simp only [mul_left_comm,mul_comm]

theorem encode_zero {I : Ideal (Poly F)} {P : J → Ideal (Poly F)}
    (pr : ∀ i, (P i).IsPrime) (inc : ∀ i, I ≤ P i)
    (x : ∀ j, T j → Fin 3 → F) (lies : ∀ j k, P j ≤ RingHom.ker (eval (x j k)))
    (r s : J → Poly F) (b : ∀ j, T j → Poly F)
    (proper : ∀ j, r j ∉ P j) (van : ∀ j k, eval (x j k) (r j) = 0)
    (sep : ∀ j, s j ∉ P j ∧ ∀ k, k ≠ j → s j ∈ P k)
    (delta : ∀ i j k, eval (x i k) (b i j) = if k = j then 1 else 0)
    {N : ℕ} (u : ∀ j, Fin N → T j → F) (mem : encode r s b N u ∈ I) : u = 0 := by
  funext i
  let term := fun j => s j * series (r j) (b j) (u j)
  have rest : ∑ j ∈ univ.erase i, term j ∈ P i :=
    (P i).sum_mem fun j hj => (P i).mul_mem_right _ ((sep j).2 i (mem_erase.mp hj).1.symm)
  have hi : ∑ j, term j ∈ P i := inc i mem
  rw [← sum_erase_add _ _ (mem_univ i)] at hi
  have last : term i ∈ P i := by simpa using (P i).sub_mem hi rest
  exact peel (pr i) (x i) (lies i) (proper i) (van i) (delta i) N (u i)
    (((pr i).mem_or_mem last).resolve_left (sep i).1)

theorem encode_bound (r s : J → Poly F) (b : ∀ j, T j → Poly F) (hr : ∀ i, deg (r i) ≤ c) :
    ∃ a : Box, ∀ (N : ℕ) (u : ∀ j, Fin N → T j → F), deg (encode r s b N u) ≤ a+N • c := by
  let a : Box := fun k => univ.sup fun i => degreeOf k (s i) +
    univ.sup (fun j => degreeOf k (b i j))
  refine ⟨a,fun N u k => ?_⟩
  change degreeOf k (∑ i, s i * series (r i) (b i) (u i)) ≤ a k + N * c k
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i hi => ?_)
  apply (degreeOf_mul_le _ _ _).trans
  have base : degreeOf k (s i) + univ.sup (fun j => degreeOf k (b i j)) ≤ a k :=
    le_sup (f := fun i => degreeOf k (s i) + univ.sup (fun j => degreeOf k (b i j))) hi
  unfold series
  refine le_trans (b := degreeOf k (s i) + (N*c k + univ.sup (fun j => degreeOf k (b i j)))) (Nat.add_le_add_left ((degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_)) _) ?_
  · intro j _
    apply (degreeOf_mul_le _ _ _).trans
    refine Nat.add_le_add ((degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul j.isLt.le (hr i k))) ?_
    exact (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun l hl =>
      (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (le_sup (f := fun j => degreeOf k (b i j)) hl))
  omega


/-- Count selected points independently on incomparable prime components.
For each component the test must vanish at its selected points and
remain nonzero modulo the component. -/
theorem section_bound {p q : Poly F} (hp : Prime p) (hq : ¬ p ∣ q)
    (P : J → Ideal (Poly F)) (pr : ∀ i, (P i).IsPrime)
    (inc : ∀ i, locus p q ≤ P i) (dis : ∀ i j, P i ≤ P j → i = j)
    (x : ∀ j, T j → Fin 3 → F) (inj : ∀ j, Function.Injective (x j))
    (lies : ∀ j k, P j ≤ RingHom.ker (eval (x j k)))
    (r : J → Poly F) (hr : ∀ j, deg (r j) ≤ c)
    (proper : ∀ j, r j ∉ P j) (van : ∀ j k, eval (x j k) (r j) = 0) :
    ∑ j, Fintype.card (T j) ≤ mix (deg p) (deg q) c := by
  choose s sep using separator pr dis
  choose b delta using fun i j => indicator (x i) (inj i) j
  obtain ⟨a,bd⟩ := encode_bound r s b hr
  let I := locus p q
  apply slope hp hq I (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  refine ⟨a,fun N => ?_⟩
  let d := a + N • c + deg q + deg p
  let e := (encode r s b N).codRestrict (space F d) fun u =>
    mem_space.mpr ((bd N u).trans (by unfold d; exact le_add_right (le_add_right le_rfl)))
  let L := (reduce d I).rangeRestrict.comp e
  have one : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro u hu
    apply encode_zero pr inc x lies r s b proper van sep delta
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hu)
  have h := LinearMap.finrank_le_finrank_of_injective one
  simpa only [finrank_pi_fintype,CommSemiring.finrank_self,mul_one,sum_const,card_univ,smul_eq_mul,Fintype.card_fin,
    mul_sum] using h



variable {p q : Poly F}

/-- A subset on which a test vanishes properly on the given component. -/
def Slice (x : V → Fin 3 → F) (c : Box) (P : Ideal (Poly F)) (s : Finset V) :=
  ∃ r : Poly F, deg r ≤ c ∧ r ∉ P ∧ ∀ i ∈ s, eval (x i) r = 0

theorem best (x : V → Fin 3 → F) (c : Box) (pos : ∀ k, 0 < c k)
    (P : Ideal (Poly F)) (h : P ∈ (locus p q).minimalPrimes)
    (s : Finset V) (ne : s.Nonempty) :
    ∃ t ⊆ s, 0 < t.card ∧ Slice x c P t ∧ ∀ u ⊆ s, Slice x c P u → u.card ≤ t.card := by
  let v := s.powerset.filter (Slice x c P)
  obtain ⟨i,hi⟩ := ne
  obtain ⟨k,hk⟩ := free_coordinate h (x i)
  have mem : ({i} : Finset V) ∈ v := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),
      X k-C (x i k),?_,hk,by simp⟩
    intro j
    exact (degreeOf_le_totalDegree _ j).trans ((totalDegree_sub _ _).trans (by
      rw [totalDegree_X,totalDegree_C]
      exact max_le (pos j) (Nat.zero_le _)))
  obtain ⟨t,ht,top⟩ := exists_max_image v Finset.card ⟨_,mem⟩
  obtain ⟨sub,ok⟩ := mem_filter.mp ht
  exact ⟨t,mem_powerset.mp sub,by simpa using top _ mem,ok,
    fun u hu hit => top _ (mem_filter.mpr ⟨mem_powerset.mpr hu,hit⟩)⟩

def Sections (x : V → Fin 3 → F) (p q : Poly F) (c : Box) (s : Finset V) (w : ℕ) :=
  ∃ P ∈ (locus p q).minimalPrimes,
    (∀ i ∈ s, P ≤ RingHom.ker (eval (x i))) ∧
    ∀ u ⊆ s, Slice x c P u → u.card ≤ w

open WhirIncidence (cover)

theorem components (x : V → Fin 3 → F) (s : Finset V) (inj : Set.InjOn x s)
    (hp : Prime p) (hq : ¬ p ∣ q) (zero : ∀ i ∈ s, eval (x i) p = 0 ∧ eval (x i) q = 0)
    (pos : ∀ k, 0 < c k) :
    cover s (mix (deg p) (deg q) c) (Sections x p q c) := by
  have pick (i : s) : ∃ P ∈ (locus p q).minimalPrimes, P ≤ RingHom.ker (eval (x i)) := by
    have := RingHom.ker_isPrime (eval (x i))
    apply Ideal.exists_minimalPrimes_le
    apply Ideal.span_le.mpr
    intro r hr
    rcases Set.mem_insert_iff.mp hr with h|h
    · subst r; exact (zero i i.property).1
    rw [Set.mem_singleton_iff] at h
    subst r
    exact (zero i i.property).2
  choose g hg lies using pick
  let ideals := univ.image g
  let P := fun j : Fin ideals.card => (ideals.equivFin.symm j).val
  let part := fun j => s.filter fun i => P j ≤ RingHom.ker (eval (x i))
  have witness (j) : ∃ i, g i = P j :=
    (mem_image.mp (ideals.equivFin.symm j).property).imp fun _ h => h.2
  have minimal (j) : P j ∈ (locus p q).minimalPrimes := by
    obtain ⟨i,eq⟩ := witness j
    rw [← eq]; exact hg i
  have nonempty (j) : (part j).Nonempty := by
    obtain ⟨i,eq⟩ := witness j
    exact ⟨i,mem_filter.mpr ⟨i.property,eq ▸ lies i⟩⟩
  have incomparable (i j) (le : P i ≤ P j) : i = j := by
    have same := le_antisymm le ((minimal j).2 (minimal i).1 le)
    exact ideals.equivFin.symm.injective (Subtype.ext same)
  choose t sub sz test top using fun j => best x c pos (P j) (minimal j) (part j) (nonempty j)
  refine ⟨ideals.card,part,fun j => (t j).card,fun j =>
    ⟨filter_subset _ _,sz j,P j,minimal j,fun _ hi => (mem_filter.mp hi).2,top j⟩,?_,?_⟩
  · intro i hi
    let j : ideals := ⟨g ⟨i,hi⟩,mem_image_of_mem _ (mem_univ _)⟩
    refine ⟨ideals.equivFin j,mem_filter.mpr ⟨hi,?_⟩⟩
    simp only [P,Equiv.symm_apply_apply]
    exact lies ⟨i,hi⟩
  unfold Slice at test
  choose r hr proper van using test
  have inside (j) (i : t j) := mem_filter.mp (sub j i.property)
  have b := section_bound (T := fun j => ↥(t j)) hp hq P (fun j => (minimal j).1.1)
    (fun j => (minimal j).1.2) incomparable (fun _ i => x i.val)
    (fun j i k h => Subtype.ext (inj (inside j i).1 (inside j k).1 h))
    (fun j i => (inside j i).2) r hr proper (fun j i => van j _ i.property)
  simpa using b



def path (a b : Fin 3 → F) (z : F) (i : Fin 3) :=
  if i = 0 then z else a i + z*b i

def lineEq (a b : Fin 3 → F) (i : Fin 3) : Poly F :=
  X i - (C (a i) + X 0 * C (b i))

def along (a b : Fin 3 → F) (k : ℕ) : Poly F →+* Poly F :=
  eval₂Hom C (fun i => if i ≠ 0 ∧ i.val ≤ k then C (a i) + X 0 * C (b i) else X i)

theorem along_comp (a b : Fin 3 → F) {k l : ℕ} (h : k ≤ l) :
    (along a b l).comp (along a b k) = along a b l := by
  apply ringHom_ext
  · intro r; simp [along]
  intro i
  rw [RingHom.comp_apply]
  unfold along
  rw [eval₂Hom_X']
  split
  · rename_i hi
    simp [hi.1,hi.2.trans h]
  rfl

theorem along_strict (a b : Fin 3 → F) (k : ℕ) (hk : k < 2) :
    RingHom.ker (along a b k) < RingHom.ker (along a b (k+1)) := by
  refine lt_of_le_not_ge ?_ ?_
  · intro f hf
    rw [RingHom.mem_ker,← along_comp a b (Nat.le_succ k),RingHom.comp_apply,
      RingHom.mem_ker.mp hf,map_zero]
  let i : Fin 3 := ⟨k+1,by omega⟩
  have ne : i ≠ 0 := by simp [i,Fin.ext_iff]
  intro bad
  have mem : lineEq a b i ∈ RingHom.ker (along a b (k+1)) := by
    simp [RingHom.mem_ker,lineEq,along,ne,show i.val ≤ k+1 from le_rfl]
  have eq := RingHom.mem_ker.mp (bad mem)
  simp [lineEq,along,show ¬ i.val ≤ k by simp [i],sub_eq_zero] at eq
  have d := congrArg (degreeOf i) eq
  have upper := degreeOf_add_le i (C (a i) : Poly F) (X 0 * C (b i))
  have m := degreeOf_mul_C_le (X 0 : Poly F) i (b i)
  simp [degreeOf_X,ne] at d upper m
  omega

theorem line_test {P : Ideal (Poly F)} (pr : P.IsPrime) (ub : P.height ≤ 2)
    (a b : Fin 3 → F) (hp : p ∈ P) (z : F) (outside : eval (path a b z) p ≠ 0) :
    ∃ i, i ≠ 0 ∧ lineEq a b i ∉ P := by
  by_contra! bad
  have eq : (Ideal.Quotient.mk P).comp (along a b 2) = Ideal.Quotient.mk P := by
    apply ringHom_ext
    · intro r; simp [along]
    intro i
    simp only [RingHom.comp_apply,along,eval₂Hom_X']
    split
    · rename_i h
      exact (Ideal.Quotient.eq.mpr (bad i h.1)).symm
    rfl
  have sub : RingHom.ker (along a b 2) < P := by
    refine lt_of_le_not_ge (fun f hf => ?_) ?_
    · apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [← eq,RingHom.comp_apply,RingHom.mem_ker.mp hf,map_zero]
    intro le
    have ev : (eval (path a b z)).comp (along a b 2) = eval (path a b z) := by
      apply ringHom_ext
      · intro r; simp [along]
      intro i
      fin_cases i <;> simp [along,path]
    exact outside (by rw [← ev,RingHom.comp_apply,RingHom.mem_ker.mp (le hp),map_zero])
  have ker (k : ℕ) : (RingHom.ker (along a b k)).IsPrime := RingHom.ker_isPrime _
  have one := Ideal.height_add_one_le_of_lt_of_isPrime (along_strict a b 0 (by decide))
  have two := Ideal.height_add_one_le_of_lt_of_isPrime (along_strict a b 1 (by decide))
  have three := Ideal.height_add_one_le_of_lt_of_isPrime sub
  have h := (((add_le_add_left ((add_le_add_left one 1).trans two) 1).trans three).trans ub)
  have low : (3 : ℕ∞) ≤ (RingHom.ker (along a b 0)).height + 1 + 1 + 1 := by
    calc
      _ = (0:ℕ∞) + 1 + 1 + 1 := by norm_num
      _ ≤ _ := by gcongr; exact zero_le
  have := low.trans h
  norm_num at this

theorem line_small (a b : Fin 3 → F) (i : Fin 3) (pos : ∀ k, 0 < c k) :
    deg (lineEq a b i) ≤ c := by
  intro j
  refine (degreeOf_le_totalDegree _ _).trans (le_trans ?_ (show 1 ≤ c j from pos j))
  apply (totalDegree_sub _ _).trans
  rw [totalDegree_X]
  refine max_le le_rfl ((totalDegree_add _ _).trans (max_le ?_ ?_))
  · simp
  exact (totalDegree_mul _ _).trans (by simp)



theorem mix_mono {a' b' c' : Box} (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') :
    mix a b c ≤ mix a' b' c' := by
  unfold mix
  gcongr <;> first | apply ha | apply hb | apply hc

theorem mix_add (a b c : Box) : mix (a+b) c c = mix a c c + mix b c c := by
  simp only [mix,Pi.add_apply]
  ring

theorem mix_pos (hp : Prime p) (pos : ∀ k, 0 < c k) : 0 < mix (deg p) c c := by
  have ex : ∃ i, 0 < deg p i := by
    by_contra! zero
    have deg0 : p.totalDegree = 0 := by
      apply (totalDegree_eq_zero_iff _ _).mpr
      intro m hm i
      exact Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp (zero i) m hm)
    have eq := totalDegree_eq_zero_iff_eq_C.mp deg0
    have nz : p.coeff 0 ≠ 0 := by
      intro h
      exact hp.ne_zero (eq.trans (by rw [h,map_zero]))
    exact hp.not_isUnit (eq.symm ▸ (isUnit_iff_ne_zero.mpr nz).map C)
  obtain ⟨i,hi⟩ := ex
  have h0 := pos 0
  have h1 := pos 1
  have h2 := pos 2
  unfold mix
  fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk] at hi <;> positivity

theorem through {x : V → Fin 3 → F} {s : Finset V} {P : Ideal (Poly F)}
    (pr : P.IsPrime) (ub : P.height ≤ 2) (pos : ∀ k, 0 < c k) (hp : p ∈ P)
    (a b : Fin 3 → F) (same : ∀ i ∈ s, ∃ z, x i = path a b z)
    (outside : ∃ z, eval (path a b z) p ≠ 0) :
    Slice x c P s := by
  obtain ⟨z,hz⟩ := outside
  obtain ⟨j,hj,out⟩ := line_test pr ub a b hp z hz
  refine ⟨lineEq a b j,line_small _ _ _ pos,out,?_⟩
  intro i hi
  obtain ⟨t,eq⟩ := same i hi
  rw [eq]
  simp [path,lineEq,hj]

theorem bound_on_line {x : V → Fin 3 → F} {s : Finset V} (inj : Set.InjOn x s)
    (hp : Prime p) (zero : ∀ i ∈ s, eval (x i) p = 0)
    (pos : ∀ k, 0 < c k) (a b : Fin 3 → F)
    (same : ∀ i ∈ s, ∃ z, x i = path a b z) (outside : ∃ z, eval (path a b z) p ≠ 0) :
    s.card ≤ mix (deg p) c c := by
  let I := Ideal.span ({p} : Set (Poly F))
  have pr : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have pi : p ∈ I := Ideal.mem_span_singleton.mpr dvd_rfl
  have ub : I.height ≤ 2 := by
    apply height_two (p := p) (q := p)
    rw [locus,Set.pair_eq_singleton]
    exact ⟨⟨pr,le_rfl⟩,fun _ h _ => h.2⟩
  obtain ⟨q,hq,nq,van⟩ := through pr ub pos pi a b same outside
  obtain ⟨m,parts,w,ok,all,cost⟩ := components x s inj hp (mt Ideal.mem_span_singleton.mpr nq)
    (fun i hi => ⟨zero i hi,van i hi⟩) pos
  have sz : s.card ≤ ∑ j, (parts j).card := by
    refine (card_le_card (show s ⊆ univ.biUnion parts from ?_)).trans card_biUnion_le
    intro i hi
    obtain ⟨j,hj⟩ := all i hi
    exact mem_biUnion.mpr ⟨j,mem_univ _,hj⟩
  refine sz.trans ((sum_le_sum ?_).trans (cost.trans (mix_mono le_rfl hq le_rfl)))
  intro j _
  obtain ⟨sub,_,P,hP,_,bestP⟩ := ok j
  exact bestP _ (Subset.refl _) (through hP.1.1 (height_two hP) pos
    (hP.1.2 (show p ∈ locus p q from Ideal.subset_span (by simp))) a b
    (fun i hi => same i (sub hi)) outside)


open WhirIncidence WhirAgreement
variable {K : Type} [Field K] {n D L : ℕ}
  {xs f g : Fin n → K} {x : Point K → Fin 3 → F} {s : Finset (Point K)}

def Tests (xs f g : Fin n → K) (x : Point K → Fin 3 → F) (s : Finset (Point K)) (c : Box) :=
  ∀ j, ∃ r : Poly F, deg r ≤ c ∧ ∀ i ∈ s, agrees xs f g i j ↔ eval (x i) r = 0

/-- If a nonempty family lies on an eligible graph, its image lies
on a line on which the equation is not identically zero. -/
def Outside (xs f g : Fin n → K) (D L : ℕ) (x : Point K → Fin 3 → F)
    (s : Finset (Point K)) (p : Poly F) :=
  ∀ t ⊆ s, t.Nonempty → ∀ r, low D r → L ≤ (common xs f g r).card →
    (∀ i ∈ t, onGraph r i) →
    ∃ a b, (∀ i ∈ t, ∃ z, x i = path a b z) ∧ ∃ z, eval (path a b z) p ≠ 0

theorem is_curve (test : Tests xs f g x s c) (off : Outside xs f g D L x s p)
    (pos : ∀ k, 0 < c k) {t : Finset (Point K)} (sub : t ⊆ s) {w : ℕ}
    (sects : Sections x p q c t w) : curve xs f g D L t w := by
  obtain ⟨P,hP,lies,bd⟩ := sects
  constructor
  · intro r lo many same
    by_cases ne : t.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp ne]
    obtain ⟨a,b,onL,out⟩ := off t sub ne r lo many same
    have pi : p ∈ P := hP.1.2 (Ideal.subset_span (by simp))
    exact bd t (Subset.refl _) (through hP.1.1 (height_two hP) pos pi a b onL out)
  intro j hj
  obtain ⟨r,dr,eq⟩ := test j
  refine bd _ (filter_subset _ _) ⟨r,dr,?_,fun i hi =>
    (eq i (sub (mem_filter.mp hi).1)).mp (mem_filter.mp hi).2⟩
  intro inside
  exact hj (mem_filter.mpr ⟨mem_univ _,fun i hi =>
    (eq i (sub hi)).mpr (RingHom.mem_ker.mp (lies i hi inside))⟩)

theorem prime_surface (inj : Set.InjOn x s) (hp : Prime p)
    (zero : ∀ i ∈ s, eval (x i) p = 0) (test : Tests xs f g x s c)
    (off : Outside xs f g D L x s p) (pos : ∀ k, 0 < c k) :
    surface xs f g D L s (mix (deg p) c c) := by
  constructor
  · intro r lo many same
    by_cases ne : s.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp ne]
    obtain ⟨a,b,onL,out⟩ := off s (Subset.refl _) ne r lo many same
    exact bound_on_line inj hp zero pos a b onL out
  intro j hj
  obtain ⟨r,dr,eq⟩ := test j
  have proper : ¬ p ∣ r := by
    rintro ⟨u,rfl⟩
    apply hj
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => (eq i hi).mpr (by simp [zero i hi])⟩
  let t := slice s (agrees xs f g) j
  have sub : t ⊆ s := filter_subset _ _
  obtain ⟨m,parts,w,ok,all,cost⟩ := components x t (inj.mono sub) hp proper
    (fun i hi => ⟨zero i (sub hi),(eq i (sub hi)).mp (mem_filter.mp hi).2⟩) pos
  exact ⟨m,parts,w,fun i => ⟨(ok i).1,(ok i).2.1,
    is_curve test off pos ((ok i).1.trans sub) (ok i).2.2⟩,all,
    cost.trans (mix_mono le_rfl dr le_rfl)⟩

theorem surface_cover (inj : Set.InjOn x s) (nz : p ≠ 0)
    (zero : ∀ i ∈ s, eval (x i) p = 0) (test : Tests xs f g x s c)
    (off : Outside xs f g D L x s p) (pos : ∀ k, 0 < c k) :
    cover s (mix (deg p) c c) (surface xs f g D L) := by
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
    have tests (v : Finset (Point K)) (h : v ⊆ s) : Tests xs f g x v c := by
      intro j
      obtain ⟨r,dr,eq⟩ := test j
      exact ⟨r,dr,fun i hi => eq i (h hi)⟩
    have outside (v : Finset (Point K)) (h : v ⊆ s) (b : Poly F) (div : b ∣ p*a) :
        Outside xs f g D L x v b := by
      intro r sub ne g lo many same
      obtain ⟨l,m,line,z,hz⟩ := off r (sub.trans h) ne g lo many same
      refine ⟨l,m,line,z,fun e => hz ?_⟩
      obtain ⟨w,eq⟩ := div
      rw [eq,map_mul,e,zero_mul]
    have st : t ⊆ s := filter_subset _ _
    have su : u ⊆ s := filter_subset _ _
    have first := prime_surface (inj.mono st) hp (fun _ hi => (mem_filter.mp hi).2)
      (tests _ st) (outside _ st _ (dvd_mul_right _ _)) pos
    have rest := ih (inj.mono su) na (fun _ hi => (mem_filter.mp hi).2)
      (tests _ su) (outside _ su _ (dvd_mul_left _ _))
    rw [deg_mul hp.ne_zero na,mix_add]
    refine WhirPlane.prepend ?_ (mix_pos hp pos) first rest
    rw [parts]
    ext i
    simp only [mem_union]

end
end FormalProof4FHE.HasteBoots.WhirSpace
