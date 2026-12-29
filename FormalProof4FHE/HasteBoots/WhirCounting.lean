module
public import FormalProof4FHE.HasteBoots.WhirClassicalRounds
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCounting
open WhirInterpolation WhirClassicalRounds Polynomial Finset
noncomputable section
variable {F : Type} [Field F] {n D A m B J k : ℕ}

def jet (c : Fixed D A m B J → F) : F[X][X][X] :=
  ∑ i, monomial i.2.1.1.val (monomial (i.1.val-i.2.1.1.val)
    (monomial i.2.1.2.val (c i)))

theorem recover (c : Fixed D A m B J → F) (j : Fixed D A m B J) :
    (((jet c).coeff j.2.1.1.val).coeff (j.1.val-j.2.1.1.val)).coeff j.2.1.2.val = c j := by
  classical
  simp only [jet, finsetSum_coeff]
  rw [sum_eq_single j]
  · simp
  · rintro ⟨⟨t,ht⟩,⟨⟨b,hb⟩,⟨x,hx⟩⟩,z⟩ _ ne
    obtain ⟨⟨u,hu⟩,⟨⟨r,hr⟩,⟨y,hy⟩⟩,w⟩ := j
    change b < min t B + 1 at hb
    change r < min u B + 1 at hr
    simp only
    by_cases e : b = r
    · subst r
      by_cases f : t-b = u-b
      · have : t = u := by omega
        subst u
        by_cases g : x = y
        · subst y
          exact (ne (by rw [Subsingleton.elim z w])).elim
        · simp [coeff_monomial,g]
      · simp [coeff_monomial,f]
    · simp [coeff_monomial,e]
  · simp

theorem bounds (c : Fixed D A m B J → F) (nz : c ≠ 0) :
    jet c ≠ 0 ∧ (jet c).natDegree ≤ B ∧ ∀ d, ((jet c).coeff d).natDegree ≤ J-d := by
  refine ⟨fun h => nz (funext fun i => by rw [← recover c i,h]; simp),?_,?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro d hd
    rw [jet,finsetSum_coeff]
    apply sum_eq_zero
    intro i _
    have := i.2.1.1.isLt
    simp only [coeff_monomial, Finsupp.single_apply, show (i.2.1.1 : ℕ) ≠ d by omega, ↓reduceIte]
  · intro d
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro r hr
    rw [jet,finsetSum_coeff,finsetSum_coeff]
    apply sum_eq_zero
    intro i _
    rw [coeff_monomial, Finsupp.single_apply]
    split
    · rw [coeff_monomial, Finsupp.single_apply, ite_eq_right (by omega)]
    · simp

def plug (q : F[X][X][X]) (p : F[X]) := (q.map (evalRingHom p)).eval p.derivative

theorem bridge (c : Fixed D A m B J → F) (p : F[X]) :
    plug (jet c) p = specialize c 1 p := by
  simp only [plug, jet, Polynomial.map_sum, eval_finsetSum, map_monomial,
    coe_evalRingHom, eval_monomial, specialize, term, one_pow, mul_one, C_mul_X_pow_eq_monomial]

def Regular (q : F[X][X][X]) (i : ℕ) (p : F[X]) : Prop :=
  plug (hasseDeriv i q) p = 0 ∧ plug (derivative (hasseDeriv i q)) p ≠ 0

theorem stage (q : F[X][X][X]) (p : F[X]) (root : plug q p = 0)
    (char : ∀ i : ℕ, 0 < i → i ≤ q.natDegree → (i : F) ≠ 0) :
    q.leadingCoeff.eval p = 0 ∨ ∃ i < q.natDegree, Regular q i p := by
  by_cases h : ∃ i < q.natDegree, Regular q i p
  · exact Or.inr h
  left
  have allZero (i : ℕ) (hi : i ≤ q.natDegree) : plug (hasseDeriv i q) p = 0 := by
    induction i with
    | zero => simpa using root
    | succ i ih =>
      have z : plug (derivative (hasseDeriv i q)) p = 0 := by
        by_contra nz
        exact h ⟨i,hi,ih (by omega),nz⟩
      have eq := LinearMap.congr_fun (hasseDeriv_comp (R := F[X][X]) 1 i) q
      simp only [LinearMap.comp_apply,hasseDeriv_one',LinearMap.smul_apply,
        Nat.choose_one_right,Nat.add_comm 1 i] at eq
      rw [eq] at z
      have nz : ((i+1 : ℕ) : F[X]) ≠ 0 := by
        simpa using (show C ((i+1 : ℕ) : F) ≠ 0 from C_ne_zero.mpr (char _ (by omega) hi))
      unfold plug at *
      rw [nsmul_eq_mul,Polynomial.map_mul, Polynomial.map_natCast,eval_mul,eval_natCast] at z
      exact (mul_eq_zero.mp z).resolve_left nz
  have w := allZero q.natDegree le_rfl
  simpa [plug, hasseDeriv_natDegree_eq_C] using w

theorem tailCount [DecidableEq F] (q : F[X][X][X]) (nz : q ≠ 0) (s : Finset F[X]) :
    (s.filter fun p => q.leadingCoeff.eval p = 0).card ≤ q.leadingCoeff.natDegree := by
  apply card_le_degree_of_subset_roots
  intro p hp
  exact (mem_roots (leadingCoeff_ne_zero.mpr nz)).mpr (mem_filter.mp hp).2

def fiber (D J B i : ℕ) :=
  let τ := 2*D-3
  let b := 1+τ*(J-i-1)
  let c := min b (τ*(B-i-1)+D)
  (J-i)*c+(B-i)*(b-c)

theorem fiber_pos (hD : 0 < D) (hB : B ≤ J) {i : ℕ} (hi : i < B) :
    1 ≤ fiber D J B i := by
  unfold fiber
  dsimp only
  apply le_add_right
  exact Nat.mul_pos (by omega) (by omega)

theorem combine {Z : ℕ} (hD : 0 < D) (hB : B ≤ J) (hA : A ≤ n)
    (f : ℕ → ℕ) (d : ℕ) (hd : d ≤ B)
    (bound : ∀ i < d, f i * (A-D) ≤ (n-D)*fiber D J B i) :
    ((∑ i ∈ range d, f i) + (J-d)) * (A-D) ≤
    (n-D)*(degrees D J Z B B).1 + (J-B)*(A-D) := by
  have first (r : ℕ) (hr : r ≤ d) :
      (∑ i ∈ range r, f i) * (A-D) ≤ (n-D)*(degrees D J Z B r).1 := by
    induction r with
    | zero => simp [degrees]
    | succ r ih =>
      rw [sum_range_succ,add_mul]
      exact (add_le_add (ih (by omega)) (bound r hr)).trans_eq (mul_add _ _ _).symm
  have reserve (r : ℕ) (lo : d ≤ r) (hi : r ≤ B) :
      (n-D)*(degrees D J Z B d).1 + (J-d)*(A-D) ≤
      (n-D)*(degrees D J Z B r).1 + (J-r)*(A-D) := by
    induction r, lo using Nat.le_induction with
    | base => exact le_rfl
    | succ r hr ih =>
      have cost : A-D ≤ (n-D)*fiber D J B r :=
        (Nat.sub_le_sub_right hA D).trans (Nat.le_mul_of_pos_right _ (fiber_pos hD hB hi))
      refine (ih (by omega)).trans ?_
      change _ ≤ (n-D)*((degrees D J Z B r).1 + fiber D J B r) + _
      rw [mul_add,add_assoc,show J-r = 1 + (J-(r+1)) by omega,add_mul,one_mul]
      exact add_le_add_right (add_le_add_left cost _) _
  rw [add_mul]
  exact (add_le_add_left (first d le_rfl) _).trans (reserve B hd le_rfl)

open LiftWhirAndGkr
variable {a β : ℕ} {agr : ℚ}

def Close (k A : ℕ) (xs ys : Fin n → F) (p : F[X]) : Prop :=
  p.natDegree < k ∧ ∃ s : Finset (Fin n), A ≤ s.card ∧ ∀ j ∈ s, p.eval (xs j) = ys j

/-- Only the regular-stage count remains. No ordinary-tail or combined
list-size hypothesis is needed. The derivative order is normalized by i!. -/
def RegularBound (cert : Certificate n k agr) (xs ys : Fin n → F) : Prop :=
  ∀ c : Fixed (k-1) cert.A cert.m cert.B cert.J → F, c ≠ 0 →
    ∀ i < (jet c).natDegree, ∀ t : Finset F[X],
      (∀ p ∈ t, Close k cert.A xs ys p ∧ Regular (jet c) i p) →
        t.card * (cert.A-(k-1)) ≤ (n-(k-1))*fiber (k-1) cert.J cert.B i

/-- Before rounding to a power of two, retain the actual numerator of the
    certificate. This can be smaller than the common bound for a domain. -/
theorem close_list_numerator (cert : Certificate n k agr)
    (xs ys : Fin n → F) (distinct : Function.Injective xs)
    (char : ∀ i : ℕ, 0 < i → i ≤ cert.B → (i : F) ≠ 0)
    (geom : RegularBound cert xs ys)
    (s : Finset F[X]) (close : ∀ p ∈ s, Close k cert.A xs ys p) :
    s.card * (cert.A-(k-1)) ≤
      (n-(k-1))*(degrees (k-1) cert.J cert.Z cert.B cert.B).1 +
        (cert.J-cert.B)*(cert.A-(k-1)) := by
  classical
  obtain ⟨c,nz,vanish⟩ := fixed_interpolant cert.valid cert.degree cert.positive xs ys distinct
  obtain ⟨ne,degree,weight⟩ := bounds c nz
  let d := (jet c).natDegree
  let parts := fun i => s.filter (Regular (jet c) i)
  let tail := s.filter fun p => (jet c).leadingCoeff.eval p = 0
  have cover : s ⊆ ((range d).biUnion parts) ∪ tail := by
    intro p hp
    obtain ⟨deg,t,sz,agree⟩ := close p hp
    have root : plug (jet c) p = 0 := by rw [bridge]; exact vanish p deg t sz agree
    rcases stage _ _ root (fun i hi le => char i hi (le.trans degree)) with h | ⟨i,hi,h⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨hp,h⟩⟩)
  have tailSize : tail.card ≤ cert.J-d := (tailCount _ ne s).trans (weight d)
  have size := (card_le_card cover).trans ((card_union_le _ _).trans
    (add_le_add card_biUnion_le tailSize))
  refine (Nat.mul_le_mul_right _ size).trans ?_
  have h := (numeric cert).1
  have hk := cert.degree
  refine combine (by omega) h.2.2.2.1 h.2.1 (fun i => (parts i).card) d degree ?_
  intro i hi
  apply geom c nz i hi
  intro p hp
  exact ⟨close p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

theorem close_list (cert : Certificate (2^(a+β)) k agr)
    (xs ys : Fin (2^(a+β)) → F) (distinct : Function.Injective xs)
    (char : ∀ i : ℕ, 0 < i → i ≤ cert.B → (i : F) ≠ 0)
    (geom : RegularBound cert xs ys)
    (s : Finset F[X]) (close : ∀ p ∈ s, Close k cert.A xs ys p) :
    s.card ≤ bjListSize a β := by
  exact list_cap cert _ (close_list_numerator cert xs ys distinct char geom s close)

theorem intersection (xs ys : Fin n → F) (distinct : Function.Injective xs)
    {p q : F[X]} (ne : p ≠ q) (dp : p.natDegree < k) (dq : q.natDegree < k)
    (s t : Finset (Fin n)) (sp : ∀ j ∈ s, p.eval (xs j) = ys j)
    (tq : ∀ j ∈ t, q.eval (xs j) = ys j) : (s ∩ t).card ≤ k-1 := by
  classical
  rw [← card_image_of_injective (s ∩ t) distinct]
  refine (card_le_degree_of_subset_roots (p := p-q) ?_).trans
    (natDegree_sub_le _ _ |>.trans (by omega))
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  rw [mem_roots (sub_ne_zero.mpr ne)]
  simp [IsRoot,eval_sub,sp j (mem_inter.mp hj).1,tq j (mem_inter.mp hj).2]

theorem johnson (xs ys : Fin n → F) (distinct : Function.Injective xs)
    (s : Finset F[X]) (close : ∀ p ∈ s, Close k A xs ys p) :
    (s.card * A)^2 ≤ n * (s.card * (A + (s.card - 1)*(k-1))) := by
  classical
  have ex (p : F[X]) (hp : p ∈ s) :
      ∃ t : Finset (Fin n), t.card = A ∧ ∀ j ∈ t, p.eval (xs j) = ys j := by
    obtain ⟨_,u,hu,h⟩ := close p hp
    obtain ⟨t,ht,sz⟩ := exists_subset_card_eq hu
    exact ⟨t,sz,fun j hj => h j (ht hj)⟩
  choose! T size agree using ex
  let v := fun (p : F[X]) (j : Fin n) => if j ∈ T p then (1:ℕ) else 0
  let r := fun j => ∑ p ∈ s, v p j
  have count : ∑ j, r j = s.card * A := by
    unfold r
    rw [sum_comm]
    calc
      _ = ∑ _p ∈ s, A := by
        apply sum_congr rfl
        intro p hp
        simp [v,size p hp]
      _ = _ := by simp
  have row (p : F[X]) (hp : p ∈ s) : ∑ j, v p j * r j ≤ A + (s.card-1)*(k-1) := by
    calc
      _ = ∑ q ∈ s, (T p ∩ T q).card := by
        simp only [r,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro q _
        simp [v,inter_comm]
      _ ≤ _ := by
        rw [← add_sum_erase _ _ hp,inter_self,size p hp]
        apply Nat.add_le_add_left
        rw [← card_erase_of_mem hp, ← smul_eq_mul, ← sum_const]
        apply sum_le_sum
        intro q hq
        obtain ⟨ne,mem⟩ := mem_erase.mp hq
        exact intersection xs ys distinct ne.symm (close p hp).1 (close q mem).1
          _ _ (agree p hp) (agree q mem)
  have second : ∑ j, r j ^ 2 ≤ s.card * (A + (s.card - 1)*(k-1)) := by
    simp_rw [sq]
    conv_lhs =>
      arg 2; ext j; lhs; unfold r
    simp_rw [sum_mul]
    rw [sum_comm]
    simpa using sum_le_sum row
  have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := r)
  rw [count,card_univ,Fintype.card_fin,Nat.cast_id] at cs
  exact cs.trans (Nat.mul_le_mul_left _ second)

/-- The last auxiliary round needs no first-order counting hypothesis. -/
theorem aux_last_list (xs ys : Fin (2^14) → F) (distinct : Function.Injective xs)
    (s : Finset F[X]) (close : ∀ p ∈ s, Close 128 1489 xs ys p) :
    s.card ≤ 163 := by
  have h := johnson xs ys distinct s close
  by_cases e : s.card = 0
  · omega
  rw [mul_pow, sq s.card, mul_assoc, ← mul_assoc (2^14) s.card, mul_comm (2^14) s.card,
    mul_assoc s.card (2^14)] at h
  have := Nat.le_of_mul_le_mul_left h (Nat.pos_of_ne_zero e)
  norm_num at this
  omega


/-- Finite point form of the curve section property. A slice either
contains the entire family or has at most the curve degree many points. -/
def Sections (t : Finset F[X]) (w : ℕ) : Prop :=
  ∀ x y : F, (∀ p ∈ t, p.eval x = y) ∨
    ∀ u : Finset F[X], u ⊆ t → (∀ p ∈ u, p.eval x = y) → u.card ≤ w

theorem incidence (xs ys : Fin n → F) (distinct : Function.Injective xs)
    (ha : A ≤ n) (hk : 1 < k) (s : Finset F[X])
    (close : ∀ p ∈ s, Close k A xs ys p)
    (w : ℕ) (pos : 0 < w) (cut : Sections s w) :
    s.card * (A-(k-1)) ≤ (n-(k-1))*w := by
  classical
  by_cases small : s.card ≤ w
  · rw [mul_comm]
    exact Nat.mul_le_mul (by omega) small
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < s.card by omega)
  let hit := fun (p : F[X]) (j : Fin n) => p.eval (xs j) = ys j
  let common := univ.filter fun j => ∀ r ∈ s, hit r j
  have c : common.card ≤ k-1 := intersection xs ys distinct ne (close p hp).1 (close q hq).1
      common common (fun _ h => (mem_filter.mp h).2 p hp)
        (fun _ h => (mem_filter.mp h).2 q hq) |>.trans' (by simp)
  let v := fun (p : F[X]) (j : Fin n) => if hit p j then (1:ℕ) else 0
  have lower : s.card*A ≤ ∑ j, ∑ r ∈ s, v r j := by
    rw [sum_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro r hr
    obtain ⟨_,t,ht,agree⟩ := close r hr
    simp only [v, ← sum_filter, sum_const,smul_eq_mul,mul_one]
    exact ht.trans (card_le_card (fun j hj => mem_filter.mpr ⟨mem_univ _,agree j hj⟩))
  have upper : ∑ j, ∑ r ∈ s, v r j ≤ n*w + common.card*(s.card-w) := by
    calc
      _ ≤ ∑ j : Fin n, (w + if j ∈ common then s.card-w else 0) := by
        apply sum_le_sum
        intro j _
        simp only [v, ← sum_filter,sum_const,smul_eq_mul,mul_one]
        split
        · exact (card_filter_le _ _).trans (by omega)
        · rename_i hj
          rcases cut (xs j) (ys j) with h|h
          · exact (hj (mem_filter.mpr ⟨mem_univ _,h⟩)).elim
          · exact (h _ (filter_subset _ _) (fun _ hr => (mem_filter.mp hr).2)).trans (by omega)
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp
  by_cases low : A ≤ k-1
  · simp [Nat.sub_eq_zero_of_le low]
  have total := (lower.trans upper).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right (s.card-w) c) (n*w))
  have e : s.card = s.card-w + w := by omega
  have d : n = n-(k-1) + (k-1) := by omega
  have b : A = A-(k-1) + (k-1) := by omega
  nlinarith only [total,congrArg (fun i => i*(k-1)) e,
    congrArg (fun i => i*w) d,congrArg (fun i => s.card*i) b]

/-- Geometry only. Neither a received word nor an agreement threshold
occurs in this property of solutions to a regular differential equation. -/
def CurveCover (q : F[X][X][X]) (k i budget : ℕ) : Prop :=
  ∀ s : Finset F[X], (∀ p ∈ s, p.natDegree < k ∧ Regular q i p) →
    ∃ (r : ℕ) (parts : Fin r → Finset F[X]) (w : Fin r → ℕ),
      (∀ j, parts j ⊆ s ∧ 0 < w j ∧ Sections (parts j) (w j)) ∧
      (∀ p ∈ s, ∃ j, p ∈ parts j) ∧ ∑ j, w j ≤ budget

def Geometry (F : Type) [Field F] (cert : Certificate n k agr) : Prop :=
  ∀ c : Fixed (k-1) cert.A cert.m cert.B cert.J → F, c ≠ 0 →
    ∀ i < (jet c).natDegree,
      CurveCover (jet c) k i (fiber (k-1) cert.J cert.B i)

theorem regular_of_geometry (cert : Certificate n k agr) (xs ys : Fin n → F)
    (distinct : Function.Injective xs) (geom : Geometry F cert) : RegularBound cert xs ys := by
  classical
  intro c nz i hi s h
  obtain ⟨r,parts,w,ok,cover,cost⟩ := geom c nz i hi s
    (fun p hp => ⟨(h p hp).1.1,(h p hp).2⟩)
  have size : s.card ≤ ∑ j, (parts j).card := by
    refine (card_le_card (show s ⊆ univ.biUnion parts from ?_)).trans card_biUnion_le
    intro p hp
    obtain ⟨j,hj⟩ := cover p hp
    exact mem_biUnion.mpr ⟨j,mem_univ _,hj⟩
  refine (Nat.mul_le_mul_right _ size).trans (le_trans ?_ (Nat.mul_le_mul_left _ cost))
  rw [sum_mul,mul_sum]
  exact sum_le_sum fun j _ => incidence xs ys distinct (numeric cert).1.2.1 cert.degree
    _ (fun p hp => (h p ((ok j).1 hp)).1) _ (ok j).2.1 (ok j).2.2

theorem gold_list [CharP F 18446744069414584321]
    (cert : Certificate (2^(a+β)) k agr) (limit : cert.B ≤ 21)
    (xs ys : Fin (2^(a+β)) → F) (distinct : Function.Injective xs)
    (geom : Geometry F cert)
    (s : Finset F[X]) (close : ∀ p ∈ s, Close k cert.A xs ys p) :
    s.card ≤ bjListSize a β := by
  refine close_list cert xs ys distinct ?_ (regular_of_geometry cert xs ys distinct geom) s close
  intro i hi le zero
  exact Nat.not_dvd_of_pos_of_lt hi (show i < 18446744069414584321 by omega)
    ((CharP.cast_eq_zero_iff F 18446744069414584321 i).mp zero)

theorem limits :
    (∀ i, (main13 i).B ≤ 21) ∧ (∀ i, (main14 i).B ≤ 21) ∧
    (∀ i, (key13 i).B ≤ 21) ∧ (∀ i, (key14 i).B ≤ 21) ∧
    (∀ i, (aux14 i).B ≤ 21) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals intro i; fin_cases i <;> decide
end
end FormalProof4FHE.HasteBoots.WhirCounting
