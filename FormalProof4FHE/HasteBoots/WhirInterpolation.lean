module
public import FormalProof4FHE.HasteBoots.LiftWhirAndGkr
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

namespace FormalProof4FHE.HasteBoots.WhirInterpolation
open LiftWhirAndGkr WhirParameters
open Finset

/-! Translate the executable first-order certificate of ePrint 2026/2056,
Proposition C.2, to exact finite sums and kernel dimensions. -/
def cols (D A m B t : ℕ) := ∑ b ∈ range (min t B + 1), (m*A + b - D*t)

def row (D A m B t s : ℕ) :=
  if s + (D-1)*t < m*A then min (m-s) (min t s + 1 - (t-B)) else 0

def rows (D A m B t : ℕ) := ∑ s ∈ range m, row D A m B t s

theorem cols_eq (D A m B t : ℕ) : bjNcoefAt D A m B t = cols D A m B t := by
  unfold bjNcoefAt cols
  dsimp only
  split
  · rename_i h
    have term (b : ℕ) : m*A+b-D*t = m*A-D*t+b := by omega
    simp only [term]
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_range_id, Nat.add_sub_cancel,
      Nat.mul_comm (min t B + 1) (min t B)]
  · have loop (c acc : ℕ) : bjNcoefAt.go D A m t c acc =
        acc + ∑ b ∈ range (c+1), (m*A+b-D*t) := by
      induction c generalizing acc with
      | zero => simp [bjNcoefAt.go]
      | succ c ih =>
        rw [bjNcoefAt.go, ih, sum_range_succ _ (c+1)]
        omega
    rw [loop, zero_add]

theorem rows_eq (D A m B t : ℕ) : bjRlocAt D A m B t = rows D A m B t := by
  have loop (k acc : ℕ) : bjRlocAt.go D A m B t k acc =
      acc + ∑ s ∈ range k, row D A m B t s := by
    induction k generalizing acc with
    | zero => simp [bjRlocAt.go]
    | succ k ih =>
      rw [bjRlocAt.go, ih, sum_range_succ]
      unfold row
      dsimp only
      split_ifs <;> omega
  unfold bjRlocAt rows
  rw [loop, zero_add]

def total (J : ℕ) (f w : ℕ → ℕ) := ∑ t ∈ range (J+1), f t * w t
def height (Z t : ℕ) := Z + 1 - t

theorem check (n A m B Z D J u v l r : ℕ) :
    bjPropC2CertValid.go n A m B Z D J u v l r = true ↔
      D < goldilocksPrime ∧ B < goldilocksPrime ∧
      n * (v + total J (rows D A m B) (fun _ => 1)) <
        u + total J (cols D A m B) (fun _ => 1) ∧
      n * (r + total J (rows D A m B) (height Z)) <
        l + total J (cols D A m B) (height Z) := by
  induction J generalizing u v l r with
  | zero =>
    simp [bjPropC2CertValid.go, total, height, cols_eq, rows_eq, and_assoc]
  | succ j ih =>
    have h : (if Z ≥ j+1 then Z-(j+1)+1 else 0) = height Z (j+1) := by
      unfold height
      split <;> omega
    rw [bjPropC2CertValid.go, ih]
    simp only [cols_eq, rows_eq, h, total, sum_range_succ _ (j+1), mul_one]
    simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]


abbrev Source (D A m B J : ℕ) (w : ℕ → ℕ) :=
  Σ t : Fin (J+1), (Σ b : Fin (min t.val B + 1), Fin (m*A+b.val-D*t.val)) × Fin (w t.val)

abbrev Constraints (n D A m B J : ℕ) (w : ℕ → ℕ) :=
  Fin n × (Σ t : Fin (J+1), (Σ s : Fin m, Fin (row D A m B t.val s.val)) × Fin (w t.val))

theorem source_count (D A m B J : ℕ) (w : ℕ → ℕ) :
    Fintype.card (Source D A m B J w) = total J (cols D A m B) w := by
  simp only [Source, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, total, cols]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range]

theorem constraint_count (n D A m B J : ℕ) (w : ℕ → ℕ) :
    Fintype.card (Constraints n D A m B J w) = n * total J (rows D A m B) w := by
  simp only [Constraints, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, total, rows]
  rw [← Fin.sum_univ_eq_sum_range]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range]

variable {F : Type} [Field F] {n k A m B J Z : ℕ}

theorem kernel (cert : bjPropC2CertValid n k A m B J Z = true)
    (w : ℕ → ℕ) (mode : w = (fun _ => 1) ∨ w = height Z)
    (L : (Source (k-1) A m B J w → F) →ₗ[F] (Constraints n (k-1) A m B J w → F)) :
    ∃ c, c ≠ 0 ∧ L c = 0 := by
  have hc := (check n A m B Z (k-1) J 0 0 0 0).mp cert
  simp only [zero_add] at hc
  by_contra! h
  have inj : Function.Injective L := by
    intro x y he
    by_contra hn
    exact h (x-y) (sub_ne_zero.mpr hn) (by rw [map_sub, he, sub_self])
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    source_count, constraint_count] at le
  rcases mode with rfl | rfl
  · exact (not_lt_of_ge le) hc.2.2.1
  · exact (not_lt_of_ge le) hc.2.2.2

open Polynomial
variable {D : ℕ} {w : ℕ → ℕ}

noncomputable def term (i : Source D A m B J w) (c z : F) (p : F[X]) : F[X] :=
  C (c * z^i.2.2.val) * X^i.2.1.2.val * p^(i.1.val - i.2.1.1.val) *
    p.derivative^i.2.1.1.val

theorem term_degree (hD : 0 < D) (i : Source D A m B J w)
    (c z : F) (p : F[X]) (deg : p.natDegree ≤ D) :
    (term i c z p).natDegree < m*A := by
  obtain ⟨⟨t,ht⟩,⟨⟨b,hb⟩,⟨x,hx⟩⟩,j⟩ := i
  change b < min t B + 1 at hb
  change x < m*A+b-D*t at hx
  have hbt : b ≤ t := by omega
  have hd := (natDegree_derivative_le p).trans (Nat.sub_le_sub_right deg 1)
  have first : (C (c*z^j.val) * X^x : F[X]).natDegree ≤ x :=
    natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_pow, zero_add])
  have second : (C (c*z^j.val) * X^x * p^(t-b)).natDegree ≤ x + (t-b)*D := by
    apply natDegree_mul_le.trans
    rw [natDegree_pow]
    exact Nat.add_le_add first (Nat.mul_le_mul_left _ deg)
  refine lt_of_le_of_lt natDegree_mul_le ?_
  rw [natDegree_pow]
  apply lt_of_le_of_lt (Nat.add_le_add second (Nat.mul_le_mul_left b hd))
  rw [Nat.sub_mul, Nat.mul_sub, mul_one]
  have h1 := Nat.mul_le_mul_right D hbt
  have h2 : b ≤ b*D := Nat.le_mul_of_pos_right b hD
  rw [Nat.mul_comm D t] at hx
  omega

noncomputable def specialize (c : Source D A m B J w → F) (z : F) (p : F[X]) : F[X] :=
  ∑ i, term i (c i) z p

theorem vanish (q : F[X]) (points : Finset F)
    (small : q.natDegree < m * points.card)
    (roots : ∀ a ∈ points, (X - C a)^m ∣ q) : q = 0 := by
  classical
  by_contra hn
  apply (not_le_of_gt small)
  calc
    m * points.card = ∑ _a ∈ points, m := by simp [Nat.mul_comm]
    _ ≤ ∑ a ∈ points, q.roots.count a := sum_le_sum fun a ha => by
      rw [count_roots]
      exact (le_rootMultiplicity_iff hn).mpr (roots a ha)
    _ ≤ ∑ a ∈ points ∪ q.roots.toFinset, q.roots.count a :=
      sum_le_sum_of_subset (subset_union_left)
    _ = q.roots.card := Multiset.sum_count_eq_card (fun _ ha =>
      mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := card_roots' q

theorem specialize_zero (hD : 0 < D) (hm : 0 < m*A) (c : Source D A m B J w → F)
    (z : F) (p : F[X]) (deg : p.natDegree ≤ D) (points : Finset F)
    (close : A ≤ points.card)
    (localDvd : ∀ a ∈ points, (X - C a)^m ∣ specialize c z p) :
    specialize c z p = 0 := by
  apply vanish _ points _ localDvd
  apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := m*A-1) ?_)
  · exact lt_of_lt_of_le (by omega : m*A-1 < m*A) (Nat.mul_le_mul_left _ close)
  · intro i _
    exact Nat.le_sub_one_of_lt (term_degree hD i _ z p deg)

/-- For a fixed received symbol y at α write P = y + T (P' + T V).
This is characteristic independent. -/
theorem remainder (p : F[X]) (α : F) :
    ∃ v : F[X], p = C (p.eval α) + (X - C α) * (p.derivative + (X - C α) * v) := by
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := α)
  have hd := congrArg derivative hq
  simp only [map_sub, derivative_C, sub_zero, derivative_mul, derivative_X, one_mul] at hd
  refine ⟨-q.derivative, ?_⟩
  rw [hd]
  linear_combination hq

abbrev Local (D A m B J : ℕ) :=
  Σ t : Fin (J+1), Σ s : Fin m, Fin (row D A m B t.val s.val)

noncomputable def basis (α : F) (p v : F[X]) (i : Local D A m B J) : F[X] :=
  let t := i.1.val
  let s := i.2.1.val
  let j := i.2.2.val
  let T := X - C α
  if m-s ≤ min t s + 1 - (t-B) then
    T^s * (T*v)^j * p.derivative^(t-j)
  else
    let a := (t-B)+j
    T^s * (p.derivative + T*v)^a * p.derivative^(t-a)

/-- Bound the challenge degree together with the output jet degree. -/
def Weight (r T : ℕ) (q : F[X]) : Prop := q ≠ 0 → q.natDegree + r ≤ T

theorem weight_sum {I : Type} (s : Finset I) (f : I → F[X]) {r T : ℕ}
    (h : ∀ i ∈ s, Weight r T (f i)) : Weight r T (∑ i ∈ s, f i) := by
  intro hn
  obtain ⟨i,hi,ne⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hr := h i hi ne
  have le : (∑ i ∈ s, f i).natDegree ≤ T-r := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    by_cases hz : f j = 0
    · simp [hz]
    have := h j hj hz
    omega
  omega

/-- One polynomial vector works at every challenge value z. -/
def Express (D A m B J : ℕ) (α : F) (y : F[X]) (T : ℕ)
    (f : F → F[X] → F[X] → F[X]) : Prop :=
  ∃ c : Local D A m B J → F[X], (∀ i, Weight i.1.val T (c i)) ∧
    ∀ (z : F) (p v : F[X]),
    p = C (y.eval z) + (X-C α) * (p.derivative + (X-C α)*v) →
    (X-C α)^m ∣ f z p v - ∑ i, C ((c i).eval z) * basis α p v i

variable {α : F} {y : F[X]} {T : ℕ}

theorem zero_mod {f : F → F[X] → F[X] → F[X]} (h : ∀ z p v, (X-C α)^m ∣ f z p v) :
    Express D A m B J α y T f := by
  refine ⟨fun _ => 0, by simp [Weight], fun z p v _ => ?_⟩
  simpa using h z p v

theorem one_basis (i : Local D A m B J) :
    Express D A m B J α y i.1.val (fun _ p v => basis α p v i) := by
  classical
  refine ⟨fun j => if i = j then 1 else 0, ?_, fun z p v _ => ?_⟩
  · intro j
    by_cases he : i = j <;> simp [Weight, he]
  · simp [apply_ite (eval z), apply_ite C]

theorem combine {I : Type} (u : Finset I) (c : I → F[X]) (d : I → ℕ)
    (f : I → F → F[X] → F[X] → F[X])
    (h : ∀ i ∈ u, Express D A m B J α y (d i) (f i))
    (hc : ∀ i ∈ u, (c i).natDegree + d i ≤ T) :
    Express D A m B J α y T (fun z p v => ∑ i ∈ u, C ((c i).eval z) * f i z p v) := by
  classical
  unfold Express at h
  choose! e he using h
  refine ⟨fun j => ∑ i ∈ u, c i * e i j, ?_, fun z p v hp => ?_⟩
  · intro j
    apply weight_sum
    intro i hi hn
    have h1 := (he i hi).1 j (right_ne_zero_of_mul hn)
    have h2 := hc i hi
    have h3 := natDegree_mul_le (p := c i) (q := e i j)
    omega
  · simp only [eval_finsetSum, eval_mul, map_sum, map_mul, sum_mul]
    rw [sum_comm, ← sum_sub_distrib]
    apply Finset.dvd_sum
    intro i hi
    simpa only [mul_sub, mul_sum, mul_assoc] using
      dvd_mul_of_dvd_right ((he i hi).2 z p v hp) (C ((c i).eval z))

theorem Express.change {f g : F → F[X] → F[X] → F[X]} (h : Express D A m B J α y T f)
    (eq : ∀ (z : F) (p v : F[X]), p = C (y.eval z) + (X-C α) * (p.derivative + (X-C α)*v) →
      g z p v = f z p v) : Express D A m B J α y T g := by
  obtain ⟨c,deg,hc⟩ := h
  exact ⟨c,deg,fun z p v hp => by rw [eq z p v hp]; exact hc z p v hp⟩

theorem block (t s a : ℕ) (ht : t ≤ J) (ha : a ≤ min t s)
    (lo : t-B ≤ a) (cut : s+(D-1)*t < m*A) :
    Express D A m B J α y t (fun _ p v =>
      (X-C α)^s * (p.derivative + (X-C α)*v)^a * p.derivative^(t-a)) := by
  by_cases hs : s < m
  · by_cases width : m-s ≤ min t s + 1 - (t-B)
    · let f := fun j : ℕ => fun (_ : F) => fun p v : F[X] =>
        (X-C α)^s * ((X-C α)*v)^j * p.derivative^(t-j)
      have hf (j : ℕ) (_ : j ∈ range (a+1)) : Express D A m B J α y t (f j) := by
        by_cases hj : j < m-s
        · let i : Local D A m B J := ⟨⟨t,by omega⟩,⟨s,hs⟩,⟨j,by
            change j < row D A m B t s
            simpa [row, cut, min_eq_left width] using hj⟩⟩
          apply (one_basis (α := α) (y := y) i).change
          intro _ p v _
          simp [f, basis, i, width]
        · apply zero_mod
          intro _ p v
          unfold f
          rw [mul_pow, ← mul_assoc, ← pow_add]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
      apply (combine (range (a+1)) (fun j => C (a.choose j : F)) (fun _ => t) f hf (by simp)).change
      intro _ p v _
      rw [add_comm p.derivative, add_pow, mul_sum, sum_mul]
      apply sum_congr rfl
      intro j hj
      have hja := mem_range.mp hj
      unfold f
      rw [show t-j = (a-j)+(t-a) by omega, pow_add, eval_C, map_natCast]
      ring
    · let i : Local D A m B J := ⟨⟨t,by omega⟩,⟨s,hs⟩,⟨a-(t-B),by
        change a-(t-B) < row D A m B t s
        rw [row, ite_eq_left cut, min_eq_right (by omega)]
        omega⟩⟩
      apply (one_basis (α := α) (y := y) i).change
      intro _ p v _
      simp [basis, i, width, Nat.add_sub_of_le lo]
  · apply zero_mod
    intro _ p v
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _

theorem translate (x : ℕ) (u : F[X]) (d : ℕ → ℕ) (f g : F[X] → F[X] → F[X])
    (h : ∀ j ≤ x, Express D A m B J α y (d j) (fun _ p v => f p v ^ j * g p v))
    (bounds : ∀ j ≤ x, (x-j)*u.natDegree + d j ≤ T) :
    Express D A m B J α y T (fun z p v => (f p v + C (u.eval z))^x * g p v) := by
  apply (combine (range (x+1)) (fun j => u^(x-j) * C (x.choose j : F)) d
    (fun j _ p v => f p v ^ j * g p v)
    (fun j hj => h j (Nat.le_of_lt_succ (mem_range.mp hj))) (T := T) ?_).change
  · intro z p v _
    rw [add_pow, sum_mul]
    apply sum_congr rfl
    intro j _
    rw [eval_mul, eval_pow, eval_C, map_mul, map_pow, map_natCast]
    ring
  · intro j hj
    apply le_trans (Nat.add_le_add_right natDegree_mul_le _)
    rw [natDegree_pow, natDegree_C, add_zero]
    exact bounds j (Nat.le_of_lt_succ (mem_range.mp hj))

theorem monomial (hy : y.natDegree ≤ 1) (hD : 0 < D) (x a b : ℕ) (hb : b ≤ B) (ht : a+b ≤ J)
    (hx : x+D*(a+b) < m*A+b) :
    Express D A m B J α y (a+b) (fun _ p _ => X^x * p^a * p.derivative^b) := by
  have inside (u : ℕ) (hu : u ≤ x) (j : ℕ) (hj : j ≤ a) :
      Express D A m B J α y (j+b) (fun _ p v =>
        ((X-C α) * (p.derivative + (X-C α)*v))^j * ((X-C α)^u * p.derivative^b)) := by
    have hcut : u+j+(D-1)*(j+b) < m*A := by
      have le := Nat.mul_le_mul_left D (show j+b ≤ a+b by omega)
      have h1 := Nat.mul_le_mul_right (j+b) hD
      rw [Nat.sub_mul, one_mul]
      omega
    apply (block (α := α) (y := y) (D := D) (B := B) (J := J)
      (j+b) (u+j) j (by omega) (by omega) (by omega) hcut).change
    intro _ p v _
    rw [mul_pow, pow_add, Nat.add_sub_cancel_left]
    ring
  have outer (u : ℕ) (hu : u ≤ x) :
      Express D A m B J α y (a+b) (fun _ p _ => (X-C α)^u * (p^a * p.derivative^b)) := by
    apply (translate a y (fun j => j+b) (fun p v => (X-C α) * (p.derivative + (X-C α)*v))
      (fun p _ => (X-C α)^u * p.derivative^b) (inside u hu) (T := a+b) (by
        intro j hj
        have h := Nat.mul_le_mul_left (a-j) hy
        rw [mul_one] at h
        omega)).change
    intro z p v hp
    rw [add_comm _ (C (y.eval z)), ← hp]
    ring
  apply (translate x (C α) (fun _ => a+b) (fun _ _ => X-C α) (fun p _ => p^a * p.derivative^b) outer (T := a+b) (by simp)).change
  intro _ p v _
  rw [eval_C, sub_add_cancel, mul_assoc]

abbrev Fixed (D A m B J : ℕ) := Source D A m B J (fun _ => 1)

theorem weighted_term (hy : y.natDegree ≤ 1) (hD : 0 < D) (i : Fixed D A m B J) :
    Express D A m B J α y i.1.val (fun _ p _ => term i (1 : F) 1 p) := by
  obtain ⟨⟨t,ht⟩,⟨⟨b,hb⟩,⟨x,hx⟩⟩,j⟩ := i
  change b < min t B + 1 at hb
  change x < m*A+b-D*t at hx
  have he := (monomial (α := α) (y := y) (A := A) (m := m) (B := B) (J := J)
    hy hD x (t-b) b (by omega) (by omega) (by rw [Nat.sub_add_cancel (by omega)]; omega))
  rw [Nat.sub_add_cancel (by omega)] at he
  apply he.change
  intro _ p v _
  simp [term]

theorem fixed_term (hD : 0 < D) (i : Fixed D A m B J) (y : F) :
    ∃ c : Local D A m B J → F, ∀ p v : F[X],
    p = C y + (X-C α) * (p.derivative + (X-C α)*v) →
    (X-C α)^m ∣ term i 1 1 p - ∑ j, C (c j) * basis α p v j := by
  obtain ⟨d,_,hd⟩ := weighted_term (α := α) (y := C y) (by simp) hD i
  exact ⟨fun j => (d j).eval 0, fun p v hp => hd 0 p v (by simpa using hp)⟩

/-- For every received word over an arbitrary field, construct a nonzero
vector of derivative-weighted monomial coefficients annihilating every
degree-bounded polynomial that agrees at A or more distinct positions. -/
theorem fixed_interpolant (cert : bjPropC2CertValid n k A m B J Z = true)
    (hk : 1 < k) (hm : 0 < m*A) (xs ys : Fin n → F) (distinct : Function.Injective xs) :
    ∃ c : Fixed (k-1) A m B J → F, c ≠ 0 ∧
      ∀ (p : F[X]) (_ : p.natDegree < k) (s : Finset (Fin n)), A ≤ s.card →
        (∀ j ∈ s, p.eval (xs j) = ys j) → specialize c 1 p = 0 := by
  classical
  have hd : 0 < k-1 := by omega
  have hex (j : Fin n) (i : Fixed (k-1) A m B J) :=
    fixed_term (α := xs j) hd i (ys j)
  choose d hdvd using hex
  let L : (Fixed (k-1) A m B J → F) →ₗ[F] (Constraints n (k-1) A m B J (fun _ => 1) → F) :=
    { toFun := fun c h => ∑ i, c i * d h.1 i ⟨h.2.1,h.2.2.1⟩
      map_add' := by intro a b; funext h; simp [add_mul, sum_add_distrib]
      map_smul' := by intro a b; funext h; simp [mul_sum, mul_assoc] }
  obtain ⟨c,hc,hL⟩ := kernel cert _ (Or.inl rfl) L
  refine ⟨c,hc,?_⟩
  intro p deg s hsize agree
  apply specialize_zero hd hm c 1 p (by omega) (s.image xs)
    (by rw [card_image_of_injective _ distinct]; exact hsize)
  intro a ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv⟩ := remainder p (xs j)
  rw [agree j hj] at hv
  have eq (r : Local (k-1) A m B J) : ∑ i, c i * d j i r = 0 :=
    congrFun hL (j,⟨r.1,r.2,0⟩)
  have both : (X-C (xs j))^m ∣
      ∑ i, C (c i) * (term i 1 1 p - ∑ r, C (d j i r) * basis (xs j) p v r) :=
    Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hdvd j i p v hv) _
  simp only [mul_sub, mul_sum, sum_sub_distrib] at both
  have cancel : (∑ i, ∑ r, C (c i) * (C (d j i r) * basis (xs j) p v r)) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro r _
    simp only [← mul_assoc, ← map_mul, ← sum_mul, ← map_sum, eq, map_zero, zero_mul]
  rw [cancel, sub_zero] at both
  simpa only [specialize, term, one_pow, mul_one, map_one, one_mul, ← mul_assoc] using both

end FormalProof4FHE.HasteBoots.WhirInterpolation
