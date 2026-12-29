module
public import FormalProof4FHE.HasteBoots.WhirLine

@[expose] public section

/-! Polynomial challenge paths. For a path of degree δ, replace each
line-certificate coefficient by δ coefficients. A jet of order r costs
δr units, so the original strict dimension inequality scales exactly. -/
namespace FormalProof4FHE.HasteBoots.WhirEtaInterpolation
open WhirInterpolation LiftWhirAndGkr Polynomial Finset
open WhirLine (MatrixP VectorP dot Solution normalize)
noncomputable section
variable {F : Type} [Field F] {n D A m B J Z k δ : ℕ}

def Express (δ D A m B J : ℕ) (α : F) (y : F[X]) (T : ℕ)
    (f : F → F[X] → F[X] → F[X]) : Prop :=
  ∃ c : Local D A m B J → F[X], (∀ i, Weight (δ*i.1.val) T (c i)) ∧
    ∀ (z : F) (p v : F[X]),
    p = C (y.eval z) + (X-C α) * (p.derivative + (X-C α)*v) →
    (X-C α)^m ∣ f z p v - ∑ i, C ((c i).eval z) * basis α p v i

variable {α : F} {y : F[X]} {T : ℕ}

theorem zero_mod {f : F → F[X] → F[X] → F[X]} (h : ∀ z p v, (X-C α)^m ∣ f z p v) :
    Express δ D A m B J α y T f := by
  refine ⟨fun _ => 0, by simp [Weight], fun z p v _ => ?_⟩
  simpa using h z p v

theorem one_basis (i : Local D A m B J) :
    Express δ D A m B J α y (δ*i.1.val) (fun _ p v => basis α p v i) := by
  classical
  refine ⟨fun j => if i = j then 1 else 0, ?_, fun z p v _ => ?_⟩
  · intro j
    by_cases he : i = j <;> simp [Weight, he]
  · simp [apply_ite (eval z), apply_ite C]

theorem combine {I : Type} (u : Finset I) (c : I → F[X]) (d : I → ℕ)
    (f : I → F → F[X] → F[X] → F[X])
    (h : ∀ i ∈ u, Express δ D A m B J α y (d i) (f i))
    (hc : ∀ i ∈ u, (c i).natDegree + d i ≤ T) :
    Express δ D A m B J α y T (fun z p v => ∑ i ∈ u, C ((c i).eval z) * f i z p v) := by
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

theorem Express.change {f g : F → F[X] → F[X] → F[X]} (h : Express δ D A m B J α y T f)
    (eq : ∀ (z : F) (p v : F[X]), p = C (y.eval z) + (X-C α) * (p.derivative + (X-C α)*v) →
      g z p v = f z p v) : Express δ D A m B J α y T g := by
  obtain ⟨c,deg,hc⟩ := h
  exact ⟨c,deg,fun z p v hp => by rw [eq z p v hp]; exact hc z p v hp⟩

theorem block (t s a : ℕ) (ht : t ≤ J) (ha : a ≤ min t s)
    (lo : t-B ≤ a) (cut : s+(D-1)*t < m*A) :
    Express δ D A m B J α y (δ*t) (fun _ p v =>
      (X-C α)^s * (p.derivative + (X-C α)*v)^a * p.derivative^(t-a)) := by
  by_cases hs : s < m
  · by_cases width : m-s ≤ min t s + 1 - (t-B)
    · let f := fun j : ℕ => fun (_ : F) => fun p v : F[X] =>
        (X-C α)^s * ((X-C α)*v)^j * p.derivative^(t-j)
      have hf (j : ℕ) (_ : j ∈ range (a+1)) : Express δ D A m B J α y (δ*t) (f j) := by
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
      apply (combine (range (a+1)) (fun j => C (a.choose j : F)) (fun _ => δ*t) f hf (by simp)).change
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
    (h : ∀ j ≤ x, Express δ D A m B J α y (d j) (fun _ p v => f p v ^ j * g p v))
    (bounds : ∀ j ≤ x, (x-j)*u.natDegree + d j ≤ T) :
    Express δ D A m B J α y T (fun z p v => (f p v + C (u.eval z))^x * g p v) := by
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

theorem monomial (hy : y.natDegree ≤ δ) (hD : 0 < D) (x a b : ℕ) (hb : b ≤ B) (ht : a+b ≤ J)
    (hx : x+D*(a+b) < m*A+b) :
    Express δ D A m B J α y (δ*(a+b)) (fun _ p _ => X^x * p^a * p.derivative^b) := by
  have inside (u : ℕ) (hu : u ≤ x) (j : ℕ) (hj : j ≤ a) :
      Express δ D A m B J α y (δ*(j+b)) (fun _ p v =>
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
      Express δ D A m B J α y (δ*(a+b)) (fun _ p _ => (X-C α)^u * (p^a * p.derivative^b)) := by
    apply (translate a y (fun j => δ*(j+b)) (fun p v => (X-C α) * (p.derivative + (X-C α)*v))
      (fun p _ => (X-C α)^u * p.derivative^b) (inside u hu) (T := δ*(a+b)) (by
        intro j hj
        refine Nat.add_le_add_right (Nat.mul_le_mul_left (a-j) hy) _ |>.trans ?_
        rw [Nat.mul_comm (a-j), ← Nat.mul_add, ← Nat.add_assoc, Nat.sub_add_cancel hj])).change
    intro z p v hp
    rw [add_comm _ (C (y.eval z)), ← hp]
    ring
  apply (translate x (C α) (fun _ => δ*(a+b)) (fun _ _ => X-C α) (fun p _ => p^a * p.derivative^b) outer (T := δ*(a+b)) (by simp)).change
  intro _ p v _
  rw [eval_C, sub_add_cancel, mul_assoc]



theorem weighted_term (hy : y.natDegree ≤ δ) (hD : 0 < D) (i : Fixed D A m B J) :
    Express δ D A m B J α y (δ*i.1.val) (fun _ p _ => term i (1 : F) 1 p) := by
  obtain ⟨⟨t,ht⟩,⟨⟨b,hb⟩,⟨x,hx⟩⟩,j⟩ := i
  change b < min t B + 1 at hb
  change x < m*A+b-D*t at hx
  have he := (monomial (α := α) (y := y) (A := A) (m := m) (B := B) (J := J)
    hy hD x (t-b) b (by omega) (by omega) (by rw [Nat.sub_add_cancel (by omega)]; omega))
  rw [Nat.sub_add_cancel (by omega)] at he
  apply he.change
  intro _ p v _
  simp [term]

def width (δ Z t : ℕ) := height Z t * δ

theorem scale (J : ℕ) (f : ℕ → ℕ) : total J f (width δ Z) = total J f (height Z) * δ := by
  simp only [total,width,sum_mul,mul_assoc]

theorem kernel (pos : 0 < δ) (cert : bjPropC2CertValid n k A m B J Z = true)
    (L : (Source (k-1) A m B J (width δ Z) → F) →ₗ[F] (Constraints n (k-1) A m B J (width δ Z) → F)) :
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
  rw [scale,scale,← mul_assoc] at le
  exact (Nat.not_lt_of_ge le) (Nat.mul_lt_mul_of_pos_right hc.2.2.2 pos)

def pack (c : Source D A m B J (width δ Z) → F) : VectorP F D A m B J :=
  fun i => ∑ q : Fin (width δ Z i.1.val), C (c ⟨i.1,i.2.1,q⟩) * X^q.val

theorem pack_ne (c : Source D A m B J (width δ Z) → F) (hc : c ≠ 0) : pack c ≠ 0 := by
  intro he
  apply hc
  funext i
  obtain ⟨t,u,q⟩ := i
  have eq := congrArg (fun p : F[X] => p.coeff q.val)
    (congrFun he (⟨t,u,0⟩ : Fixed D A m B J))
  simp only [pack, finsetSum_coeff, coeff_C_mul_X_pow, Pi.zero_apply, coeff_zero] at eq
  rw [sum_eq_single q] at eq
  · simpa using eq
  · intro j _ hj
    exact ite_eq_right (fun h => hj (Fin.ext h.symm))
  · simp

theorem pack_weight (c : Source D A m B J (width δ Z) → F) (i : Fixed D A m B J) :
    Weight (δ*i.1.val) (δ*Z+(δ-1)) (pack c i) := by
  apply weight_sum
  intro q _ _
  apply le_trans (Nat.add_le_add_right natDegree_mul_le _)
  rw [natDegree_C, natDegree_X_pow]
  have h := q.isLt
  unfold width height at h
  simp only [Nat.sub_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm Z, Nat.mul_comm i.1.val] at h
  omega

def system (δ : ℕ) (d : MatrixP F n D A m B J) (Z : ℕ) :
    (Source D A m B J (width δ Z) → F) →ₗ[F] (Constraints n D A m B J (width δ Z) → F) where
  toFun c h := (dot d (pack c) h.1 ⟨h.2.1,h.2.2.1⟩).coeff h.2.2.2.val
  map_add' a b := by
    funext h
    simp only [dot, pack, Pi.add_apply, map_add, add_mul, sum_add_distrib, coeff_add]
  map_smul' a b := by
    funext h
    simp only [dot, pack, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← mul_sum, coeff_C_mul]
    rfl

theorem solution (pos : 0 < δ) (cert : bjPropC2CertValid n k A m B J Z = true)
    (d : MatrixP F n (k-1) A m B J) (deg : ∀ j i r, Weight (δ*r.1.val) (δ*i.1.val) (d j i r)) :
    ∃ p, Solution d (δ*Z+(δ-1)) p := by
  obtain ⟨c,hc,he⟩ := kernel pos cert (system δ d Z)
  refine ⟨pack c, pack_ne c hc, fun i h => by
    have le := Nat.mul_le_mul_right i.1.val pos
    have := pack_weight c i h
    omega, ?_⟩
  intro j r
  have hw : Weight (δ*r.1.val) (δ*Z+(δ-1)) (dot d (pack c) j r) := by
    apply weight_sum
    intro i _ hn
    have h1 := pack_weight c i (left_ne_zero_of_mul hn)
    have h2 := deg j i r (right_ne_zero_of_mul hn)
    have h3 := natDegree_mul_le (p := pack c i) (q := d j i r)
    omega
  by_contra hz
  apply hz
  ext l
  rw [coeff_zero]
  by_cases hl : l < width δ Z r.1.val
  · exact congrFun he (j,⟨r.1,r.2,⟨l,hl⟩⟩)
  · have := hw hz
    unfold width height at hl
    rw [Nat.sub_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm Z, Nat.mul_comm r.1.val] at hl
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem interpolant (pos : 0 < δ) (cert : bjPropC2CertValid n k A m B J Z = true)
    (hk : 1 < k) (hm : 0 < m*A) (xs : Fin n → F) (ys : Fin n → F[X])
    (distinct : Function.Injective xs) (line : ∀ j, (ys j).natDegree ≤ δ) :
    ∃ q : VectorP F (k-1) A m B J,
      (∀ i, Weight i.1.val (δ*Z+(δ-1)) (q i)) ∧
      ∀ z : F, (fun i => (q i).eval z) ≠ 0 ∧
      ∀ (p : F[X]) (_ : p.natDegree < k) (s : Finset (Fin n)), A ≤ s.card →
        (∀ j ∈ s, p.eval (xs j) = (ys j).eval z) →
          specialize (fun i => (q i).eval z) 1 p = 0 := by
  classical
  have hd : 0 < k-1 := by omega
  have hex (j : Fin n) (i : Fixed (k-1) A m B J) :=
    weighted_term (α := xs j) (line j) hd i
  unfold Express at hex
  choose d h using hex
  obtain ⟨u,hu⟩ := solution pos cert d (fun j i => (h j i).1)
  obtain ⟨q,hq,nz⟩ := normalize d u hu
  refine ⟨q,hq.2.1,fun z => ⟨nz z,?_⟩⟩
  intro p deg s hsize agree
  let c := fun i => (q i).eval z
  apply specialize_zero hd hm c 1 p (by omega) (s.image xs)
    (by rw [card_image_of_injective _ distinct]; exact hsize)
  intro a ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv⟩ := remainder p (xs j)
  rw [agree j hj] at hv
  have eq (r : Local (k-1) A m B J) : ∑ i, c i * (d j i r).eval z = 0 := by
    simpa only [c, dot, eval_finsetSum, eval_mul, eval_zero] using
      congrArg (eval z) (hq.2.2 j r)
  have both : (X-C (xs j))^m ∣
      ∑ i, C (c i) * (term i 1 1 p - ∑ r, C ((d j i r).eval z) * basis (xs j) p v r) :=
    Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right ((h j i).2 z p v hv) _
  simp only [mul_sub, mul_sum, sum_sub_distrib] at both
  have cancel : (∑ i, ∑ r, C (c i) * (C ((d j i r).eval z) * basis (xs j) p v r)) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro r _
    simp only [← mul_assoc, ← map_mul, ← sum_mul, ← map_sum, eq, map_zero, zero_mul]
  rw [cancel, sub_zero] at both
  simpa only [specialize, term, one_pow, mul_one, map_one, one_mul, ← mul_assoc] using both

theorem quartic_interpolant (cert : bjPropC2CertValid n k A m B J Z = true)
    (hk : 1 < k) (hm : 0 < m*A) (xs : Fin n → F) (ys : Fin n → F[X])
    (distinct : Function.Injective xs) (line : ∀ j, (ys j).natDegree ≤ 4) :
    ∃ q : VectorP F (k-1) A m B J,
      (∀ i, Weight i.1.val (4*Z+3) (q i)) ∧
      ∀ z : F, (fun i => (q i).eval z) ≠ 0 ∧
      ∀ (p : F[X]) (_ : p.natDegree < k) (s : Finset (Fin n)), A ≤ s.card →
        (∀ j ∈ s, p.eval (xs j) = (ys j).eval z) →
          specialize (fun i => (q i).eval z) 1 p = 0 := by
  exact interpolant (by decide : 0 < 4) cert hk hm xs ys distinct line

end
end FormalProof4FHE.HasteBoots.WhirEtaInterpolation
