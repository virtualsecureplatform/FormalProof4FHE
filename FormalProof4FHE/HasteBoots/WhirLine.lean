module
public import FormalProof4FHE.HasteBoots.WhirInterpolation

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLine
open WhirInterpolation LiftWhirAndGkr Polynomial Finset

noncomputable section
variable {F : Type} [Field F] {n D A m B J Z k : ℕ}

abbrev VectorP (F : Type) [Field F] (D A m B J : ℕ) := Fixed D A m B J → F[X]
abbrev MatrixP (F : Type) [Field F] (n D A m B J : ℕ) :=
  Fin n → Fixed D A m B J → Local D A m B J → F[X]

def pack (c : Source D A m B J (height Z) → F) : VectorP F D A m B J :=
  fun i => ∑ q : Fin (height Z i.1.val), C (c ⟨i.1,i.2.1,q⟩) * X^q.val

theorem pack_ne (c : Source D A m B J (height Z) → F) (hc : c ≠ 0) : pack c ≠ 0 := by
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

theorem pack_weight (c : Source D A m B J (height Z) → F) (i : Fixed D A m B J) :
    Weight i.1.val Z (pack c i) := by
  apply weight_sum
  intro q _ _
  apply le_trans (Nat.add_le_add_right natDegree_mul_le _)
  rw [natDegree_C, natDegree_X_pow]
  have h := q.isLt
  unfold height at h
  omega

def dot (d : MatrixP F n D A m B J) (p : VectorP F D A m B J)
    (j : Fin n) (r : Local D A m B J) : F[X] := ∑ i, p i * d j i r

def system (d : MatrixP F n D A m B J) (Z : ℕ) :
    (Source D A m B J (height Z) → F) →ₗ[F] (Constraints n D A m B J (height Z) → F) where
  toFun c h := (dot d (pack c) h.1 ⟨h.2.1,h.2.2.1⟩).coeff h.2.2.2.val
  map_add' a b := by
    funext h
    simp only [dot, pack, Pi.add_apply, map_add, add_mul, sum_add_distrib, coeff_add]
  map_smul' a b := by
    funext h
    simp only [dot, pack, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← mul_sum]
    rw [← smul_eq_C_mul, coeff_smul]
    rfl

def Solution (d : MatrixP F n D A m B J) (Z : ℕ) (p : VectorP F D A m B J) :=
  p ≠ 0 ∧ (∀ i, Weight i.1.val Z (p i)) ∧ ∀ j r, dot d p j r = 0

theorem solution (cert : bjPropC2CertValid n k A m B J Z = true)
    (d : MatrixP F n (k-1) A m B J) (deg : ∀ j i r, Weight r.1.val i.1.val (d j i r)) :
    ∃ p, Solution d Z p := by
  obtain ⟨c,hc,he⟩ := kernel cert _ (Or.inr rfl) (system d Z)
  refine ⟨pack c, pack_ne c hc, pack_weight c, ?_⟩
  intro j r
  have hw : Weight r.1.val Z (dot d (pack c) j r) := by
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
  by_cases hl : l < height Z r.1.val
  · exact congrFun he (j,⟨r.1,r.2,⟨l,hl⟩⟩)
  · have := hw hz
    unfold height at hl
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Remove common linear factors. This only requires nonvanishing at
specializations in F and decreases the degree of every nonzero entry. -/
theorem normalize (d : MatrixP F n D A m B J) (p : VectorP F D A m B J)
    (hp : Solution d Z p) :
    ∃ q, Solution d Z q ∧ ∀ z : F, (fun i => (q i).eval z) ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! h
    exact hp.1 (funext h)
  suffices ∀ l : ℕ, ∀ v, Solution d Z v → v i ≠ 0 → (v i).natDegree ≤ l →
      ∃ q, Solution d Z q ∧ ∀ z : F, (fun j => (q j).eval z) ≠ 0 from
    this _ p hp hi le_rfl
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro v hv hn le
    by_cases ok : ∀ z : F, (fun j => (v j).eval z) ≠ 0
    · exact ⟨v,hv,ok⟩
    push Not at ok
    obtain ⟨z,hz⟩ := ok
    have dvd (j) : X-C z ∣ v j := dvd_iff_isRoot.mpr (congrFun hz j)
    choose u hu using dvd
    have un : u i ≠ 0 := fun h => hn (by rw [hu i,h,mul_zero])
    have degree j (nz : u j ≠ 0) : (v j).natDegree = 1+(u j).natDegree := by
      rw [hu, natDegree_mul (X_sub_C_ne_zero z) nz, natDegree_X_sub_C]
    have sol : Solution d Z u := by
      refine ⟨fun h => un (congrFun h i), ?_, ?_⟩
      · intro j nz
        have hd := hv.2.1 j (by rw [hu]; exact mul_ne_zero (X_sub_C_ne_zero z) nz)
        rw [degree j nz] at hd
        omega
      · intro j r
        apply mul_left_cancel₀ (X_sub_C_ne_zero z)
        rw [mul_zero, ← hv.2.2 j r]
        simp only [dot, mul_sum, ← mul_assoc, ← hu]
    have := degree i un
    exact ih (u i).natDegree (by omega) u sol un le_rfl

/-- Line case of the weighted interpolation conclusion of Proposition C.2.
A single vector over F[Z] obeys the challenge-degree limits, is nonzero
at every z in F, and explains every close polynomial at that z. -/
theorem line_interpolant (cert : bjPropC2CertValid n k A m B J Z = true)
    (hk : 1 < k) (hm : 0 < m*A) (xs : Fin n → F) (ys : Fin n → F[X])
    (distinct : Function.Injective xs) (line : ∀ j, (ys j).natDegree ≤ 1) :
    ∃ q : VectorP F (k-1) A m B J,
      (∀ i, Weight i.1.val Z (q i)) ∧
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
  obtain ⟨u,hu⟩ := solution cert d (fun j i => (h j i).1)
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

end
end FormalProof4FHE.HasteBoots.WhirLine
