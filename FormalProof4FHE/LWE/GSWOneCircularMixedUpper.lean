import FormalProof4FHE.LWE.GSWOneCircularMixedNormal

/-! # Only one orientation of each product is needed in the search -/

namespace FormalProof4FHE.LWE.GSWOneCircular.Mixed.Normal
open Fraction Carry

variable {q n r : ℕ} [NeZero q] (X : BatchTranscript (ZMod q) n r)
  (D : Data n r) (u v : Fin n) (W : ℕ)

def merge (a b : Digit) : Digit := ⟨a.high+b.high, a.low+b.low⟩

def upper (D : Data n r) : Data n r :=
  ⟨fun t ↦ if t.1 < t.2 then merge (D.digits t) (D.digits t.swap)
    else if t.1 = t.2 then D.digits t else ⟨0,0⟩, D.B⟩

def Triangular (D : Data n r) : Prop :=
  ∀ a b, b < a → D.digits (a,b) = ⟨0,0⟩

theorem triangular_upper : Triangular (upper D) := by
  intro a b h
  simp [upper, not_lt.mpr h.le, h.ne']

theorem charge_merge (a b : Digit) (E : ℕ) :
    charge n E (merge a b) ≤ charge n E a + charge n E b := by
  unfold charge merge
  dsimp only
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _))
    (Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _))).trans ?_
  exact le_of_eq (by ring)

theorem charge_upper (E : ℕ) :
    (∑ t, charge n E ((upper D).digits t)) ≤ ∑ t, charge n E (D.digits t) := by
  simp only [Index, Fintype.sum_prod_type]
  apply pair_sum_le
  intro a b
  rcases lt_trichotomy a b with h|h|h
  · simpa [upper, h, not_lt.mpr h.le, h.ne', charge] using
      charge_merge (n := n) (D.digits (a,b)) (D.digits (b,a)) E
  · subst b
    simp [upper]
  · rw [add_comm, add_comm (charge _ _ (D.digits (a,b)))]
    simpa [upper, h, not_lt.mpr h.le, h.ne', charge] using
      charge_merge (n := n) (D.digits (b,a)) (D.digits (a,b)) E

omit [NeZero q] in
theorem upper_coeff (a b : Fin r) :
    coeff q ((upper D).digits (a,b)) + coeff q ((upper D).digits (b,a)) =
    coeff q (D.digits (a,b)) + coeff q (D.digits (b,a)) := by
  rcases lt_trichotomy a b with h|h|h
  · simp [upper, h, not_lt.mpr h.le, h.ne', merge, coeff]; ring
  · subst b; simp [upper]
  · simp [upper, h, not_lt.mpr h.le, h.ne', merge, coeff]; ring

omit [NeZero q] in
theorem symmetric_tensor (i j : Fin n) :
    tensor X (upper D).digits i j + tensor X (upper D).digits j i =
    tensor X D.digits i j + tensor X D.digits j i := by
  let f (T : Data n r) (a b : Fin r) :=
    coeff q (T.digits (a,b)) * (lift (X.1 i a) * lift (X.1 j b)) +
    coeff q (T.digits (a,b)) * (lift (X.1 j a) * lift (X.1 i b))
  have hp (a b : Fin r) : f (upper D) a b + f (upper D) b a = f D a b + f D b a := by
    unfold f
    linear_combination (lift (X.1 i a) * lift (X.1 j b) +
      lift (X.1 j a) * lift (X.1 i b)) * upper_coeff (q := q) D a b
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl fun a _ ↦
    Finset.sum_congr (s₁ := Finset.univ) rfl fun b _ ↦ hp a b
  simp only [Finset.sum_add_distrib] at hs
  rw [Finset.sum_comm (f := fun a b ↦ f (upper D) b a),
    Finset.sum_comm (f := fun a b ↦ f D b a)] at hs
  simp only [tensor, ← Finset.sum_add_distrib, Index, Fintype.sum_prod_type]
  change (∑ a, ∑ b, f (upper D) a b) = ∑ a, ∑ b, f D a b
  omega

theorem error_upper (i j : Fin n) :
    pairError X (upper D) u v W i j = pairError X D u v W i j := by
  unfold pairError
  congr 2
  unfold raw
  change _ - _ + (q:ℤ) * (∑ a, D.B i a * lift (X.1 j a)) +
    (_ - _ + (q:ℤ) * (∑ a, D.B j a * lift (X.1 i a))) = _
  linear_combination symmetric_tensor X D i j

theorem score_upper (E : ℕ) :
    score X (upper D) u v W E ≤ score X D u v W E := by
  simp only [score, error_upper]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (charge_upper D E) _)) _) _

end FormalProof4FHE.LWE.GSWOneCircular.Mixed.Normal
