import FormalProof4FHE.LWE.GSWOneCircularHintLineProject

/-! # Exact public objective for the common factor with bounded right coefficients -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project
open Mixed Mixed.Normal

variable {q n r : ℕ} [NeZero q] (X : BatchTranscript (ZMod q) n r)
  (D : Data n r) (u v : Fin n) (W : ℕ) (a : Fin n → ℤ) (K : ℕ)

omit [NeZero q] in
theorem raw_eq (D' : Data n r) (hh : D'.digits = D.digits)
    (hb : ∀ i j, (D'.B i j : ZMod q) = (D.B i j : ZMod q)) (i j : Fin n) :
    (raw X D' u v W i j : ZMod (q^2)) = (raw X D u v W i j : ZMod (q^2)) := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold raw
  rw [hh, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, Nat.cast_pow,
    sq]
  apply mul_dvd_mul_left
  apply Finset.dvd_sum
  intro l _
  rw [← sub_mul]
  apply dvd_mul_of_dvd_left
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,hb,sub_self]

theorem pair_eq (D' : Data n r) (hh : D'.digits = D.digits)
    (hb : ∀ i j, (D'.B i j : ZMod q) = (D.B i j : ZMod q)) (i j : Fin n) :
    pairError X D' u v W i j = pairError X D u v W i j := by
  simp only [pairError, center, Int.cast_add, raw_eq X D u v W D' hh hb]

def witness : Witness n r :=
  ⟨(finish X (full D a K q) u v W).quad,base D a K q⟩

def objective (E : ℕ) :=
  q * ((∑ t, Fraction.charge n E (D.digits t)) + ∑ i, ∑ j, (base D a K q i j).natAbs * E) +
    (∑ i, ∑ j, (pairError X D u v W i j).natAbs) + (q+n*q)

theorem built (E T : ℕ) :
    Rank.Valid X (witness X D u v W a K) u v W a (right D a K q) E T ↔
      objective X D u v W a K E ≤ q*T := by
  have he : extend (witness X D u v W a K) a (right D a K q) =
      finish X (full D a K q) u v W := rfl
  simp only [Rank.Valid,he,exact_residual,
    pair_eq X D u v W (full D a K q) rfl (same D a K q)]
  rfl

theorem optimal (E T : ℕ) :
    objective X D u v W a K E ≤ q*T ↔
      ∃ (C : Witness n r) (d : Fin r → ℤ), C.quad.digits = D.digits ∧
        (∀ j, (d j).natAbs ≤ K) ∧
        (∀ i j, ((C.B i j + a i*d j : ℤ) : ZMod q) = (D.B i j : ZMod q)) ∧
        Rank.Valid X C u v W a d E T := by
  constructor
  · intro h
    exact ⟨witness X D u v W a K,right D a K q,rfl,fun j ↦ (pick_spec K _).1,
      same D a K q,(built X D u v W a K E T).mpr h⟩
  · rintro ⟨C,d,he,hd,hb,h⟩
    have hr := minimal X u v W (extend C a d)
    simp only [pair_eq X D u v W (forget (extend C a d)) he hb] at hr
    unfold Rank.Valid at h
    rw [he] at h
    exact (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left q
      (Nat.add_le_add_left (cheapest D a K E C.B d hd hb) _)) hr) _).trans h

theorem objective_le (E : ℕ) :
    objective X D u v W a K E ≤ Mixed.Normal.score X D u v W E := by
  have hb := cheapest (q := q) D a K E D.B (fun _ ↦ 0) (by simp) (by simp)
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left q (Nat.add_le_add_left hb _)) _) _

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project
