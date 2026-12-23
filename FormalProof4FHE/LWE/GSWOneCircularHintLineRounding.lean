import FormalProof4FHE.LWE.GSWOneCircularHintLineMultiplier

/-! # Removing the prescribed target from the pivot coefficient -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project.Rescale
open Mixed.Normal TFHE.NoiseBounds LatticeCrypto

variable {q T N : ℕ} [NeZero q] [NeZero T] [NeZero N] (p : ℤ)

def remainder (q T : ℕ) [NeZero q] [NeZero T] (p : ℤ) :=
  centeredRepr (p : ZMod (q*T))

def index (q T N : ℕ) [NeZero q] [NeZero T] [NeZero N] (p : ℤ) :=
  (((p - remainder q T p) / ((q:ℤ)*T) : ℤ) : ZMod N).val

theorem rounded (h : N*T = q) :
    (center q (p - (q:ℤ)*(index q T N p*T : ℕ))).natAbs ≤
      (remainder q T p).natAbs := by
  let z := (p - remainder q T p) / ((q:ℤ)*T)
  have hz : (q:ℤ)*T*z = p - remainder q T p := by
    unfold z
    apply Int.mul_ediv_cancel_of_dvd
    rw [← Nat.cast_mul,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [remainder,Int.cast_sub,← centeredRepr_intCast,sub_self]
  have hi : (N:ℤ) ∣ z - index q T N p := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,index,
      ZMod.natCast_zmod_val]
    exact sub_self _
  obtain ⟨d,hd⟩ := hi
  have hh : (N:ℤ)*T = q := by exact_mod_cast h
  have he : ((p - (q:ℤ)*(index q T N p*T : ℕ) : ℤ) : ZMod (q^2)) =
      (remainder q T p : ZMod (q^2)) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨d,?_⟩
    rw [Nat.cast_mul,Nat.cast_pow]
    linear_combination -hz + (q:ℤ)*T*hd + (q:ℤ)*d*hh
  rw [center,he]
  exact centeredRepr_intCast_natAbs_le _

omit [NeZero N] in
theorem nearest (h : N*T = q) (t : ℕ) :
    (remainder q T p).natAbs ≤ (center q (p - (q:ℤ)*(t*T : ℕ))).natAbs := by
  let y := p - (q:ℤ)*(t*T : ℕ)
  have hd : (q:ℤ)^2 ∣ y - center q y := by
    rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [center,Int.cast_sub,← centeredRepr_intCast,sub_self]
  obtain ⟨d,hd⟩ := hd
  have he : (p : ZMod (q*T)) = (center q y : ZMod (q*T)) := by
    rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨(t:ℤ)+N*d,?_⟩
    have hh : (N:ℤ)*T = q := by exact_mod_cast h
    unfold y at hd ⊢
    rw [Nat.cast_mul] at hd
    simp only [Nat.cast_mul]
    linear_combination hd - (q:ℤ)*d*hh
  rw [remainder,he]
  exact centeredRepr_intCast_natAbs_le _

theorem exact_cost (h : N*T = q) :
    (center q (p - (q:ℤ)*(index q T N p*T : ℕ))).natAbs =
      (remainder q T p).natAbs :=
  le_antisymm (rounded p h) (nearest p h _)

variable {n r : ℕ} (X : BatchTranscript (ZMod q) n r) (D : Data n r) (u v : Fin n)

def pivot :=
  raw X D u v 0 u v + raw X D u v 0 v u

theorem at_pivot (hu : u < v) (w : ℕ) :
    pairError X D u v w u v = center q (pivot X D u v - (q:ℤ)*w) := by
  simp only [pairError,ite_eq_left hu,pivot,raw,true_and,ite_true,hu.ne',false_and,ite_false]
  congr 1
  ring

theorem away (hu : u < v) (w : ℕ) (i j : Fin n) (hj : ¬(i = u ∧ j = v)) :
    pairError X D u v w i j = pairError X D u v 0 i j := by
  by_cases hij : i < j
  · have hn : ¬(j = u ∧ i = v) := by
      rintro ⟨rfl,rfl⟩
      exact (not_lt.mpr hu.le) hij
    simp only [pairError,raw,ite_eq_right hj,ite_eq_right hn]
  · simp [pairError,hij]

theorem minimum (hu : u < v) (h : N*T = q) (a : Fin n → ℤ) (K E t : ℕ) :
    objective X D u v (index q T N (pivot X D u v)*T) a K E ≤
      objective X D u v (t*T) a K E := by
  refine Nat.add_le_add_right (Nat.add_le_add_left (Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum fun j _ ↦ ?_) _) _
  by_cases hij : i = u ∧ j = v
  · obtain ⟨rfl,rfl⟩ := hij
    rw [at_pivot _ _ _ _ hu,at_pivot _ _ _ _ hu,exact_cost _ h]
    exact nearest _ h t
  · rw [away X D u v hu _ i j hij,away X D u v hu (t*T) i j hij]

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project.Rescale
