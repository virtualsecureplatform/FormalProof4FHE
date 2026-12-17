import FormalProof4FHE.LWE.GSWOneCircularHintLineCompile

/-! # Rescaling a public proposal for any reachable gadget weight -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project.Rescale
open Mixed.Normal Fraction TFHE.NoiseBounds

variable {q n r : ℕ} [NeZero q] (X : BatchTranscript (ZMod q) n r)
  (D : Data n r) (m : ℕ) (u v : Fin n) (U W : ℕ)

def times : Data n r :=
  ⟨fun t ↦ ⟨m * (D.digits t).high, m * (D.digits t).low⟩,fun i j ↦ m * D.B i j⟩

omit [NeZero q] in
theorem tensor_mul (i j : Fin n) :
    tensor X (times D m).digits i j = (m:ℤ) * tensor X D.digits i j := by
  rw [tensor, tensor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [times,coeff]
  ring

omit [NeZero q] in
theorem raw_mul (h : ((m*U:ℕ) : ZMod q) = (W : ZMod q)) (i j : Fin n) :
    (raw X (times D m) u v W i j : ZMod (q^2)) =
      (m : ZMod (q^2)) * (raw X D u v U i j : ZMod (q^2)) := by
  have hd : (q:ℤ) ∣ (m:ℤ)*U-W := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,
      Int.cast_natCast,Int.cast_natCast,Int.cast_natCast,← Nat.cast_mul,h,sub_self]
  have hs : (∑ b, (times D m).B i b * Carry.lift (X.1 j b)) =
      (m:ℤ) * ∑ b, D.B i b * Carry.lift (X.1 j b) := by
    simp only [times,Finset.mul_sum,mul_assoc]
  rw [← Int.cast_natCast, ← Int.cast_mul, ← sub_eq_zero, ← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd, raw, raw, tensor_mul, hs, Nat.cast_pow, sq]
  split
  · convert mul_dvd_mul_left (q:ℤ) hd using 1
    ring
  · convert dvd_zero ((q:ℤ)*q) using 1
    ring

theorem pair_mul (h : ((m*U:ℕ) : ZMod q) = (W : ZMod q)) (i j : Fin n) :
    (pairError X (times D m) u v W i j).natAbs ≤ m * (pairError X D u v U i j).natAbs := by
  by_cases hij : i < j
  · simp only [pairError,ite_eq_left hij,center,Int.cast_add,raw_mul X D m u v U W h,← mul_add]
    exact (centeredRepr_mul_natAbs_le _ _).trans
      (Nat.mul_le_mul_right _ (centeredRepr_natCast_natAbs_le _))
  · simp [pairError,hij]

theorem bill_mul (a : Fin n → ℤ) (K N E : ℕ) (hm : m ≤ N) :
    (∑ i, ∑ j, (base (times D m) a (N*K) q i j).natAbs * E) ≤
      m * ∑ i, ∑ j, (base D a K q i j).natAbs * E := by
  let B := fun i j ↦ (m:ℤ) * base D a K q i j
  let d := fun j ↦ (m:ℤ) * right D a K q j
  have hd (j) : (d j).natAbs ≤ N*K := by
    rw [show d j = _ from rfl, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul hm (pick_spec K _).1
  have hb (i j) : ((B i j + a i*d j : ℤ) : ZMod q) = ((times D m).B i j : ZMod q) := by
    have he : B i j + a i*d j = (m:ℤ) * (full D a K q).B i j := by
      simp only [B,d,full]
      ring
    rw [he,Int.cast_mul,same]
    simp [times]
  refine (cheapest (times D m) a (N*K) E B d hd hb).trans ?_
  simp only [B,Int.natAbs_mul,Int.natAbs_natCast,Finset.mul_sum,mul_assoc,le_refl]

theorem bound_of_pairs (a : Fin n → ℤ) (K N E : ℕ) (hm : m ≤ N) (hn : 0 < N)
    (h : ∀ i j, (pairError X (times D m) u v W i j).natAbs ≤
      N * (pairError X D u v U i j).natAbs) :
    objective X (times D m) u v W a (N*K) E ≤ N * objective X D u v U a K E := by
  have hc (t) : charge n E ((times D m).digits t) = m * charge n E (D.digits t) := by
    simp only [times,charge,Int.natAbs_mul,Int.natAbs_natCast]
    ring
  have hr : (∑ i, ∑ j, (pairError X (times D m) u v W i j).natAbs) ≤
      N * ∑ i, ∑ j, (pairError X D u v U i j).natAbs := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h i j
  unfold objective
  rw [Nat.mul_add N, Nat.mul_add N, Nat.mul_left_comm N q, Nat.mul_add N]
  simp_rw [hc,← Finset.mul_sum]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul_right _ hm) ((bill_mul D m a K N E hm).trans (Nat.mul_le_mul_right _ hm))))
    hr) (Nat.le_mul_of_pos_left _ hn)

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project.Rescale
