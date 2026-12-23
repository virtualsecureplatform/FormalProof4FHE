import FormalProof4FHE.LWE.GSWOneCircularHintLineRounding

/-! # Pick a multiplier using only the pivot before comparing full scores -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project.Rescale
open Mixed.Normal

variable {q n r : ℕ} [NeZero q] (X : BatchTranscript (ZMod q) n r)
  (D : Data n r) (u v : Fin n) (W : ℕ) (a : Fin n → ℤ) (K N E : ℕ)

def distance (q W : ℕ) [NeZero q] (p : ℤ) (z : ℤ) :=
  (center q ((z.natAbs : ℤ)*p - (q:ℤ)*W)).natAbs

def tune (q W N : ℕ) [NeZero q] (p : ℤ) := (pick N (distance q W p)).natAbs

omit [NeZero q] in
theorem pivot_mul (m : ℕ) :
    pivot X (times D m) u v = (m:ℤ) * pivot X D u v := by
  simp only [pivot,raw,tensor_mul,Nat.cast_zero,mul_zero,ite_self,sub_zero]
  simp only [times,Finset.mul_sum,mul_add,mul_assoc,mul_left_comm]

theorem pivot_le (hu : u < v) (m : ℕ) (hm : m ≤ N) :
    (pairError X (times D (tune q W N (pivot X D u v))) u v W u v).natAbs ≤
      (pairError X (times D m) u v W u v).natAbs := by
  rw [at_pivot _ _ _ _ hu,at_pivot _ _ _ _ hu,pivot_mul,pivot_mul]
  simpa only [distance,tune,Int.natAbs_natCast] using
    (pick_spec N (distance q W (pivot X D u v))).2 m (by simpa using hm)

def choose :=
  let C := times D (tune q W N (pivot X D u v))
  if objective X C u v W a (N*K) E ≤ objective X D u v W a (N*K) E then C else D

theorem choose_le (hn : 0 < N) :
    objective X (choose X D u v W a K N E) u v W a (N*K) E ≤ objective X D u v W a K E := by
  refine le_trans ?_ (baseline X D u v W a K N E hn)
  unfold choose
  dsimp only
  split
  · assumption
  · exact le_rfl

theorem convert_weight (hu : u < v) (hn : 0 < N) (m U : ℕ) (hm : m ≤ N)
    (h : ((m*U:ℕ) : ZMod q) = (W : ZMod q)) :
    objective X (choose X D u v W a K N E) u v W a (N*K) E ≤
      N * objective X D u v U a K E := by
  let z := tune q W N (pivot X D u v)
  have hz : z ≤ N := (pick_spec N _).1
  have hc : objective X (choose X D u v W a K N E) u v W a (N*K) E ≤
      objective X (times D z) u v W a (N*K) E := by
    unfold choose
    dsimp only
    split
    · exact le_rfl
    · next hh => exact (lt_of_not_ge hh).le
  refine hc.trans (bound_of_pairs X D z u v U W a K N E hz hn ?_)
  intro i j
  by_cases hij : i = u ∧ j = v
  · obtain ⟨rfl,rfl⟩ := hij
    exact (pivot_le X D _ _ W N hu m hm).trans
      ((pair_mul X D m _ _ U W h _ _).trans (Nat.mul_le_mul_right _ hm))
  rw [away X (times D z) u v hu W i j hij,away X D u v hu U i j hij]
  exact (pair_mul X D z u v 0 0 (by simp) i j).trans (Nat.mul_le_mul_right _ hz)

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project.Rescale
