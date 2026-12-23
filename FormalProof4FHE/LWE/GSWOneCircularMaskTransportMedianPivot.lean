import FormalProof4FHE.LWE.GSWOneCircularMaskTransportMedian

/-! # Computing the best pivot and scalar for the absolute residual objective -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.WeightTicket.Median
open Mixed.Normal Hint.Gram

variable {q n r : ℕ} [NeZero q] (X : BatchTranscript (ZMod q) n r)
  (D : Data n r) (u v : Fin n) (W : ℕ)

def edges (t : Fin n) :=
  Finset.univ.filter fun ij : Fin n × Fin n ↦ ij.1 < ij.2 ∧ ij.1 ≠ t ∧ ij.2 ≠ t

def scalar (t : Fin n) :=
  best (edges t) (fun ij ↦ reduced X D u v W t ij.1 ij.2) q

theorem total_eq (t : Fin n) (x : ℤ) :
    total (upper X D u v W t x) =
      cost (edges t) (fun ij ↦ reduced X D u v W t ij.1 ij.2) q x := by
  simp only [total, cost, edges, Finset.sum_filter, Fintype.sum_prod_type, upper]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split <;> simp

theorem best_scalar (t : Fin n) (x : ℤ) :
    total (upper X D u v W t (scalar X D u v W t)) ≤ total (upper X D u v W t x) := by
  rw [total_eq, total_eq]
  exact optimal _ _ _ _

def score (t : Fin n) := total (upper X D u v W t (scalar X D u v W t))

def pivot : Fin n :=
  let f := score X D u v W
  let V := Finset.univ.image f
  let m := V.min' (Finset.Nonempty.image ⟨u,Finset.mem_univ _⟩ _)
  if h : (Finset.univ.filter fun i ↦ f i = m).Nonempty then
    (Finset.univ.filter fun i ↦ f i = m).min' h
  else u

theorem best_pivot (t : Fin n) :
    score X D u v W (pivot X D u v W) ≤ score X D u v W t := by
  let f := score X D u v W
  let V := Finset.univ.image f
  have hv : V.Nonempty := Finset.Nonempty.image ⟨u,Finset.mem_univ _⟩ _
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (V.min'_mem hv)
  have h : (Finset.univ.filter fun z ↦ f z = V.min' hv).Nonempty :=
    ⟨y,Finset.mem_filter.mpr ⟨hy,he⟩⟩
  have hb : score X D u v W (pivot X D u v W) = V.min' hv := by
    unfold pivot
    dsimp only
    rw [dite_eq_left h]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  rw [hb]
  exact V.min'_le _ (Finset.mem_image_of_mem f (Finset.mem_univ t))

def choose : Choice n r :=
  let t := pivot X D u v W
  ⟨D,t,scalar X D u v W t⟩

def objective := score X D u v W (pivot X D u v W)

theorem least (t : Fin n) (x : ℤ) :
    objective X D u v W ≤ total (upper X D u v W t x) :=
  (best_pivot X D u v W t).trans (best_scalar X D u v W t x)

omit [NeZero q] in
theorem candidates (t : Fin n) :
    (options (edges t) (fun ij ↦ reduced X D u v W t ij.1 ij.2) q).card ≤
      1 + 4 * (n*n) := by
  refine (count _ _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
  simpa using Finset.card_le_univ (edges t)

end FormalProof4FHE.LWE.GSWOneCircular.WeightTicket.Median
