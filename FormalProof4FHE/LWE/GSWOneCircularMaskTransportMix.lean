import FormalProof4FHE.LWE.GSWOneCircularMaskTransportFitInner

/-! # Simultaneous subset sums of same-key public rows -/

open Matrix OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Mix
open GSWSelfKey Restriction Prediction Layer TFHE.NoiseBounds LeftoverHash

variable {q d p m : ℕ} [NeZero q]

abbrev Table (q d p : ℕ) := Fin p → Fin d → ZMod q
abbrev Solver (q d p m : ℕ) := Table q d p → Fin m → Fin d → Fin p → Bool

variable (u : Fin p → Fin m) (C : Solver q d p m)

def read (A : Masks q d m) : Table q d p := fun r i ↦ A i (u r)

def weights (A : Table q d p) (j : Fin m) (i : Fin d) : Fin p → Bool :=
  if j ∈ Finset.univ.image u then fun _ ↦ false else C A j i

def update : Update q d m where
  source := Finset.univ.image u
  shift X := (fun i j ↦ binarySubsetSum (X.2 ∘ u) (weights u C (read u X.1) j i), 0)
  reads X Y h := by
    have hk (r : Fin p) := h (u r) (Finset.mem_image_of_mem u (Finset.mem_univ r))
    have ha : read u X.1 = read u Y.1 := funext fun r ↦ funext (hk r).1
    have hb : X.2 ∘ u = Y.2 ∘ u := funext fun r ↦ (hk r).2
    rw [ha,hb]
  keeps X j hj := by simp [weights, hj, binarySubsetSum]

def row (A : Table q d p) (j : Fin m) (i : Fin d) :=
  binarySubsetSum A (weights u C A j i)

def phase (A : Table q d p) (j : Fin m) (s : Bits d) : ZMod q :=
  ∑ i, binaryEmbed s i * dotProduct (binaryEmbed s) (row u C A j i)

omit [NeZero q] in
theorem expand (A : Masks q d m) (s : Bits d) (f : Fin m → ZMod q) (c : Fin p → Bool) :
    binarySubsetSum ((vecMul (binaryEmbed s) A + f) ∘ u) c =
      dotProduct (binaryEmbed s) (binarySubsetSum (read u A) c) + binarySubsetSum (f ∘ u) c := by
  unfold binarySubsetSum
  rw [dotProduct_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  cases hc : c r <;> simp [vecMul]
  rfl

theorem signal (A : Masks q d m) (s : Bits d) (f : Fin m → ZMod q) (j : Fin m) :
    (update u C).signal s f A j = phase u C (read u A) j s +
      ∑ i, binaryEmbed s i * binarySubsetSum (f ∘ u) (weights u C (read u A) j i) := by
  simp only [Update.signal, update, Update.sample, sub_zero]
  unfold phase row
  rw [← Finset.sum_add_distrib]
  conv_lhs => unfold vecMul dotProduct
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (congrArg (binaryEmbed s i * ·) (expand u A s f (weights u C (read u A) j i))).trans
    (mul_add _ _ _)

theorem clean (A : Masks q d m) (s : Bits d) (j : Fin m) :
    (update u C).signal s 0 A j = phase u C (read u A) j s := by
  rw [signal]
  simp [binarySubsetSum]

theorem degree : DegreeTwo (update u C) := by
  intro A j
  simp only [clean, phase]
  apply quadSum
  intro i
  apply (bit i).prod
  unfold dotProduct
  apply linearSum
  intro k
  exact (bit k).scale _

theorem small (E : ℕ) : (update u C).Small E (E + d * (p * E)) := by
  intro s f hf A j
  have he : (update u C).offset s f A j = f j +
      ∑ i, binaryEmbed s i * binarySubsetSum (f ∘ u) (weights u C (read u A) j i) := by
    rw [Update.offset, Pi.sub_apply, Pi.add_apply, clean, signal]
    abel
  rw [he]
  refine (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add (hf j)
    ((centeredRepr_finset_sum_natAbs_le _ _).trans ?_))
  refine le_trans (b := ∑ _ : Fin d, p * E) (Finset.sum_le_sum fun i _ ↦ ?_) (by simp)
  have hh := Recycle.mix_bound (f ∘ u) E (fun r ↦ hf (u r))
    (weights u C (read u A) j) i
  unfold Recycle.mix at hh
  cases h : s i
  · simpa [binaryEmbed,h,Layer.magnitude] using (Layer.Fit.zero_le (q := q) (p*E))
  · simpa [binaryEmbed,h] using hh

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Mix
