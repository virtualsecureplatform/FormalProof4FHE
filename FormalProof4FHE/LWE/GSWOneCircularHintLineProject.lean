import FormalProof4FHE.LWE.GSWOneCircularHintLineRank
import FormalProof4FHE.LWE.GSWOneCircularMixedNormal
import FormalProof4FHE.LWE.GSWOneCircularHintEquation

/-! # Recover the cheapest decomposition of an effective matrix modulo q -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project
open Mixed Mixed.Normal LatticeCrypto TFHE.NoiseBounds

variable {q n r : ℕ} [NeZero q] (D : Data n r) (a : Fin n → ℤ) (K : ℕ)

def entry (q : ℕ) [NeZero q] (j : Fin r) (x : ℤ) (i : Fin n) :=
  centeredRepr ((D.B i j - a i * x : ℤ) : ZMod q)

def bill (q : ℕ) [NeZero q] (j : Fin r) (x : ℤ) :=
  ∑ i, (entry D a q j x i).natAbs

def pick (K : ℕ) (g : ℤ → ℕ) : ℤ :=
  let U := Finset.univ.image (Hint.read K)
  let m := (U.image g).min' ((Finset.univ_nonempty.image _).image _)
  if h : (U.filter fun x ↦ g x = m).Nonempty then
    (U.filter fun x ↦ g x = m).min' h
  else 0

theorem pick_spec (g : ℤ → ℕ) :
    (pick K g).natAbs ≤ K ∧ ∀ x : ℤ, x.natAbs ≤ K → g (pick K g) ≤ g x := by
  let U := Finset.univ.image (Hint.read K)
  let V := U.image g
  have hv : V.Nonempty := (Finset.univ_nonempty.image _).image _
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp (V.min'_mem hv)
  have hn : (U.filter fun z ↦ g z = V.min' hv).Nonempty :=
    ⟨y,Finset.mem_filter.mpr ⟨hy,he⟩⟩
  have hm : pick K g ∈ U ∧ g (pick K g) = V.min' hv := by
    unfold pick
    dsimp only
    rw [dite_eq_left hn]
    exact Finset.mem_filter.mp (Finset.min'_mem _ hn)
  constructor
  · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm.1
    rw [← hi, Hint.read]
    omega
  · intro x hx
    obtain ⟨i,hi⟩ := Hint.represent hx
    rw [hm.2]
    exact V.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_image.mpr
      ⟨i,Finset.mem_univ _,hi⟩))

def right (q : ℕ) [NeZero q] (j : Fin r) := pick K (bill D a q j)

def base (q : ℕ) [NeZero q] (i : Fin n) (j : Fin r) :=
  entry D a q j (right D a K q j) i

def full (q : ℕ) [NeZero q] : Data n r :=
  ⟨D.digits,fun i j ↦ base D a K q i j + a i * right D a K q j⟩

theorem drift_cost (q : ℕ) [NeZero q] (E : ℕ) :
    (∑ j, (right D a K q j).natAbs * E) ≤ r * (K * E) := by
  refine le_trans (b := ∑ _ : Fin r, K*E) (Finset.sum_le_sum fun j _ ↦ ?_) (by simp)
  exact Nat.mul_le_mul_right _ (pick_spec K _).1

theorem same (q : ℕ) [NeZero q] (i : Fin n) (j : Fin r) :
    (((full D a K q).B i j : ℤ) : ZMod q) = (D.B i j : ZMod q) := by
  simp only [full,base,entry,Int.cast_add,← centeredRepr_intCast,Int.cast_sub,sub_add_cancel]

theorem cheapest (E : ℕ) (B : Fin n → Fin r → ℤ) (d : Fin r → ℤ)
    (hd : ∀ j, (d j).natAbs ≤ K)
    (hb : ∀ i j, ((B i j + a i*d j : ℤ) : ZMod q) = (D.B i j : ZMod q)) :
    (∑ i, ∑ j, (base D a K q i j).natAbs * E) ≤ ∑ i, ∑ j, (B i j).natAbs * E := by
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j ↦ (B i j).natAbs * E)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  refine Nat.mul_le_mul_right _ (((pick_spec K (bill D a q j)).2 _ (hd j)).trans ?_)
  refine Finset.sum_le_sum fun i _ ↦ ?_
  unfold entry
  rw [Int.cast_sub, ← hb, Int.cast_add, add_sub_cancel_right]
  exact centeredRepr_intCast_natAbs_le _

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Project
