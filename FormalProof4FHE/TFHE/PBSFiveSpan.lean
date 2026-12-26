module
public import FormalProof4FHE.TFHE.PBSStrideStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Five
open Double Four Triple.Dormant

abbrev Oct := ZMod 8
def reduce : Z →+* Oct := ZMod.castHom (show 8 ∣ 65536 by decide) _
def modTwo : Oct →+* ZMod 2 := ZMod.castHom (show 2 ∣ 8 by decide) _
def row (x : Cipher) (d : Direction) := reduce (coeff x d)

theorem to_bit (x : Cipher) (d : Direction) : modTwo (row x d) = bitRow x d := by
  change modTwo (reduce (coeff x d)) = red (coeff x d)
  have h (u : Z) : modTwo (reduce u) = red u := by
    rw [← show (u.val:Z) = u from Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt u.isLt]),map_natCast,map_natCast,map_natCast]
  exact h _

theorem odd_unit (n : ℕ) (h : n % 2 = 1) : IsUnit (n : Z) := by
  refine red_unit _ ?_
  rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero,h]
  decide

theorem solve_four (x : Z) (h : reduce x ≠ 0) : ∃ u : Z, u*x = 4 := by
  rw [← show (x.val:Z) = x from Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt x.isLt])] at h ⊢
  rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero] at h
  have solve (n k l : ℕ) (ho : n%2 = 1) (he : x.val = n*k) (hl : k*l=4) :
      ∃ u : Z, u * (x.val:Z) = 4 := by
    obtain ⟨v,hv⟩ := (odd_unit n ho).exists_left_inv
    have ht : (k:Z)*l = 4 := by rw [← Nat.cast_mul,hl,Nat.cast_ofNat]
    refine ⟨l*v,?_⟩
    rw [he,Nat.cast_mul,mul_assoc,← mul_assoc v,hv,one_mul,mul_comm,ht]
  by_cases ho : x.val % 2 = 1
  · exact solve _ 1 4 ho (by omega) rfl
  by_cases hf : (x.val/2) % 2 = 1
  · exact solve _ 2 2 hf (by omega) rfl
  exact solve (x.val/4) 4 1 (by omega) (by omega) rfl

theorem shiftable_of_nonzero (cs : List Cipher) (c : Cipher) (d : Direction)
    (hp : ∀ a ∈ cs, coeff a d = 0) (ho : row c d ≠ 0) :
    Stride.Shiftable ⟨cs,c⟩ := by
  obtain ⟨u,hu⟩ := solve_four _ ho
  refine ⟨History.adjust 0 d u,?_,?_⟩
  · intro a ha
    rw [linear,hp a ha,mul_zero,add_zero]
    simp [coeff]
  change coeff c _ = 4
  rw [linear,show coeff c 0 = 0 by simp [coeff],zero_add]
  exact hu

/-- Elimination along an arbitrary earlier list of exact pivots.
Only the last observable is reduced modulo eight. -/
theorem span (cs : List Cipher) (hi : History.independent cs) (f : Direction → Oct)
    (hf : ∀ d e u, f (History.adjust d e u) = f d + reduce u * f e)
    (hz : ∀ d, (∀ a ∈ cs, coeff a d = 0) → f d = 0) :
    ∃ v : Fin cs.length → Oct, ∀ d, f d = ∑ i, v i * row (cs.get i) d := by
  induction cs generalizing f with
  | nil =>
    refine ⟨0,fun d => ?_⟩
    rw [hz d (by simp)]
    simp
  | cons a cs ih =>
    obtain ⟨⟨e,he,hu⟩,hi⟩ := hi
    change coeff a e = 1 at hu
    let g := fun d => f d - row a d * f e
    have hg (d l u) : g (History.adjust d l u) = g d + reduce u * g l := by
      simp only [g,row,linear,hf,map_add,map_mul]
      ring
    have ht (d) (hd : ∀ b ∈ cs, coeff b d = 0) : g d = 0 := by
      have h := hz (History.adjust d e (-coeff a d)) (by
        rw [List.forall_mem_cons]
        refine ⟨by rw [linear,hu]; ring,fun b hb => ?_⟩
        rw [linear,hd _ hb,he _ hb,mul_zero,zero_add])
      rw [hf,map_neg,neg_mul,← sub_eq_add_neg] at h
      exact h
    obtain ⟨v,hv⟩ := ih hi g hg ht
    refine ⟨Fin.cons (f e) v,fun d => ?_⟩
    change f d = ∑ i : Fin (cs.length+1), (Fin.cons (f e) v : Fin (cs.length+1) → Oct) i * row ((a :: cs).get i) d
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,List.get_cons_zero]
    change f d = f e * row a d + ∑ i, v i * row (cs.get i) d
    rw [← hv]
    unfold g
    ring

theorem dependence (cs : List Cipher) (hi : History.independent cs) (x : Cipher)
    (h : ¬ Stride.Shiftable ⟨cs,x⟩) :
    ∃ v : Fin cs.length → Oct, ∀ d, row x d = ∑ i, v i * row (cs.get i) d := by
  refine span cs hi (row x) ?_ ?_
  · intro d e u
    rw [row,linear,map_add,map_mul];rfl
  intro d hd
  exact not_not.mp (fun hn => h (shiftable_of_nonzero cs x d hd hn))

end Circuit.Five
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
