module
public import FormalProof4FHE.TFHE.PBSPriorityReduce
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Priority
open Double Triple.Dormant Fiber
open Pivot (Site Col Slot col)
open Signed (Fingerprint marks fourLinear)

def coordinates (s : Finset Site) := s.image upper

theorem linear_diff (x y : Cipher) (z : Signed.Residue) :
    fourLinear (fun d => z * marks x d - z * marks y d) := by
  intro a b t
  simp only [Signed.marks_adjust]
  ring

theorem choose (cs : List Cipher) :
    ∃ (s : Finset Site) (u : Finset Col),
      s.card ≤ height cs ∧ u.card + height cs ≤ cs.length ∧
      ∀ x y, ¬Stride.Shiftable ⟨cs,x⟩ → ¬Stride.Shiftable ⟨cs,y⟩ →
      (∀ j ∈ coordinates s ∪ u, marks x (col j) = marks y (col j)) → marks x = marks y := by
  obtain ⟨hs,hl,hm,hz,hf⟩ := valid cs
  let r := reduce cs
  let _ : Nonempty Col := ⟨((⟨0,by decide⟩,⟨0,by decide⟩),⟨0,by decide⟩)⟩
  obtain ⟨u,hu,h⟩ := Pivot.select r.left r.used r.basis hz
  refine ⟨r.chosen,u,hs,?_,?_⟩
  · rw [Nat.add_comm,←hl]
    exact Nat.add_le_add_left hu _
  intro x y hx hy he
  have hd : fourLinear (fun d => marks x d - marks y d) := by
    simpa only [one_mul] using linear_diff x y 1
  have hp := hf _ hd (fun j hj => sub_eq_zero.mpr (he _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨j,hj,rfl⟩))))
  have hb (d) (ha : nullOn r.used d) (hb : nullOn r.left d) : nullOn cs d :=
    fun c hc => (hm c hc).elim (ha c) (hb c)
  have ht := h _ hd (fun d hd hd' => by
    have hh := hb d hd hd'
    rw [Signed.vanishes cs x hx d hh,Signed.vanishes cs y hy d hh,sub_zero])
    (fun j hj => (hp j).trans (sub_eq_zero.mpr (he j (Finset.mem_union_right _ hj))))
  exact Pivot.equal_marks x y fun j => sub_eq_zero.mp ((hp j).symm.trans (ht j))

theorem even (x : Cipher) (d : Direction) (h : bitRow x d = 0) : Parity.doubled x d = 0 := by
  unfold bitRow at h
  unfold Parity.doubled marks
  generalize coeff x d = u at *
  have hu : ((u.val:ℕ):Z) = u := Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt u.isLt])
  rw [←hu,map_natCast] at h ⊢
  rw [←Nat.cast_ofNat (n := 2),←Nat.cast_mul]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr
    (show 4 ∣ 2*u.val by have hn := (ZMod.natCast_eq_zero_iff _ _).mp h;omega)

theorem recover (cs : List Cipher) (x y : Cipher)
    (hx : (reduce cs).stuck x) (hy : (reduce cs).stuck y)
    (he : ∀ j ∈ (reduce cs).chosen, Parity.doubled x (col (upper j)) =
      Parity.doubled y (col (upper j))) (j : Site) :
    Parity.doubled x (col (upper j)) = Parity.doubled y (col (upper j)) := by
  have h := (valid cs).2.2.2.2 _ (linear_diff x y 2)
    (fun i hi => sub_eq_zero.mpr (he i hi)) (upper j)
  exact sub_eq_zero.mp (h.symm.trans (show Parity.doubled x _ - Parity.doubled y _ = 0 by
    rw [even _ _ (hx j),even _ _ (hy j),sub_zero]))
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
