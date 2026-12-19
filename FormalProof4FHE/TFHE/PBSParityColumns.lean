module
public import FormalProof4FHE.TFHE.PBSStoppedAccount
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Parity
open Triple.Dormant Double Fiber
open Pivot (Site Col Slot col parts total_size)
open Signed (marks Fingerprint)

/-- Doubling the modulo-four marks keeps exactly the parity of each
of the two switch slots. A lost unit response annihilates these marks
on the exact sixteen-bit kernel of every prior query. -/
def doubled (x : Cipher) : Fingerprint := fun d => 2 * marks x d

theorem vanish (cs : List Cipher) (x : Cipher) (h : ¬Free ⟨cs,x⟩)
    (d : Direction) (hd : nullOn cs d) : doubled x d = 0 := by
  have he := vanished cs x h d hd
  unfold bitRow at he
  unfold doubled marks
  generalize coeff x d = u at *
  have hu : ((u.val:ℕ):Z) = u := Fin.ext (by rw [Fin.val_natCast,Nat.mod_eq_of_lt u.isLt])
  rw [←hu,map_natCast] at he ⊢
  rw [←Nat.cast_ofNat (n := 2),←Nat.cast_mul]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr
    (show 4 ∣ 2*u.val by have hn := (ZMod.natCast_eq_zero_iff _ _).mp he; omega)

theorem choose (cs : List Cipher) :
    ∃ U : Finset Col, U.card ≤ cs.length ∧
      ∀ x y, ¬Free ⟨cs,x⟩ → ¬Free ⟨cs,y⟩ →
        (∀ j ∈ U, doubled x (col j) = doubled y (col j)) →
          ∀ j, doubled x (col j) = doubled y (col j) := by
  let _ : Nonempty Col := ⟨((⟨0,by decide⟩,⟨0,by decide⟩),⟨0,by decide⟩)⟩
  obtain ⟨U,hU,h⟩ := Pivot.select cs [] col (fun _ => by simp [nullOn])
  refine ⟨U,hU,fun x y hx hy he j => sub_eq_zero.mp ?_⟩
  apply h (fun d => doubled x d - doubled y d) _ _ _ j
  · intro d e u
    simp only [doubled,Signed.marks_adjust]
    ring
  · intro d _ hd
    rw [vanish cs x hx d hd,vanish cs y hy d hd,sub_zero]
  exact fun k hk => sub_eq_zero.mpr (he k hk)
end Circuit.Parity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
