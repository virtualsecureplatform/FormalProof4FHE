module
public import FormalProof4FHE.TFHE.PBSTripleChild
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

namespace Triple

abbrev Draw3 := Prefix × Prefix × SwitchMasks
variable (s : Setup stock) (t : Twiddles) (r : RowWords) (a b : Child) (reuse : Bool)

def pair (w : Draw3) : Cipher × Cipher :=
  let y := out s a w.1 t r w.2.2
  (y,if reuse then y else out s b w.2.1 t r w.2.2)

def parent (w : Draw3) :=
  let v := pair s t r a b reuse w
  Native.combine .nand v.1 v.2

def trans (d : Direction) (u : Vector) : Equiv.Perm Draw3 :=
  (adjust s a d u).prodCongr ((adjust s b d u).prodCongr (Equiv.addRight (move d u)))

theorem fixed (w : Draw3) (d : Direction) (u : Vector) :
    parent s t r a b reuse (trans s a b d u w) = parent s t r a b reuse w := by
  simp only [parent,pair,trans,Equiv.prodCongr_apply,Equiv.coe_addRight,Prod.map,invariant]

def active (ct : Cipher) := ∃ i j, digit i j ct ≠ 0

theorem available (ct : Cipher) (h : active ct) : Free ⟨[],ct⟩ := by
  obtain ⟨i,j,h⟩ := h
  have hs : slot (digit i j ct) < halfStep stock.ksBits :=
    active_slot_lt _ _ _ _ h
  exact unused i j ⟨_,hs⟩ _ h rfl (by simp)

def select (w : Draw3) := direction ⟨[],parent s t r a b reuse w⟩

def vary (u : Vector) (w : Draw3) :=
  trans s a b (select s t r a b reuse w) u w

def shuffle (u : Vector) : Equiv.Perm Draw3 :=
  Equiv.ofBijective (vary s t r a b reuse u) (Finite.injective_iff_bijective.mp (by
    intro w z h
    have he := congrArg (parent s t r a b reuse) h
    simp only [vary,fixed] at he
    unfold vary select at h
    rw [he] at h
    exact Equiv.injective _ h))

def seen (w : Draw3) := mask s (keyErrors r) (parent s t r a b reuse w) w.2.2
def live (w : Draw3) := active (parent s t r a b reuse w)

theorem uniform_mask (f : Vector → ℝ) (hf : ∀ u, 0 ≤ f u) :
    (𝔼 w, flag (live s t r a b reuse w) * f (seen s t r a b reuse w)) ≤ 𝔼 u, f u := by
  apply perm_bound _ (shuffle s t r a b reuse)
  intro w
  change (𝔼 u, flag (live s t r a b reuse (vary s t r a b reuse u w)) *
    f (seen s t r a b reuse (vary s t r a b reuse u w))) ≤ _
  simp only [live,seen,vary,fixed]
  by_cases h : active (parent s t r a b reuse w)
  · have hc : coeff (parent s t r a b reuse w) (select s t r a b reuse w) = 1 :=
      (direction_exists ⟨[],parent s t r a b reuse w⟩).choose_spec.2 (available (parent s t r a b reuse w) h)
    simp only [flag_true h,one_mul,trans,Equiv.prodCongr_apply,Equiv.coe_addRight,Prod.map,mask_move _ _ _ _ _ _ hc]
    exact (Fintype.expect_equiv (Equiv.addLeft (seen s t r a b reuse w)) _ f (fun _ => rfl)).le
  · simp only [flag_false h,zero_mul,Fintype.expect_const]
    exact Finset.expect_nonneg fun u _ => hf u

end Triple
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
