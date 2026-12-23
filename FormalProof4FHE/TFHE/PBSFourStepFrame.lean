module
public import FormalProof4FHE.TFHE.PBSSignedTail
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace FourStep
open Triple.Dormant

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (z a b : Tree)
def translate (v : Vector) (W : SwitchMasks) :=
  W + move (Stride.direction (frame s t r z a b W)) v

theorem fixed (v : Vector) (W : SwitchMasks) :
    let V := translate s t r z a b v W
    frame s t r z a b V = frame s t r z a b W ∧
    past s t r V z = past s t r W z ∧ run s t r V z = run s t r W z := by
  let q := frame s t r z a b W
  have h : ∀ c ∈ past s t r W z ++ (past s t r W a ++ past s t r W b),
      coeff c (Stride.direction q) = 0 := (Stride.direction_exists q).choose_spec.1
  simp only [List.forall_mem_append] at h
  obtain ⟨rz,pz⟩ := preserve s t r W _ v z h.1
  obtain ⟨ra,pa⟩ := preserve s t r W _ v a h.2.1
  obtain ⟨rb,pb⟩ := preserve s t r W _ v b h.2.2
  refine ⟨?_,pz,rz⟩
  exact congrArg₂ Record.mk (congrArg₂ List.append pz (congrArg₂ List.append pa pb))
    (congrArg₂ (Native.combine .nand) ra rb)

def permute (v : Vector) : Equiv.Perm SwitchMasks :=
  Equiv.ofBijective (translate s t r z a b v) (Finite.injective_iff_bijective.mp (by
    intro W V h
    have he := (fixed s t r z a b v W).1.symm.trans
      ((congrArg (frame s t r z a b) h).trans (fixed s t r z a b v V).1)
    unfold translate at h
    rw [he] at h
    exact add_right_cancel h))


theorem changed (u : Vector) (W : SwitchMasks) (h : Stride.Shiftable (frame s t r z a b W)) :
    observed s t r a b (translate s t r z a b u W) =
      observed s t r a b W + fun i => 4*u i := by
  have hc := congrArg Record.current (fixed s t r z a b u W).1
  change query s t r a b _ = query s t r a b W at hc
  rw [observed,hc]
  funext i
  let q := frame s t r z a b W
  have he := Direct.delta s (keyErrors r) (query s t r a b W) W (Stride.direction q) u (some i)
  have ht : coeff (query s t r a b W) (Stride.direction q) = 4 :=
    (Stride.direction_exists q).choose_spec.2 h
  rw [ht] at he
  exact he

theorem integrate (f : List Cipher → Cipher → Vector → ℝ) (hf : ∀ h c v, 0 ≤ f h c v)
    (hg : ∀ h c u v, Stride.Same u v → f h c u = f h c v) :
    (𝔼 W, flag (Stride.Shiftable (frame s t r z a b W)) *
      f (past s t r W z) (run s t r W z) (observed s t r a b W)) ≤
      𝔼 W, 𝔼 v, f (past s t r W z) (run s t r W z) v := by
  rw [average_shift (fun u => permute s t r z a b (Stride.coarse u))]
  apply Finset.expect_le_expect
  intro W _
  simp only [permute,Equiv.ofBijective_apply,(fixed s t r z a b _ W).1,
    (fixed s t r z a b _ W).2.1,(fixed s t r z a b _ W).2.2]
  by_cases h : Stride.Shiftable (frame s t r z a b W)
  · simp only [flag_true h,one_mul,changed s t r z a b _ W h]
    let v := observed s t r a b W
    exact (Fintype.expect_equiv (Equiv.addLeft (Stride.floor4 v)) _ _
      (fun u => hg _ _ _ _ (Stride.aligned v u))).le
  simp only [flag_false h,zero_mul,Fintype.expect_const]
  exact Finset.expect_nonneg fun v _ => hf _ _ v

end FourStep
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
