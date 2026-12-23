module
public import FormalProof4FHE.TFHE.PBSFeedback
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (z a b : Tree)

/-- Move a root's response while preserving the entire other subtree z. -/
def frame (W : SwitchMasks) : Record :=
  ⟨past s t r W z ++ (record s t r a b W).prior, query s t r a b W⟩

def slide (v : Vector) (W : SwitchMasks) :=
  W + move (direction (frame s t r z a b W)) v

theorem fixed (v : Vector) (W : SwitchMasks) :
    let V := slide s t r z a b v W
    frame s t r z a b V = frame s t r z a b W ∧
    past s t r V z = past s t r W z ∧ run s t r V z = run s t r W z := by
  let q := frame s t r z a b W
  have h : ∀ c ∈ past s t r W z ++ (past s t r W a ++ past s t r W b),
      coeff c (direction q) = 0 := (direction_exists q).choose_spec.1
  simp only [List.forall_mem_append] at h
  obtain ⟨rz,pz⟩ := preserve s t r W _ v z h.1
  obtain ⟨ra,pa⟩ := preserve s t r W _ v a h.2.1
  obtain ⟨rb,pb⟩ := preserve s t r W _ v b h.2.2
  refine ⟨?_,pz,rz⟩
  exact congrArg₂ Record.mk (congrArg₂ List.append pz (congrArg₂ List.append pa pb))
    (congrArg₂ (Native.combine .nand) ra rb)

def shift (v : Vector) : Equiv.Perm SwitchMasks :=
  Equiv.ofBijective (slide s t r z a b v) (Finite.injective_iff_bijective.mp (by
    intro W V h
    have he := (fixed s t r z a b v W).1.symm.trans
      ((congrArg (frame s t r z a b) h).trans (fixed s t r z a b v V).1)
    unfold slide at h
    rw [he] at h
    exact add_right_cancel h))

theorem shifted (v : Vector) (W : SwitchMasks) (h : Free (frame s t r z a b W)) :
    observed s t r a b (slide s t r z a b v W) = observed s t r a b W + v := by
  have hc := congrArg Record.current (fixed s t r z a b v W).1
  change query s t r a b _ = query s t r a b W at hc
  rw [observed,hc]
  exact mask_move s (keyErrors r) (query s t r a b W) W (direction (frame s t r z a b W)) v
    ((direction_exists (frame s t r z a b W)).choose_spec.2 h)

theorem average_shift {α : Type} [Fintype α] [Nonempty α]
    (e : Vector → Equiv.Perm α) (f : α → ℝ) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 v, f (e v x) := by
  rw [Finset.expect_comm]
  have he (v : Vector) : (𝔼 x, f (e v x)) = 𝔼 x, f x :=
    Fintype.expect_equiv (e v) _ _ (fun _ => rfl)
  simp only [he,Fintype.expect_const]

/-- Unnormalized domination, retaining the other subtree's output and trace. -/
theorem peel (f : List Cipher → Cipher → Vector → ℝ) (hf : ∀ h c v, 0 ≤ f h c v) :
    (𝔼 W, flag (Free (frame s t r z a b W)) *
      f (past s t r W z) (run s t r W z) (observed s t r a b W)) ≤
      𝔼 W, 𝔼 v, f (past s t r W z) (run s t r W z) v := by
  rw [average_shift (shift s t r z a b)]
  apply Finset.expect_le_expect
  intro W _
  simp only [shift,Equiv.ofBijective_apply,(fixed s t r z a b _ W).1,
    (fixed s t r z a b _ W).2.1,(fixed s t r z a b _ W).2.2]
  by_cases h : Free (frame s t r z a b W)
  · simp only [flag_true h,one_mul,shifted s t r z a b _ W h]
    exact (Fintype.expect_equiv (Equiv.addLeft (observed s t r a b W)) _ _ (fun _ => rfl)).le
  simp only [flag_false h,zero_mul,Fintype.expect_const]
  exact Finset.expect_nonneg fun v _ => hf _ _ v
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
