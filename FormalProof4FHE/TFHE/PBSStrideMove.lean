module
public import FormalProof4FHE.TFHE.PBSAggregateFour
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Stride
open Triple.Dormant
def Shiftable (q : Record) := ∃ d : Direction,
  (∀ c ∈ q.prior, coeff c d = 0) ∧ coeff q.current d = 4

theorem direction_exists (q : Record) : ∃ d : Direction,
    (∀ c ∈ q.prior, coeff c d = 0) ∧ (Shiftable q → coeff q.current d = 4) := by
  by_cases h : Shiftable q
  · obtain ⟨d,hp,hc⟩ := h
    exact ⟨d,hp,fun _ => hc⟩
  refine ⟨0,fun c _ => ?_,fun hf => (h hf).elim⟩
  simp [coeff]

def direction (q : Record) := (direction_exists q).choose

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (a b : Tree)
def translate (u : Vector) (W : SwitchMasks) :=
  W + move (direction (record s t r a b W)) u

theorem record_eq (u : Vector) (W : SwitchMasks) :
    record s t r a b (translate s t r a b u W) = record s t r a b W := by
  let q := record s t r a b W
  have hh : ∀ c ∈ past s t r W a ++ past s t r W b, coeff c (direction q) = 0 :=
    (direction_exists q).choose_spec.1
  rw [List.forall_mem_append] at hh
  obtain ⟨ra,pa⟩ := preserve s t r W _ u a hh.1
  obtain ⟨rb,pb⟩ := preserve s t r W _ u b hh.2
  change record s t r a b (W + move (direction q) u) = q
  exact congrArg₂ Record.mk (congrArg₂ List.append pa pb)
    (congrArg₂ (Native.combine .nand) ra rb)

def perm (u : Vector) : Equiv.Perm SwitchMasks :=
  Equiv.ofBijective (translate s t r a b u) (Finite.injective_iff_bijective.mp (by
    intro W V h
    have he := (record_eq s t r a b u W).symm.trans
      ((congrArg (record s t r a b) h).trans (record_eq s t r a b u V))
    unfold translate at h
    rw [he] at h
    exact add_right_cancel h))

theorem observed_move (u : Vector) (W : SwitchMasks) (h : Shiftable (record s t r a b W)) :
    observed s t r a b (translate s t r a b u W) = observed s t r a b W + fun i => 4 * u i := by
  have hc := congrArg Record.current (record_eq s t r a b u W)
  change query s t r a b _ = query s t r a b W at hc
  rw [observed,hc]
  funext i
  let q := record s t r a b W
  have he := delta s (keyErrors r) (query s t r a b W) W (direction q) u (some i)
  have ht : coeff (query s t r a b W) (direction q) = 4 := (direction_exists q).choose_spec.2 h
  rw [ht] at he
  exact he

/-- A step of four suffices to randomize all retained angle bits.
The two discarded low bits can have an arbitrary joint distribution. -/
def Same (v w : Vector) := ∀ i, nearest (v i).val 5 = nearest (w i).val 5

def coarse (u : Vector) : Vector := fun i => ((u i).val / 4 : ℕ)
def floor4 (u : Vector) : Vector := fun i => 4 * coarse u i

theorem aligned (v u : Vector) : Same (v + floor4 u) (floor4 v + u) := by
  intro i
  simp only [nearest,Pi.add_apply,floor4,coarse,Fin.val_add,Fin.val_mul,Fin.val_natCast,
    show halfStep 5 = 16 from rfl,show (4:Z).val = 4 from rfl]
  have hv : (v i).val < 65536 := (v i).isLt
  have hu : (u i).val < 65536 := (u i).isLt
  norm_num
  omega

theorem dominate (f : Vector → ℝ) (hf : ∀ v, 0 ≤ f v)
    (hg : ∀ u v, Same u v → f u = f v) :
    (𝔼 W, flag (Shiftable (record s t r a b W)) * f (observed s t r a b W)) ≤ 𝔼 u, f u := by
  apply perm_bound _ (fun u => perm s t r a b (coarse u))
  intro W
  change (𝔼 u, flag (Shiftable (record s t r a b (translate s t r a b (coarse u) W))) *
    f (observed s t r a b (translate s t r a b (coarse u) W))) ≤ _
  by_cases h : Shiftable (record s t r a b W)
  · simp only [record_eq,flag_true h,one_mul,observed_move s t r a b _ W h]
    let v := observed s t r a b W
    exact (Fintype.expect_equiv (Equiv.addLeft (floor4 v)) _ f (fun u => hg _ _ (aligned v u))).le
  · simp only [record_eq,flag_false h,zero_mul,Fintype.expect_const]
    exact Finset.expect_nonneg fun u _ => hf u

end Stride
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
