module
public import FormalProof4FHE.TFHE.PBSDirectSwitch
@[expose] public section
/-! Conventional shared-key NAND. Leaves are fixed while averaging over
the switching masks. Repeated subtrees, including equal children, are allowed. -/
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
open scoped BigOperators Fin.CommRing
noncomputable section

inductive Tree where
  | leaf (ct : Cipher)
  | gate (a b : Tree)

variable (s : Setup stock) (t : Twiddles) (r : RowWords)

def run (W : SwitchMasks) : Tree → Cipher
  | .leaf ct => ct
  | .gate a b => nand s W t r (run W a) (run W b)

def query (a b : Tree) (W : SwitchMasks) :=
  Native.combine .nand (run s t r W a) (run s t r W b)

def past (W : SwitchMasks) : Tree → List Cipher
  | .leaf _ => []
  | .gate a b => query s t r a b W :: (past W a ++ past W b)

theorem preserve (W : SwitchMasks) (d : Direction) (u : Vector) (a : Tree)
    (h : ∀ c ∈ past s t r W a, coeff c d = 0) :
    run s t r (W + move d u) a = run s t r W a ∧
    past s t r (W + move d u) a = past s t r W a := by
  induction a with
  | leaf => exact ⟨rfl,rfl⟩
  | gate a b ha hb =>
    rw [past,List.forall_mem_cons,List.forall_mem_append] at h
    obtain ⟨ra,pa⟩ := ha h.2.1
    obtain ⟨rb,pb⟩ := hb h.2.2
    constructor
    · rw [run,run,ra,rb]
      exact stable s W t r d u _ _ h.1
    · simp only [past,query,ra,rb,pa,pb]

structure Record where
  prior : List Cipher
  current : Cipher

/-- Linear equations over the 16-bit residue ring. A solution leaves
all prior switch responses unchanged and moves the current mask by u. -/
def Free (q : Record) := ∃ d : Direction,
  (∀ c ∈ q.prior, coeff c d = 0) ∧ coeff q.current d = 1

theorem direction_exists (q : Record) : ∃ d : Direction,
    (∀ c ∈ q.prior, coeff c d = 0) ∧ (Free q → coeff q.current d = 1) := by
  by_cases h : Free q
  · obtain ⟨d,hp,hc⟩ := h
    exact ⟨d,hp,fun _ => hc⟩
  refine ⟨0,fun c _ => ?_,fun hf => (h hf).elim⟩
  simp [coeff]

def direction (q : Record) := (direction_exists q).choose

variable (a b : Tree)
def record (W : SwitchMasks) : Record :=
  ⟨past s t r W a ++ past s t r W b,query s t r a b W⟩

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

def observed (W : SwitchMasks) :=
  mask s (keyErrors r) (query s t r a b W) W

theorem observed_move (u : Vector) (W : SwitchMasks) (h : Free (record s t r a b W)) :
    observed s t r a b (translate s t r a b u W) = observed s t r a b W + u := by
  have hc := congrArg Record.current (record_eq s t r a b u W)
  change query s t r a b _ = query s t r a b W at hc
  rw [observed,hc]
  exact mask_move s (keyErrors r) (query s t r a b W) W (direction (record s t r a b W)) u
    ((direction_exists (record s t r a b W)).choose_spec.2 h)

/-- Domination of every nonnegative test, without conditioning on Free.
The direction can depend on the whole preceding execution. -/
theorem dominate (f : Vector → ℝ) (hf : ∀ v, 0 ≤ f v) :
    (𝔼 W, flag (Free (record s t r a b W)) * f (observed s t r a b W)) ≤ 𝔼 u, f u := by
  apply perm_bound _ (perm s t r a b)
  intro W
  change (𝔼 u, flag (Free (record s t r a b (translate s t r a b u W))) *
    f (observed s t r a b (translate s t r a b u W))) ≤ _
  by_cases h : Free (record s t r a b W)
  · simp only [record_eq,flag_true h,one_mul,observed_move s t r a b _ W h]
    exact (Fintype.expect_equiv (Equiv.addLeft (observed s t r a b W)) _ f (fun _ => rfl)).le
  · simp only [record_eq,flag_false h,zero_mul,Fintype.expect_const]
    exact Finset.expect_nonneg fun u _ => hf u
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct
