module
public import FormalProof4FHE.TFHE.PBSHistoryMask
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

variable (s : Setup stock) (t : Twiddles) (R : RingTape) (r : RowWords)

def permits (earlier : List Cipher) : List Cipher → Prop
  | [] => True
  | c::cs => Free ⟨earlier ++ cs,c⟩

def candidate : Tree → Vector → Fin 2048 → Cipher
  | .leaf c, _, _ => c
  | .gate _ _, v, j => extractCipher ((reference s v j (keyErrors r) t).state R stock.n)

theorem reproduce (a b : Tree) (W : SwitchMasks) :
    ∃ j, run (withRing s R) t r W (.gate a b) =
      candidate s t R r (.gate a b) (observed (withRing s R) t r a b W) j := by
  let p := current s t r a b R W
  let v := observed (withRing s R) t r a b W
  let q := reference s v (cell p) (keyErrors r) t
  refine ⟨cell p,?_⟩
  have he : p.state R stock.n = q.state R stock.n := by
    have hp := realized s t r a b R W
    have hq := ref_repr s t r v (cell p)
    refine state_congr R p q (hp.lut.trans hq.lut.symm)
      (pilot_cell s v (cell p) (keyErrors r) t rfl).symm ?_
    intro i old w
    exact (hp.step i old w).trans ((advance_eq s t r p.addr q.addr
      (hp.mask.trans hq.mask.symm) (hp.key.trans hq.key.symm) i old w).trans
        (hq.step i old w).symm)
  rw [run,nand_eq, Native.accumulator_eq _ _ admissible (by decide +kernel) (by decide +kernel),
    ← (t.library stock).accumulator_eq _ admissible (accuracy t) Projected.allowance,
    Numerical.accumulator_eq]
  exact congrArg extractCipher he

theorem candidate_blend (u : RowWords) (a : Tree) (v : Vector) (j : Fin 2048) :
    candidate s t R (blend r u) a v j = candidate s t R r a v j := by
  cases a with
  | leaf => rfl
  | gate a b =>
    let p := reference s v j (keyErrors (blend r u)) t
    let q := reference s v j (keyErrors r) t
    apply congrArg extractCipher
    refine state_congr R p q rfl ((pilot_cell s v j _ t rfl).trans
      (pilot_cell s v j _ t rfl).symm) ?_
    intro i old w
    have hm : p.addr.mask = q.addr.mask := (pilot_mask s v j _).trans (pilot_mask s v j _).symm
    exact (advance_eq s t (blend r u) p.addr q.addr hm rfl i old w).trans (by rfl)

local notation "S" => withRing s R

theorem relax (z a : Tree) (P : List Cipher → Cipher → Cipher → Prop) :
    (𝔼 W, flag (permits (past S t r W z) (past S t r W a) ∧
      P (past S t r W z) (run S t r W z) (run S t r W a))) ≤
    𝔼 W, 𝔼 v, flag (∃ j, P (past S t r W z) (run S t r W z) (candidate s t R r a v j)) := by
  cases a with
  | leaf c =>
    simp only [past,permits,true_and,run,candidate,exists_const,Fintype.expect_const]
    exact le_rfl
  | gate a b =>
    refine le_trans ?_ (peel S t r z a b
      (fun h c v => flag (∃ j, P h c (candidate s t R r (.gate a b) v j)))
      (fun _ _ _ => flag_nonneg _))
    apply Finset.expect_le_expect
    intro W _
    change flag (Free (frame S t r z a b W) ∧ _) ≤ _
    by_cases h : Free (frame S t r z a b W)
    · rw [flag_true h,one_mul]
      apply Dormant.monoFlag
      intro hp
      obtain ⟨j,hj⟩ := reproduce s t R r a b W
      exact ⟨j,hj ▸ hp.2⟩
    rw [flag_false h,zero_mul,flag_false (fun hp => h hp.1)]

def ready (reuse : Bool) (h k : List Cipher) := permits [] h ∧ (reuse = true ∨ permits h k)
def combine (reuse : Bool) (x y : Cipher) := Native.combine .nand x (if reuse then x else y)
def second (reuse : Bool) (a b : Tree) := if reuse then a else b

variable (a b : Tree) (reuse : Bool)
def allowed (W : SwitchMasks) :=
  ready reuse (past S t r W a) (past S t r W (second reuse a b))

def possibilities (p : Vector × Vector) (z : PairIndex) :=
  combine reuse (candidate s t R r a p.1 z.1) (candidate s t R r b p.2 z.2)

theorem joint_test (P : Cipher → Prop) :
    (𝔼 W, flag (allowed s t R r a b reuse W ∧ P (query S t r a (second reuse a b) W))) ≤
    𝔼 p, flag (∃ z, P (possibilities s t R r a b reuse p z)) := by
  let B := if reuse then Tree.leaf 0 else b
  let Q := fun h x y => permits [] h ∧ P (combine reuse x y)
  refine le_trans (b := 𝔼 W, flag (permits (past S t r W a) (past S t r W B) ∧
    Q (past S t r W a) (run S t r W a) (run S t r W B))) ?_
    ((relax s t R r a B Q).trans ?_)
  · apply Finset.expect_le_expect
    intro W _
    apply Dormant.monoFlag
    rintro ⟨⟨h,k⟩,hp⟩
    cases reuse
    · exact ⟨k.resolve_left (by decide),h,hp⟩
    · exact ⟨trivial,h,hp⟩
  rw [Finset.expect_comm,← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm
    (s := (Finset.univ : Finset Vector)) (t := (Finset.univ : Finset Vector))]
  apply Finset.expect_le_expect
  intro v _
  let L := fun (_ : List Cipher) (_ : Cipher) x => ∃ j, P (combine reuse x (candidate s t R r B v j))
  refine le_trans ?_ ((relax s t R r (.leaf 0) a L).trans ?_)
  · apply Finset.expect_le_expect
    intro W _
    apply Dormant.monoFlag
    rintro ⟨j,h,hp⟩
    exact ⟨h,j,hp⟩
  dsimp only [L]
  rw [Fintype.expect_const]
  apply Finset.expect_le_expect
  intro u _
  apply Dormant.monoFlag
  rintro ⟨i,j,h⟩
  cases reuse <;> exact ⟨(i,j),h⟩
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
