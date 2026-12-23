module
public import FormalProof4FHE.TFHE.PBSFourStepFrame
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace FourStep
open Triple.Dormant

variable (s : Setup stock) (t : Twiddles) (R : RingTape) (r : RowWords)
local notation "S" => withRing s R

def permitted (earlier : List Cipher) : List Cipher → Prop
  | [] => True
  | c::cs => Stride.Shiftable ⟨earlier ++ cs,c⟩

theorem vary (z a : Tree) (P : List Cipher → Cipher → Cipher → Prop) :
    (𝔼 W, flag (permitted (past S t r W z) (past S t r W a) ∧
      P (past S t r W z) (run S t r W z) (run S t r W a))) ≤
    𝔼 W, 𝔼 v, flag (∃ j, P (past S t r W z) (run S t r W z) (candidate s t R r a v j)) := by
  cases a with
  | leaf c =>
    simp only [past,permitted,true_and,run,candidate,exists_const,Fintype.expect_const]
    exact le_rfl
  | gate a b =>
    refine le_trans ?_ (integrate S t r z a b
      (fun h c v => flag (∃ j, P h c (candidate s t R r (.gate a b) v j)))
      (fun _ _ _ => flag_nonneg _) (by
        intro h c u v hv
        simp only [Stride.candidate_same s t r R _ _ hv]))
    apply Finset.expect_le_expect
    intro W _
    change flag (Stride.Shiftable (frame S t r z a b W) ∧ _) ≤ _
    by_cases h : Stride.Shiftable (frame S t r z a b W)
    · rw [flag_true h,one_mul]
      apply Dormant.monoFlag
      intro hp
      obtain ⟨j,hj⟩ := reproduce s t R r a b W
      exact ⟨j,hj ▸ hp.2⟩
    rw [flag_false h,zero_mul,flag_false (fun hp => h hp.1)]


variable (a b : Tree) (reuse : Bool)
def allowed4 (W : SwitchMasks) :=
  let h := past S t r W a
  permitted [] h ∧ (reuse = true ∨ permitted h (past S t r W (second reuse a b)))

theorem draw (P : Cipher → Prop) :
    (𝔼 W, flag (allowed4 s t R r a b reuse W ∧ P (query S t r a (second reuse a b) W))) ≤
    𝔼 p, flag (∃ z, P (possibilities s t R r a b reuse p z)) := by
  let B := if reuse then Tree.leaf 0 else b
  let Q := fun h x y => permitted [] h ∧ P (combine reuse x y)
  refine le_trans (b := 𝔼 W, flag (permitted (past S t r W a) (past S t r W B) ∧
    Q (past S t r W a) (run S t r W a) (run S t r W B))) ?_
    ((vary s t R r a B Q).trans ?_)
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
  refine le_trans ?_ ((vary s t R r (.leaf 0) a L).trans ?_)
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
end FourStep
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
