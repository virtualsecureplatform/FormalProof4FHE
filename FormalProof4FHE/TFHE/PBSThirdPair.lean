module
public import FormalProof4FHE.TFHE.PBSThirdAngle
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Double
open Triple.Dormant

variable (t : Twiddles) (r : RowWords) (k : Secret) (bits : Fin 1 → Bool)
  (e : Fin 1 → Word)

def refRelation (u v : Vector) (R : RingTape) (m : MasksIn 1) (i j : Fin 2048) :=
  badRelation k bits e m (result (secret k) t r u i R) (result (secret k) t r v j R)

theorem fixed_cells (i j : Fin 2048) :
    (𝔼 v, 𝔼 u, 𝔼 R, 𝔼 m, flag (refRelation t r k bits e u v R m i j)) ≤ 513/2^76 := by
  let s := secret k
  refine le_trans (b := 𝔼 v, 𝔼 u, 𝔼 R, (flag (¬ active (result s t r v j R)) +
    flag (sameBits (result s t r u i R) (result s t r v j R)) + 1/2^79)) ?_ ?_
  · apply Finset.expect_le_expect
    intro v _
    apply Finset.expect_le_expect
    intro u _
    apply Finset.expect_le_expect
    exact fun R _ => relation_bound k bits e _ _
  simp only [Finset.expect_add_distrib,Fintype.expect_const]
  have hs := Finset.expect_le Finset.univ_nonempty
    (fun v _ => common_bound s t r i j v)
  exact (add_le_add_left (add_le_add (inactive s t r j) hs) _).trans (by norm_num)

def possibleRelation (u v : Vector) (R : RingTape) (m : MasksIn 1) :=
  ∃ i j, refRelation t r k bits e u v R m i j

theorem all_cells :
    (𝔼 v, 𝔼 u, 𝔼 R, 𝔼 m, flag (possibleRelation t r k bits e u v R m)) ≤ 513/2^54 := by
  refine le_trans (b := 𝔼 v, 𝔼 u, 𝔼 R, 𝔼 m,
    ∑ i, ∑ j, flag (refRelation t r k bits e u v R m i j)) ?_ ?_
  · apply Finset.expect_le_expect
    intro v _
    apply Finset.expect_le_expect
    intro u _
    apply Finset.expect_le_expect
    intro R _
    apply Finset.expect_le_expect
    intro m _
    exact (union_flags (fun i => ∃ j, refRelation t r k bits e u v R m i j)).trans
      (Finset.sum_le_sum fun i _ => union_flags _)
  simp only [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
    fixed_cells t r k bits e i j))).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

/-- Peel two consecutive queries in reverse order. The translation for
the second preserves the input and output of the first. No independence
is assumed for the paired outputs. -/
theorem peel_pair (s : Setup stock) (R : RingTape) (x : Cipher) (P : Cipher → Cipher → Prop) :
    let a := Tree.leaf x
    let b := Tree.gate a a
    let c := Tree.gate b b
    let S := withRing s R
    (𝔼 W, flag (Free (record S t r a a W) ∧ Free (record S t r b b W) ∧
      P (run S t r W b) (run S t r W c))) ≤
    𝔼 v, 𝔼 u, flag (∃ i j, P (candidate s t R r b u i) (candidate s t R r c v j)) := by
  intro a b c S
  let Q := fun h : List Cipher => fun y z : Cipher => permits [] h ∧ P y z
  refine le_trans ?_ ((relax s t R r b c Q).trans ?_)
  · apply Finset.expect_le_expect
    intro W _
    apply monoFlag
    rintro ⟨ha,hb,hp⟩
    refine ⟨?_,ha,hp⟩
    obtain ⟨d,hd,he⟩ := hb
    refine ⟨d,?_,he⟩
    intro z hz
    apply hd
    change z ∈ past S t r W b ++ past S t r W b
    change z ∈ past S t r W b ++ (past S t r W b ++ past S t r W b) at hz
    exact (List.mem_append.mp hz).elim (List.mem_append_left _) id
  rw [Finset.expect_comm]
  apply Finset.expect_le_expect
  intro v _
  let H := fun (_ : List Cipher) (_ y : Cipher) => ∃ j, P y (candidate s t R r c v j)
  have hh := relax s t R r a b H
  simp only [H,Fintype.expect_const] at hh
  refine le_trans ?_ hh
  apply Finset.expect_le_expect
  intro W _
  apply monoFlag
  rintro ⟨j,h,hp⟩
  exact ⟨h,j,hp⟩

end Circuit.Double
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
