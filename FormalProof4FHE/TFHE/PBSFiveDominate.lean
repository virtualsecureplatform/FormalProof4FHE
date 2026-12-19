module
public import FormalProof4FHE.TFHE.PBSFivePeel
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Five
open Double Four Triple.Dormant
variable (t : Twiddles) (bits : Fin 1 → Bool) (k : Secret)
  (e : Fin 1 → Word) (r : RowWords) (m : MasksIn 1) (R : RingTape)

def blocked5 (v : Batch 1) :=
  let d := tree (inputs bits v.1 v.2.1) (chain 4) 0
  ¬ unavailable t bits v ∧
    ¬ Stride.Shiftable (record (withRing (secret v.1) v.2.2.1) t v.2.2.2.2 d d v.2.2.2.1)

theorem domination5 :
    (𝔼 W, flag (blocked5 t bits (k,(m,e),R,W,r))) ≤
      𝔼 f, 𝔼 w, 𝔼 v, 𝔼 u, flag (possible5 k bits e t r u v w f R m) := by
  let x := inputs bits k (m,e) 0
  let a := Tree.leaf x
  let b := Tree.gate a a
  let c := Tree.gate b b
  let d := Tree.gate c c
  let f := Tree.gate d d
  let S := withRing (secret k) R
  refine le_trans ?_ (peel_four (secret k) t r R x (depends5 (firstQuery k bits e m)))
  apply Finset.expect_le_expect
  intro W _
  apply monoFlag
  rintro ⟨hn,hf⟩
  obtain ⟨hb,hs,hd⟩ := (show ¬ blocked t bits (k,(m,e),R,W,r) ∧ ¬ stuck t bits (k,(m,e),R,W,r) ∧
    ¬ blocked4 t bits (k,(m,e),R,W,r) from ⟨(not_or.mp hn).1,not_or.mp (not_or.mp hn).2⟩)
  have hx : active (firstQuery k bits e m) := not_not.mp (not_or.mp hb).1
  have hy : Free (record S t r b b W) := not_not.mp (not_or.mp hb).2
  have hz : Free (record S t r c c W) := not_not.mp fun hn => hs ⟨hb,hn⟩
  have hw : Free (record S t r d d W) := not_not.mp fun hn => hd ⟨hb,hs,hn⟩
  refine ⟨available _ hx,hy,hz,hw,?_⟩
  apply cases5 _ _ _ _ _ hx hy
  · obtain ⟨z,hp,he⟩ := hz
    refine ⟨z,?_,he⟩
    intro u hu
    apply hp
    change u ∈ past S t r W c ++ past S t r W c
    change u ∈ [query S t r a a W,query S t r b b W] at hu
    simp only [c,b,a,past,List.mem_append,List.mem_cons,List.not_mem_nil,
      or_false,or_self] at hu ⊢
    exact hu.symm
  · obtain ⟨z,hp,he⟩ := hw
    refine ⟨z,?_,he⟩
    intro u hu
    apply hp
    change u ∈ past S t r W d ++ past S t r W d
    change u ∈ [query S t r a a W,query S t r b b W,query S t r c c W] at hu
    simp only [d,c,b,a,past,List.mem_append,List.mem_cons,List.not_mem_nil,
      or_false,or_self] at hu ⊢
    rcases hu with h|h|h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    exact Or.inl h
  rintro ⟨z,hp,he⟩
  refine hf ⟨z,?_,he⟩
  change ∀ u ∈ past S t r W f ++ past S t r W f, coeff u z = 0
  intro u hu
  have hh : u ∈ past S t r W f := (List.mem_append.mp hu).elim id id
  apply hp
  change u ∈ [query S t r a a W,query S t r b b W,query S t r c c W,query S t r d d W]
  simp only [f,d,c,b,a,past,List.mem_append,List.mem_cons,List.not_mem_nil,
    or_false,or_self] at hh ⊢
  rcases hh with h|h|h|h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  exact Or.inl h

end Circuit.Five
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
