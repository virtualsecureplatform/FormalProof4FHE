module
public import FormalProof4FHE.TFHE.PBSFourReference
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Four
open Double
open Triple.Dormant

def dup (x : Cipher) := Native.combine .nand x x

/-- Translate the third switched mask while keeping the first two runs
intact. The head of the second run's history is the doubled first output. -/
theorem peel_three (s : Setup stock) (t : Twiddles) (r : RowWords)
    (R : RingTape) (x : Cipher) (P : Cipher → Cipher → Cipher → Prop) :
    let a := Tree.leaf x
    let b := Tree.gate a a
    let c := Tree.gate b b
    let d := Tree.gate c c
    let S := withRing s R
    (𝔼 W, flag (Free (record S t r a a W) ∧ Free (record S t r b b W) ∧
      Free (record S t r c c W) ∧ P (query S t r b b W) (query S t r c c W)
        (query S t r d d W))) ≤
    𝔼 w, 𝔼 v, 𝔼 u, flag (∃ i j l, P (Double.result s t r u i R)
      (Double.result s t r v j R) (Double.result s t r w l R)) := by
  intro a b c d S
  let Q := fun h : List Cipher => fun y z : Cipher =>
    Free ⟨[],dup x⟩ ∧ permits [] h ∧ P (h.headD 0) (dup y) (dup z)
  refine le_trans ?_ ((relax s t R r c d Q).trans ?_)
  · apply Finset.expect_le_expect
    intro W _
    apply monoFlag
    rintro ⟨ha,hb,hc,hp⟩
    refine ⟨?_,ha,hb,hp⟩
    obtain ⟨g,hg,he⟩ := hc
    refine ⟨g,?_,he⟩
    intro z hz
    apply hg
    change z ∈ past S t r W c ++ past S t r W c
    change z ∈ past S t r W c ++ (past S t r W c ++ past S t r W c) at hz
    exact (List.mem_append.mp hz).elim (List.mem_append_left _) id
  rw [Finset.expect_comm]
  apply Finset.expect_le_expect
  intro w _
  let H := fun y z => ∃ l, P (dup y) (dup z) (Double.result s t r w l R)
  refine le_trans ?_ (peel_pair t r s R x H)
  apply Finset.expect_le_expect
  intro W _
  apply monoFlag
  rintro ⟨l,ha,hb,hp⟩
  exact ⟨ha,hb,l,hp⟩

variable (t : Twiddles) (bits : Fin 1 → Bool) (k : Secret)
  (e : Fin 1 → Word) (r : RowWords) (m : MasksIn 1) (R : RingTape)

def blocked4 (v : Batch 1) :=
  let d := tree (inputs bits v.1 v.2.1) (chain 3) 0
  ¬ blocked t bits v ∧ ¬ stuck t bits v ∧
    ¬ Free (record (withRing (secret v.1) v.2.2.1) t v.2.2.2.2 d d v.2.2.2.1)

theorem domination4 :
    (𝔼 W, flag (blocked4 t bits (k,(m,e),R,W,r))) ≤
      𝔼 w, 𝔼 v, 𝔼 u, flag (possible4 k bits e t r u v w R m) := by
  let x := inputs bits k (m,e) 0
  let a := Tree.leaf x
  let b := Tree.gate a a
  let c := Tree.gate b b
  let d := Tree.gate c c
  let S := withRing (secret k) R
  refine le_trans ?_ (peel_three (secret k) t r R x (depends (firstQuery k bits e m)))
  apply Finset.expect_le_expect
  intro W _
  apply monoFlag
  rintro ⟨hb,hs,hw⟩
  have hx : active (firstQuery k bits e m) := not_not.mp (not_or.mp hb).1
  have hy : Free (record S t r b b W) := not_not.mp (not_or.mp hb).2
  have hz : Free (record S t r c c W) := not_not.mp fun hn => hs ⟨hb,hn⟩
  refine ⟨available _ hx,hy,hz,?_⟩
  apply cases4 _ _ _ _ hx hy
  · obtain ⟨z,hp,he⟩ := hz
    refine ⟨z,?_,he⟩
    intro u hu
    apply hp
    change u ∈ past S t r W c ++ past S t r W c
    change u ∈ [query S t r a a W,query S t r b b W] at hu
    simp only [c,b,a,past,List.mem_append,List.mem_cons,List.not_mem_nil,
      or_false,or_self] at hu ⊢
    exact hu.symm
  rintro ⟨z,hp,he⟩
  refine hw ⟨z,?_,he⟩
  change ∀ u ∈ past S t r W d ++ past S t r W d, coeff u z = 0
  intro u hu
  have hh : u ∈ past S t r W d := (List.mem_append.mp hu).elim id id
  apply hp
  change u ∈ [query S t r a a W,query S t r b b W,query S t r c c W]
  simp only [d,c,b,a,past,List.mem_append,List.mem_cons,List.not_mem_nil,
    or_false,or_self] at hh ⊢
  rcases hh with h|h|h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  exact Or.inl h

end Circuit.Four
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
