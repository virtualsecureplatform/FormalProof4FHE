module
public import FormalProof4FHE.TFHE.PBSFiveReference
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Five
open Double Four Triple.Dormant

/-- Dominate four adaptive calls by four averaged reference vectors,
leaving all earlier observed outputs and the common ring tape intact. -/
theorem peel_four (s : Setup stock) (t : Twiddles) (r : RowWords)
    (R : RingTape) (x : Cipher) (P : Cipher → Cipher → Cipher → Cipher → Prop) :
    let a := Tree.leaf x
    let b := Tree.gate a a
    let c := Tree.gate b b
    let d := Tree.gate c c
    let e := Tree.gate d d
    let S := withRing s R
    (𝔼 W, flag (Free (record S t r a a W) ∧ Free (record S t r b b W) ∧
      Free (record S t r c c W) ∧ Free (record S t r d d W) ∧
      P (query S t r b b W) (query S t r c c W)
        (query S t r d d W) (query S t r e e W))) ≤
    𝔼 f, 𝔼 w, 𝔼 v, 𝔼 u, flag (∃ i j l n, P (Double.result s t r u i R)
      (Double.result s t r v j R) (Double.result s t r w l R) (Double.result s t r f n R)) := by
  intro a b c d e S
  let Q := fun h : List Cipher => fun y z : Cipher =>
    Free ⟨[],dup x⟩ ∧ Free ⟨[dup x,dup x],h.tail.headD 0⟩ ∧ permits [] h ∧
    P (h.tail.headD 0) (h.headD 0) (dup y) (dup z)
  refine le_trans ?_ ((relax s t R r d e Q).trans ?_)
  · apply Finset.expect_le_expect
    intro W _
    apply monoFlag
    rintro ⟨ha,hb,hc,hd,hp⟩
    refine ⟨?_,ha,hb,hc,hp⟩
    obtain ⟨g,hg,he⟩ := hd
    refine ⟨g,?_,he⟩
    intro z hz
    apply hg
    change z ∈ past S t r W d ++ past S t r W d
    change z ∈ past S t r W d ++ (past S t r W d ++ past S t r W d) at hz
    exact (List.mem_append.mp hz).elim (List.mem_append_left _) id
  rw [Finset.expect_comm]
  apply Finset.expect_le_expect
  intro f _
  let H := fun x y z => ∃ n, P x y z (Double.result s t r f n R)
  refine le_trans ?_ (peel_three s t r R x H)
  apply Finset.expect_le_expect
  intro W _
  apply monoFlag
  rintro ⟨n,ha,hb,hc,hp⟩
  exact ⟨ha,hb,hc,n,hp⟩


end Circuit.Five
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
