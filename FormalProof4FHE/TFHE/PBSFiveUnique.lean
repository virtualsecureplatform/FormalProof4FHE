module
public import FormalProof4FHE.TFHE.PBSFiveCollision
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Five
open Double Four Triple.Dormant

def lateIdx (i : Fin 16) : RoundIdx :=
  ⟨i.val+16,by change _ < 630;omega⟩

abbrev Choices := Fin 16 → Fin 2048

def scatter (y : Choices) : Vector := fun i =>
  ⟨32*(y ⟨i.val%16,by omega⟩).val,by omega⟩

theorem scatter_val (i : Fin 16) (y : Choices) :
    (scatter y (lateIdx i)).val = 32*(y i).val := by
  have he : (⟨(lateIdx i).val%16,by omega⟩ : Fin 16) = i := by
    apply Fin.ext
    simp only [lateIdx,Fin.val_mk]
    omega
  simp only [scatter,he]

variable (s : Setup stock) (t : Twiddles) (r : RowWords) (j : Fin 2048)

theorem same_ref (u v : Vector) (R : RingTape)
    (hn : ¬ exceptionalMask s t r u R)
    (he : identical (refTrial s t r u j) (refTrial s t r v j) R stock.n) (i : Fin 16) :
    (nearest (u (lateIdx i)).val 5 - nearest (v (lateIdx i)).val 5) % 2048 = 0 := by
  let p := refTrial s t r u j
  let z := refTrial s t r v j
  have hp : p.addr.mask = lift u := pilot_mask s u j _
  have hz : z.addr.mask = lift v := pilot_mask s v j _
  obtain ⟨g,hg⟩ := not_forall.mp (show ¬ still u from fun h => hn (.inl h))
  have hs : p.started (lateIdx i).val := by
    refine ⟨pos false g,?_,initial_live _ _ ?_⟩
    · simp [pos,lateIdx];omega
    rw [angle,hp]
    exact hg
  have hb : |angle p.addr (lateIdx i) - angle z.addr (lateIdx i)| ≤ 2048 := by
    rw [angle,angle,hp,hz,show stock.lowBits-11 = 5 by rfl,abs_le]
    norm_num [nearest,halfStep,lift]
    have hu : (u (lateIdx i)).val < 65536 := (u _).isLt
    have hv : (v (lateIdx i)).val < 65536 := (v _).isLt
    omega
  have h := same_angle p z R (fun hd => hn (.inr ⟨j,hd⟩)) rfl _ hs he hb
  rw [angle,angle,hp,hz] at h
  exact h

theorem unique_fourth (q : Choice) (a b c : Trial) (R : RingTape) :
    (𝔼 u, flag (¬ exceptionalMask s t r u R ∧
      fullCancel q a b c (refTrial s t r u j) R)) ≤ 1/2^176 := by
  apply perm_bound _ (fun y => Equiv.addRight (scatter y))
  intro u
  refine (unique_bound _ ?_).trans ?_
  · intro y z hy hz
    funext i
    apply Fin.ext
    let k := lateIdx i
    have hs (x : Choices) :
        nearest ((u + scatter x) k).val 5 ≡
        nearest (u k).val 5 + (x i).val [ZMOD 2048] := by
      refine nearest_mod _ _ (scatter x k) ?_ _ (scatter_val i x)
      simp [Z]
    have h₁ := hs y
    have h₂ := hs z
    have h₃ : (nearest ((u + scatter y) k).val 5 -
        nearest ((u + scatter z) k).val 5) % 2048 = 0 :=
      same_ref s t r j (u+scatter y) (u+scatter z) R hy.1
        (fourth_unique q a b c _ _ R hy.2 hz.2) i
    unfold Int.ModEq at h₁ h₂
    omega
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  norm_num

end Circuit.Five
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
