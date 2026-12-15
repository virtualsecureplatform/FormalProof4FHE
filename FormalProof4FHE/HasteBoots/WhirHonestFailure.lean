module
public import FormalProof4FHE.HasteBoots.WhirHonestReplay

@[expose] public section
/-! Classify failure along the actual auxiliary path. Later inputs
are constrained only when all earlier steps returned successfully. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFailure
open InputIndexedOracle NativeTranscript
open WhirHonestChain
open WhirOodBinding (Auxiliary put)
open WhirHonestStage (Failure failed)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (w : World) (c : Setup) (ns : Nonces)

def Rejected :=
  Failure aux.first w 0 c.fuel (state0 c) (row0 c) c.pre (tree w c aux.second 1) ns.one ∨
  ∃ x, first aux w c ns.one = some x ∧
    (Failure aux.second w 1 c.fuel (state1 aux w c x) (row1 c x) x.out.reply.post
      (tree w c aux.third 2) ns.two ∨
    ∃ y, second aux w c x ns.two = some y ∧
      (Failure aux.third w 2 c.fuel (state2 aux w c x y) (row2 c x y) y.out.reply.post
        (root3 aux w c) ns.three ∨
      ∃ z, third aux w c x y ns.three = some z ∧
        (WhirHonestExecute.Stalled w aux.last.profile 3 c.fuel 1
          (put (state3 aux w c x y z) (row3 c x y z)) 0 z.out.reply.post ∨
        ∃ r, last aux w c x y z = some r ∧ ¬ Valid aux w c x y z r ns.final)))

theorem rejected : build aux w c ns = none ↔ Rejected aux w c ns := by
  have bind {A B : Type} (x : Option A) (f : A → Option B) :
      x.bind f = none ↔ x = none ∨ ∃ y, x = some y ∧ f y = none := by
    cases x <;> simp
  simp only [build,Rejected,first,second,third,last,bind,failed,WhirHonestExecute.failure]
  simp

end
end FormalProof4FHE.HasteBoots.WhirHonestFailure
