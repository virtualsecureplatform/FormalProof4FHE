module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMixture

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMixCommit
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirHonestLayout (standalone info)
open WhirHonestGroups (attach attached)
open WhirNativeFractionInstanceGroups (groups)
open WhirForkCache (commits)
open WhirHonestParent (parent descriptors input)
open WhirOodBinding (Auxiliary put)
open WhirAuxFork (Parent)
open WhirLogSelection (Case)
open WhirOtp (Memory)
open WhirHonestSource (blocks Rows)
open WhirGroupSlots (Table Accepted Blocks)
open WhirHonestBase (Committed)
open WhirHonestProver (rows)
open WhirHonestHeader (finish Header)
noncomputable section

theorem singletons (w : World) (ctx : Digest) (p : Parent) (rs : Blocks) :
    groups (commits ctx (attach w ctx p (info standalone w ctx rs))) =
      info standalone w ctx rs := by
  rw [attached]
  funext i
  unfold groups WhirHonestRound.commitments
  dsimp only
  rw [ite_eq_left (show ((info standalone w ctx rs i).count.val = 1 ∧
    (info standalone w ctx rs i).slot.val = 0) from ⟨rfl,rfl⟩)]
  rfl

variable {S R : Type} {q g : ℕ} (a : Auxiliary S R q g) (w : World)
    (c : Case) (h : Header) (s b e : Memory)
local notation "P" => finish a standalone w c h s b e
local notation "G" => groups (commits c.ctx P)

theorem installed : G = descriptors a standalone w c s b e :=
  singletons w c.ctx h.start (blocks a.first.w (input a standalone w c s b e) a.first.half)

theorem committed {tab : Table} (ok : Accepted G tab) :
    Committed w c.ctx tab (blocks a.first.w (rows c P s b e) a.first.half) G := by
  rw [installed a w c h s b e] at ok ⊢
  rw [finish,WhirHonestParent.actual a standalone w c h.start s b e WhirHonestParent.early]
  exact WhirHonestGroups.committed standalone w c.ctx _ ok

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMixCommit
