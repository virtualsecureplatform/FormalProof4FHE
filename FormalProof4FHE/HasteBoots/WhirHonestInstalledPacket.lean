module
public import FormalProof4FHE.HasteBoots.WhirHonestInstalledJob
public import FormalProof4FHE.HasteBoots.WhirHonestInstalledRoots

@[expose] public section
/-! Compute the separately installed package from a selected job on its recorded tape. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestInstalledPacket
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestQuerySchedule (Job fixed plan)
open WhirHonestAdaptivePlan (value Packet)
open WhirHonestAdaptiveRisk (placed Family b d)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirOodBinding (Auxiliary)
open WhirHonestRegistryReplay (key updated)
open WhirHonestReaderTape (recorded)
open WhirHonestStageRegistry (entry)
open WhirHonestCompiledWriter (install)
open WhirHonestQuerySelector (installed writeRoots)
open WhirHonestInstalledRoots (program exactRun)
open WhirHonestInstalledJob (chosen)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (p : Packet u) (w : World)

def roots := program l aux (compiled (WhirHonestAdaptiveRisk.fixed u p)) u.aux (b u p) (d u p)

def rebuild := writeRoots u p (value (roots aux l u p) w)

private theorem written :
    rebuild aux l u p w = install (WhirHonestAdaptiveRisk.fixed u p) p.plan w aux l p.header := by
  unfold rebuild roots
  rw [(exactRun _ _ _ _ _ _ w).1]
  rfl

private theorem put (x : InputPlan u) (h : Fields u.base.index u.base.k)
    (room : Within u (key aux l u w) (entry u.base.d u.base.fuel u.aux w x)) :
    rebuild aux l u (WhirHonestQueryWriter.packet aux l u x h w) w =
      install (updated aux l u w _ room) x w aux l h := by
  let a := WhirHonestQueryWriter.packet aux l u x h w
  have eq : placed u a = ⟨_,room⟩ := by
    unfold placed
    exact dite_eq_left room
  have same := congrArg
    (fun t : {z // Within u a.root z} =>
      install (WhirHonestRegistryPlacement.install u a.root t.1 t.2) x w aux l h) eq
  exact (written aux l u a w).trans same

def commit (z : Job u × World) :=
  roots aux l (WhirHonestQueryState.base u z) (WhirHonestQueryState.packet u z)

private def resume (a : Family u) :=
  rebuild aux l (WhirHonestReaderFixed.fixed a.1 u) a.2 w

theorem replay (j : Job u) (hit : j.key = key aux l u w) :
    let z := chosen u w j
    WhirHonestQueryState.finish u z (value (commit aux l u z) w) = installed aux l u w j := by
  intro z
  let f := fixed u j
  let y := plan u j
  have digest : j.key = key aux l f w := hit
  change resume aux l f w (WhirHonestQueryTape.family f y j.h j.key (recorded f y w)) = _
  rw [digest,WhirHonestInstalledTape.exactFamily aux l f y j.h w]
  let t := recorded f y w
  exact put aux l (WhirHonestReaderFixed.fixed t f) w
    (WhirHonestReaderFixed.recipe t f y) j.h ⟨le_rfl,le_rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestInstalledPacket
