module
public import FormalProof4FHE.HasteBoots.WhirHonestRegistryUpdate
public import FormalProof4FHE.HasteBoots.WhirHonestRefresh

@[expose] public section
/-! Transfer PBS placement across the generated chains and terminal bank
writer. Only the right mask slot and final gate boundary affect placement. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRegistryPlacement
open InputIndexedOracle
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan Output)
open WhirHonestStageRegistry (entry)
open WhirHonestRefresh (Fits recipe)
open WhirPbsPlacement (gateEnd Available)
open WhirStageAllocation (rightSlot)
open WhirPbsCompiler (compile)
open WhirPbsHonest (honest)
open WhirHonestRegistryUpdate (update template packet)
open WhirRootRegistration (packets root)
open WhirAuxFork (Parent)
noncomputable section

variable (u : Fixed) (key : Digest) (pkg : Output u)

structure Within : Prop where
  row : (rightSlot pkg.job pkg.space).val ≤
    (rightSlot (u.base.reg.template key).job (u.base.reg.template key).space).val
  gate : gateEnd pkg.job ≤ gateEnd (u.base.reg.template key).job

theorem original : Within u key (u.base.reg.template key) := ⟨le_rfl,le_rfl⟩

theorem transfer (x : InputPlan u) (w : World) (b d) (fit : Fits x b d)
    (room : Within u key x.base) :
    Within u key (entry u.base.d u.base.fuel u.aux w (recipe x b d fit)) := by
  constructor
  · exact room.row
  · refine le_trans ?_ room.gate
    change d.stage.loc.gateBase + 5 * WhirLookupLayout.slots u.base.ks.keys +
      3 * (u.base.ks.layers * WhirLookupLayout.slots u.base.ks.keys) ≤ gateEnd x.base.job
    rw [fit.rightPos.loc]
    exact le_rfl

variable (ok : Within u key pkg)
include ok

theorem fits : WhirPbsPlacement.Fits pkg u.claim (honest u.claim u.aux (u.wiring key)) :=
  le_trans (Nat.add_le_add_right (Nat.add_le_add_right ok.row 1) _) (u.room key)

theorem available : Available pkg.job (compile u.claim (honest u.claim u.aux (u.wiring key))) :=
  ⟨(u.free key).1,fun p hp => ok.gate.trans ((u.free key).2 p hp)⟩

def install : Fixed where
  base := {u.base with reg := update u.base.reg pkg key}
  claim := u.claim
  aux := u.aux
  wiring := u.wiring
  room := by
    intro r
    change WhirPbsPlacement.Fits ((update u.base.reg pkg key).template r) u.claim
      (honest u.claim u.aux (u.wiring r))
    rw [template]
    split
    · subst r
      exact fits u key pkg ok
    · exact u.room r
  free := by
    intro r
    change Available ((update u.base.reg pkg key).template r).job
      (compile u.claim (honest u.claim u.aux (u.wiring r)))
    rw [template]
    split
    · subst r
      exact available u key pkg ok
    · exact u.free r

theorem selected (p : Parent) (eq : root p = key) :
    packets (install u key pkg ok).base.reg p = pkg :=
  (packet u.base.reg pkg key p).trans (ite_eq_left eq)

theorem other (p : Parent) (ne : root p ≠ key) :
    packets (install u key pkg ok).base.reg p = packets u.base.reg p :=
  (packet u.base.reg pkg key p).trans (ite_eq_right ne)

end
end FormalProof4FHE.HasteBoots.WhirHonestRegistryPlacement
