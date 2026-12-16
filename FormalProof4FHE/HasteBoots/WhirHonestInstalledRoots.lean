module
public import FormalProof4FHE.HasteBoots.WhirHonestFallbackRelease
import all FormalProof4FHE.HasteBoots.WhirHonestNonceRoots

@[expose] public section
/-! Rebuild the installed commitments. A gate in the first group requires
one preliminary digest before deriving the gate data and hashing all rows. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestInstalledRoots
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestLayout (Layout)
open WhirHonestDrawRoots (schedule scheduled one pair row collect collected)
open WhirHonestRootSelector.Row (selector exact_cost)
open WhirHonestFourRoots (budget)
open WhirHonestParent (Early before descriptors digest)
open WhirHonestNonceScope (Guarded chain blank forget)
open WhirHonestSource (blocks)
open WhirHonestTemplate (sources)
open WhirOodBinding (Auxiliary)
open WhirLogSelection (Case)
open WhirOtp (Memory)
open WhirHonestAdaptivePlan (value cost result charge)
open WhirGroupSlots (Blocks)
open scoped Classical
noncomputable section

variable (l : Layout) {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g)
    (c : Case) (a b d : Memory)

def extra := if Early l then 0 else WhirHonestRootSelector.Row.cost l 0

def allRows (ctx : Digest) (rows : Blocks) :=
  collect (one l ctx rows 0) (fun _ => one l ctx rows)

def program :=
  if Early l then schedule l aux c a b d
  else OracleProgram.bind (selector l c.ctx (blocks aux.first.w (before a b d) aux.first.half) 0)
    fun r => allRows l c.ctx (blocks aux.first.w (sources c r a b d) aux.first.half)

theorem guarded : Guarded (program l aux c a b d) := by
  unfold program
  split
  · exact WhirHonestNonceRoots.schedule _ _ _ _ _ _
  apply chain (forget (WhirHonestNonceRoots.selector _ _ _ _))
  intro r
  unfold allRows collect
  apply chain (forget (WhirHonestNonceRoots.one _ _ _ _))
  intro x
  apply chain (forget (WhirHonestNonceRoots.one _ _ _ _))
  intro y
  apply chain (forget (WhirHonestNonceRoots.one _ _ _ _))
  intro z
  apply chain (forget (WhirHonestNonceRoots.one _ _ _ _))
  exact fun _ => blank _

private theorem project {A : Type} (p : OracleProgram.Program A) (w : World)
    (x : A) (k : ℕ) (h : (OracleProgram.run p (WhirSharedMachine.shared w)).run.1 = x ∧
      (OracleProgram.run p (WhirSharedMachine.shared w)).run.2.length = k) :
    value p w = x ∧ cost p w = k := h

private theorem complete (ctx : Digest) (rows : Blocks) (w : World) :
    value (allRows l ctx rows) w = pair ctx w (WhirHonestLayout.info l w ctx rows) ∧
    cost (allRows l ctx rows) w = budget l :=
  project (allRows l ctx rows) w _ _ <| collected l (one l ctx rows 0) (fun _ => one l ctx rows) w _
    (row l ctx w rows 0) (row l ctx w rows)

theorem exactRun (w : World) :
    value (program l aux c a b d) w = pair c.ctx w (descriptors aux l w c a b d) ∧
    cost (program l aux c a b d) w = extra l + budget l := by
  unfold program extra
  by_cases h : Early l
  · rw [ite_eq_left h,ite_eq_left h,zero_add]
    exact project (schedule l aux c a b d) w _ _ <| scheduled l aux c a b d w h
  rw [ite_eq_right h,ite_eq_right h,result,charge]
  let rows := blocks aux.first.w (before a b d) aux.first.half
  have first := project (selector l c.ctx rows 0) w _ _ (exact_cost l c.ctx rows 0 w)
  have eq : value (selector l c.ctx rows 0) w = digest aux l w c a b d := first.1
  have le : cost (selector l c.ctx rows 0) w = WhirHonestRootSelector.Row.cost l 0 := first.2
  unfold rows at eq le
  rw [eq,le]
  have last := complete l c.ctx (blocks aux.first.w
    (sources c (digest aux l w c a b d) a b d) aux.first.half) w
  exact ⟨last.1,congrArg (WhirHonestRootSelector.Row.cost l 0 + ·) last.2⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestInstalledRoots
