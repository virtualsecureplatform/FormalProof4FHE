module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveProver

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveParent
open InputIndexedOracle
open NativeRootMessage (Digest)
open WhirLogSelection (Case)
open WhirAuxFork (Parent)
open WhirOtp (Memory)
open WhirHonestSource (Rows blocks)
open WhirHonestLayout (Layout info tree hash Distinct)
open WhirHonestTemplate (sources)
open WhirHonestGroups (attach)
open WhirHonestRound (commitments)
open WhirOodBinding (Auxiliary)
open WhirRootRegistration (root)
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (c : Case) (p : Parent) (a b d : Memory)

open WhirHonestParent (before describe input digest descriptors parent seed)
open WhirGroupSlots (Info Blocks)

theorem layout (r : Blocks) : Stable (fun w => info l w c.ctx r) := by
  apply vector
  intro i
  have h : Stable (fun w => WhirHonestLayout.tree l w c.ctx r i) :=
    WhirNativeFractionObserveTree.root _ _ _
  intro w
  filter_upwards [h w] with u eq
  simp only [info,eq]

theorem roots (d : Info) : Stable (fun w => (commitments w c.ctx d).roots) := by
  apply vector
  intro i w
  filter_upwards [stream (WhirMultiProof.bound c.ctx (d i)) 0 64 w] with u eq
  simp only [commitments,eq]

theorem rootChoice : Stable (fun w => digest aux l w c a b d) := by
  have fixed : Stable (fun w => describe aux l w c (before a b d)) := layout _ _ _
  exact fixed.bind (g := fun data w => (commitments w c.ctx data).roots 0)
    (fun data => (roots c data).map (fun xs => xs 0))

theorem written : Stable (fun w => descriptors aux l w c a b d) :=
  (rootChoice aux l c a b d).bind
    (g := fun x w => describe aux l w c (sources c x a b d))
    (fun _ => layout _ _ _)

theorem attached : Stable (fun w => parent aux l w c p a b d) := by
  refine (written aux l c a b d).bind (g := fun data w => attach w c.ctx p data) ?_
  intro data w
  filter_upwards [roots c data w] with u eq
  simp only [attach,eq]

theorem initial : Stable (fun w => seed aux l w c a b d) := by
  intro w
  filter_upwards [written aux l c a b d w] with v eq
  simp only [seed,eq]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveParent
