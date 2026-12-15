module
public import FormalProof4FHE.HasteBoots.WhirHonestRootSelector
public import FormalProof4FHE.HasteBoots.WhirHonestSelectedRisk

@[expose] public section
/-! One exceptional set covers the selected registry entry and all
later multiplicities for layouts with a separate auxiliary row. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRootRisk
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestRootSelector (selector cost exact_cost)
open WhirHonestSelectedRisk (selected)
open WhirHonestRecipeSelection (FirstOnly independent early)
open WhirHonestLayout (Layout)
open WhirHonestParent (before digest parent)
open WhirHonestSource (blocks)
open WhirOodBinding (Auxiliary)
open WhirOtp (Memory)
open WhirLogSelection (Case)
open WhirStageReader (Spec)
open WhirHonestPackageSampler (Recipe generate)
open WhirHonestStageRegistry (Ready registry)
open WhirRootRegistration (packets root)
open WhirHonestLoop (Run)
open WhirAuxFork (Parent)
open MeasureTheory
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (c : Case) (a b d : Memory) {s t : WhirLookupRegistration.Setup} {n m k pl pk rl rr : ℕ}
    {bl : Spec pl rl} {bk : Spec pk rr}
    (recipes : Digest → Recipe bl bk s t n m k)

def risk (fuel left right : ℕ) :=
  ((cost l + (left+right+8)*(fuel+3) : ℕ) : ENNReal) * WhirHonestScalarLoss.loss fuel

private theorem transfer (pick : OracleProgram.Program Digest) (f : World → Digest)
    (ok : ∀ w, WhirHonestRootProgram.Computes w pick (f w) (cost l))
    (positive : 0 < c.fuel) :
    law {w | ¬ Ready c.d c.fuel a w (recipes (f w))} ≤ risk l c.fuel rl rr := by
  have eq : selected pick = f := funext fun w => (ok w).1
  have h := WhirHonestSelectedRisk.bound pick c.d c.fuel (fun _ => a) recipes positive
    (cost l) (fun w => (ok w).2.le)
  rw [eq] at h
  exact h

theorem bound (positive : 0 < c.fuel) :
    law {w | ¬ Ready c.d c.fuel a w (recipes (digest aux l w c a b d))} ≤
      risk l c.fuel rl rr := by
  let rows := blocks aux.first.w (before a b d) aux.first.half
  exact transfer l c a recipes (selector l c.ctx rows)
    (fun w => digest aux l w c a b d) (exact_cost l c.ctx rows) positive

theorem registered (positive : 0 < c.fuel) (first : FirstOnly l) :
    ∃ exc : Set World, law exc ≤ risk l c.fuel rl rr ∧
    ∀ w ∉ exc, ∀ (p : Parent) (left right : Memory),
      let x := recipes (digest aux l w c a 0 0)
      let final := parent aux l w c p a left right
      ∃ obs, Run w (generate c.d c.fuel a x)
        (packets (registry c.d c.fuel a w recipes) final) obs := by
  refine ⟨_,bound aux l c a 0 0 recipes positive,?_⟩
  intro w outside p left right x final
  have same : recipes (root final) = x := congrArg recipes
    ((WhirHonestParent.selected aux l w c p a left right (early first)).trans
      (independent aux l c a left right first))
  apply (WhirHonestStageRegistry.registered c.d c.fuel a w x recipes final same).mpr
  exact Classical.byContradiction outside

end
end FormalProof4FHE.HasteBoots.WhirHonestRootRisk
