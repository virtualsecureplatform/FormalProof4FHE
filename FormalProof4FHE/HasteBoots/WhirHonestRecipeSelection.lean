module
public import FormalProof4FHE.HasteBoots.WhirHonestReaderSetup

@[expose] public section
/-! When the auxiliary row has its own first group, its root selects the
recipe before either multiplicity memory or the gate row is known. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRecipeSelection
open InputIndexedOracle
open WhirHonestLayout (Layout standalone tree)
open WhirHonestParent (Early digest before describe block_eq)
open WhirHonestSource (blocks)
open WhirHonestHeader (Header)
open WhirHonestReaderSetup (Instance fixed Plan)
open WhirHonestPackageSampler (left right)
open WhirHonestCompiledFields (br ks)
open WhirHonestCompiledPackage (parent)
open WhirLogSelection (Case)
open WhirFixedAssignment (compiled)
open WhirRootRegistration (root)
open WhirOodBinding (Auxiliary)
open WhirOtp (Memory)
noncomputable section

def FirstOnly (l : Layout) := ∀ j < (l.width 0).val, l.order 0 j = 0

theorem single : FirstOnly standalone := fun _ _ => rfl

theorem early {l : Layout} (ok : FirstOnly l) : Early l := by
  intro j h
  rw [ok j h]
  decide

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    {w : World} (i : Instance w)

theorem independent (c : Case) (a b d : Memory) (ok : FirstOnly l) :
    digest aux l w c a b d = digest aux l w c a 0 0 := by
  have eq : (fun j (t : Fin (l.width 0).val) =>
      blocks aux.first.w (before a b d) aux.first.half (l.order 0 t.val) j) =
      (fun j (t : Fin (l.width 0).val) =>
      blocks aux.first.w (before a 0 0) aux.first.half (l.order 0 t.val) j) := by
    funext j t
    rw [ok _ t.isLt]
    exact congrFun (block_eq aux (before a b d) (before a 0 0) 0 rfl) j
  have trees : tree l w c.ctx (blocks aux.first.w (before a b d) aux.first.half) 0 =
      tree l w c.ctx (blocks aux.first.w (before a 0 0) aux.first.half) 0 := by
    unfold tree WhirHonestLayout.hash
    rw [eq]
  have same : describe aux l w c (before a b d) 0 = describe aux l w c (before a 0 0) 0 :=
    congrArg (fun t => WhirMultiProof.Descriptor.mk t (l.slot 0) (l.width 0)) trees
  simp only [digest,WhirHonestRound.commitments,same]

def choose : Plan i.c w :=
  i.recipes (digest aux l w (compiled (fixed i)) i.aux 0 0)

theorem selected (h : Header) (ok : FirstOnly l) :
    i.recipes (root (parent (fixed i) (choose aux l i) w aux l h)) = choose aux l i := by
  let x := choose aux l i
  let b := br (fixed i) (left x)
  let d := ks (fixed i) (right x)
  apply congrArg i.recipes
  exact (WhirHonestParent.selected aux l w (compiled (fixed i)) h.start i.aux b d
    (early ok)).trans (independent aux l _ i.aux b d ok)

end
end FormalProof4FHE.HasteBoots.WhirHonestRecipeSelection
