module
public import FormalProof4FHE.HasteBoots.WhirHonestEarlyRoots
public import FormalProof4FHE.HasteBoots.WhirHonestRegistryPlacement
public import FormalProof4FHE.HasteBoots.WhirHonestRecipeSelection

@[expose] public section
/-! A registry update can affect the gate root. Replay uses the new
commitment vector with the same prelude fields. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestRegistryReplay
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan Output)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirHonestRecipeSelection (FirstOnly independent early)
open WhirHonestParent (digest)
open WhirHonestEarlyRoots (Separate stable producer)
open WhirHonestRegistryPlacement (Within install)
open WhirHonestPackageSampler (left right)
open WhirHonestCompiledFields (br ks)
open WhirHonestCompiledWriter (commitments)
open WhirHonestCompiledPackage (parent)
open WhirHonestCommitPlan (Fields)
open WhirHonestGuardedProducer (checked)
open WhirHonestHeader (Header)
open WhirRootRegistration (root)
open WhirGkrLayout (Chain)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (u : Fixed) (w : World)

def key := digest aux l w (compiled u) u.aux 0 0

variable (pkg : Output u) (room : Within u (key aux l u w) pkg) (y : InputPlan u)

abbrev updated := install u (key aux l u w) pkg room

theorem selected (first : FirstOnly l) (h : Header) :
    root (parent (updated aux l u w pkg room) y w aux l h) = key aux l u w := by
  let f := updated aux l u w pkg room
  let b := br f (left y)
  let d := ks f (right y)
  exact (WhirHonestParent.selected aux l w (compiled f) h.start f.aux b d (early first)).trans
    (independent aux l (compiled f) f.aux b d first)

theorem roots (sep : Separate l) (i : Fin 4) (hi : i ≠ 3) :
    commitments (updated aux l u w pkg room) y w aux l i = commitments u y w aux l i := by
  let f := updated aux l u w pkg room
  exact (stable aux l w (compiled f) f.aux (br f (left y)) (ks f (right y)) sep i hi).trans
    (stable aux l w (compiled u) u.aux (br u (left y)) (ks u (right y)) sep i hi).symm

theorem replay (sep : Separate l) (h : Fields u.base.index u.base.k)
    (b : Chain u.base.br u.base.n u.base.m) (d : Chain u.base.ks u.base.n u.base.m) :
    let f := updated aux l u w pkg room
    checked f.base.d f.base.fuel f.base.attempts f.aux y h (commitments f y w aux l) b d =
    checked u.base.d u.base.fuel u.base.attempts u.aux y h (commitments u y w aux l) b d :=
  producer u.aux u.base.d u.base.fuel u.base.attempts y h _ _ b d
    (roots aux l u w pkg room y sep)

end
end FormalProof4FHE.HasteBoots.WhirHonestRegistryReplay
