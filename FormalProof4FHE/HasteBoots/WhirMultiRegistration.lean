module
public import FormalProof4FHE.HasteBoots.WhirMultiObserve
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRootRisk

@[expose] public section
/-! The public output of setup is a measurable tuple of four digest arrays. -/
namespace FormalProof4FHE.HasteBoots.WhirMultiRegistration
open InputIndexedOracle
open NativeRootMessage (Digest)
open WhirHonestNativePublic (Trusted)
open WhirPbsRows (Ciphertext)
open WhirMultiObserve (Seen array pair tree)
open WhirHonestNativeRegistry (keyRoots rotation)
open WhirHonestNativeKeys (switching commitments)
open WhirJointSource (Values)
open WhirHonestTree (digest)
noncomputable section

abbrev Public := (Fin 16 → Digest) × (Fin 13 → Digest) × (Fin 18 → Digest) × (Fin 25 → Digest)

def install (t : Trusted) (p : Public) : Trusted := {t with br := p.1, ks := p.2.1}

variable (t : Trusted) (x y : Ciphertext 728) (lc rc : Digest)

def register (w : World) : Public :=
  (keyRoots t w lc,switching t w rc,rotation t x y w lc,commitments t x y w rc)

theorem left {m : ℕ} (v : Values m) (i n : Fin (2^32)) :
    Seen (fun w => digest w (WhirLiftCache.bound lc
      ⟨WhirHonestNativeRegistry.tree w lc v,i,n⟩)) := by
  apply WhirMultiObserve.hash
  exact WhirMultiObserve.map (tree (WhirLiftCache.column lc) (WhirHonestNativeRegistry.symbols v) 19)
    (fun d => WhirLiftCache.bound lc ⟨d,i,n⟩)

theorem right {m : ℕ} (v : Values m) (i n : Fin (2^32)) :
    Seen (fun w => digest w (WhirMultiProof.bound rc
      ⟨WhirHonestNativeKeys.tree w rc v,i,n⟩)) := by
  apply WhirMultiObserve.hash
  exact WhirMultiObserve.map (tree (fun j => WhirMultiProof.plain rc j) (WhirHonestNativeKeys.blocks v) 11)
    (fun d => WhirMultiProof.bound rc ⟨d,i,n⟩)

theorem visible : Seen (register t x y lc rc) := by
  unfold register
  refine pair (array ?_) (pair (array ?_) (pair (array ?_) (array ?_)))
  · intro i
    exact left _ _ _ _
  · intro i
    exact right _ _ _ _
  · intro i
    simp only [rotation,Function.comp_apply,WhirHonestNativeRegistry.main,
      WhirHonestNativeRegistry.group]
    split
    · exact left _ _ _ _
    · split <;> exact left _ _ _ _
  · intro i
    simp only [commitments,WhirHonestNativeKeys.desc]
    split <;> exact right _ _ _ _

end
end FormalProof4FHE.HasteBoots.WhirMultiRegistration
