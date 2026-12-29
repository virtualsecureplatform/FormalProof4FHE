module
public import FormalProof4FHE.HasteBoots.HayateRepeatedWord
public import FormalProof4FHE.HasteBoots.HayateReadRows

@[expose] public section
/-!
# Physical row labels in public order
-/
namespace FormalProof4FHE.HasteBoots.HayateTableAliases

open WhirMultiProof (Cache)
open HayateInitial (Source)
open HayateReadRows (Plan)
open HayateRepeatedWord (tag at_row frozen)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

variable {b r : ℕ} {lift : Bool}
variable (p : Plan r)

def Compatible {W : Type} (ys : Fin r → W) :=
  ∀ (i j : Fin p.count), p.layout.commit i = p.layout.commit j →
    p.layout.rows i = p.layout.rows j →
    ∀ (s : Fin (p.layout.rows i)) (t : Fin (p.layout.rows j)), s.val = t.val →
      ys (p.global i s) = ys (p.global j t)

def plan (s : Source lift b r) (size : s.count < 2^64) : Plan r :=
  ⟨s.count,s.layout,s.size,size⟩

theorem tags (s : Source lift b r) (size : s.count < 2^64) :
    Compatible (plan s size) (tag s) := by
  intro i j eq sizes u v pos
  exact (at_row s.layout i u).trans
    ((Prod.ext eq (Prod.ext sizes pos)).trans (at_row s.layout j v).symm)

theorem final (s : Source lift b r) (size : s.count < 2^64) (db : Cache) :
    Compatible (plan s size) ({ s with old := fun _ => db } : Source lift b r).rows := by
  intro i j eq sizes u v pos
  exact frozen s.layout (fun _ => db) b (i := i) (j := j) rfl eq sizes u v pos

theorem stable (s : Source lift b r) (size : s.count < 2^64) (db : Cache)
    (safe : ¬ s.loss db) (le : ∀ i, WhirCacheAgreement.Extends (s.old i) db) :
    Compatible (plan s size) s.rows := by
  rw [s.stable db safe le]
  exact final s size db

end
end FormalProof4FHE.HasteBoots.HayateTableAliases
