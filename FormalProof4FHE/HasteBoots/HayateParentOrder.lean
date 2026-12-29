module
public import FormalProof4FHE.HasteBoots.HayateChronology

@[expose] public section
/-!
# The parent frames grow monotonically at effective requests

An active child sees the parent through its seed query. Its parent
frames stay constant until the finish. A parked parent also contains
the seed response and hence extends that view.
-/
namespace FormalProof4FHE.HasteBoots.HayateParentOrder

open InputIndexedOracle (Input)
open TranscriptFrame (Frame)
open HayateHistory (Page read frames)
open WhirMultiProof (Cache)
noncomputable section

def Earlier (db : Cache) (a b : Input) :=
  ∀ p q : Page, (read a).read db = some p → (read b).read db = some q →
    frames p.parent <+: frames q.parent

structure Progress (db : Cache) (keys : List Input) (root : List Frame) : Prop where
  sorted : keys.Pairwise (Earlier db)
  prior : ∀ x ∈ keys, ∀ p, (read x).read db = some p → frames p.parent <+: root

variable {db : Cache} {keys : List Input} {root next : List Frame} {x : Input} {p : Page}

theorem empty : Progress db [] root := ⟨.nil,by simp⟩

theorem Progress.more (h : Progress db keys root) (le : root <+: next) :
    Progress db keys next :=
  ⟨h.sorted,fun _ mem _ eq => (h.prior _ mem _ eq).trans le⟩

theorem Progress.snoc (h : Progress db keys (frames p.parent)) (eq : (read x).read db = some p) :
    Progress db (keys ++ [x]) (frames p.parent) := by
  constructor
  · refine List.pairwise_append.mpr ⟨h.sorted,by simp,?_⟩
    intro a mem b last u v first after
    obtain rfl := List.mem_singleton.mp last
    obtain rfl := Option.some.inj (after.symm.trans eq)
    exact h.prior _ mem _ first
  intro a mem u first
  rcases List.mem_append.mp mem with left|right
  · exact h.prior _ left _ first
  obtain rfl := List.mem_singleton.mp right
  obtain rfl := Option.some.inj (first.symm.trans eq)
  exact List.prefix_refl _

end
end FormalProof4FHE.HasteBoots.HayateParentOrder
