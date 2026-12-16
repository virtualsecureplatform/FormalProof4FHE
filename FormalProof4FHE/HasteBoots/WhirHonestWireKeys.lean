module
public import FormalProof4FHE.HasteBoots.WhirHonestWireForest
import all Init.Data.String.Defs

@[expose] public section
/-! Transfer table reads across a prefix of auxiliary tree and transcript commands. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWireKeys
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirMultiProof (Cache node child Collision)
open WhirLiftCache (bound column)
open WhirHonestWireForest (Forest)
open WhirMerkleCache (cache cache_eq keys mem_keys)
open WhirSharedMachine (history seen)
open scoped Classical
noncomputable section

def Outside (x : Input) :=
  x.head? ≠ some 76 ∧ x.head? ≠ some 33 ∧ x.head? ≠ some 39

def Has (w : World) (xs : List Observation) (d : Digest) :=
  ∃ x ∈ keys xs, block w x 0 64 = d

def Clean (w : World) (xs : List Observation) :=
  ∀ x ∈ keys xs, Outside x ∧
    ∀ l j p, x = node l j p → ∀ i, Has w xs (child p i)

def Dead (w : World) (xs : List Observation) (d : Digest) :=
  d = 0 ∨ Has w xs d

theorem append (xs ys : List Observation) : keys (xs ++ ys) = keys xs ++ keys ys := by
  simp only [keys,List.filterMap_append]

theorem join {w : World} {xs ys : List Observation} (a : Clean w xs) (b : Clean w ys) :
    Clean w (xs ++ ys) := by
  intro x mem
  rw [append,List.mem_append] at mem
  rcases mem with m|m
  · refine ⟨(a x m).1,fun l j p eq i => ?_⟩
    obtain ⟨y,hy,h⟩ := (a x m).2 l j p eq i
    exact ⟨y,by rw [append]; exact List.mem_append_left _ hy,h⟩
  · refine ⟨(b x m).1,fun l j p eq i => ?_⟩
    obtain ⟨y,hy,h⟩ := (b x m).2 l j p eq i
    exact ⟨y,by rw [append]; exact List.mem_append_right _ hy,h⟩

private theorem binding (ctx : Digest) (d : WhirMultiProof.Descriptor) :
    ¬ Outside (bound ctx d) := by
  unfold bound
  split
  · exact fun h => h.2.1 rfl
  · exact fun h => h.2.2 rfl

variable {S R : Type} (step : S → OracleMachine.Command S R)
    (inner joint : S) (n q : ℕ) (w : World) (xs : List Observation)

theorem forest
    (logs : (history step q joint w).2 = xs ++ (history step n inner w).2)
    (pre : Clean w xs) (safe : ¬ Collision (cache step joint q w))
    (zero : ∀ x, cache step joint q w x ≠ some 0) :
    Forest (cache step inner n w) (cache step joint q w) (Dead w xs) := by
  have eq (x : Input) (d : Digest) :
      cache step joint q w x = some d ↔
      (x ∈ keys xs ∧ block w x 0 64 = d) ∨ cache step inner n w x = some d := by
    rw [cache_eq,cache_eq,seen,seen,logs,← mem_keys,← mem_keys,append,List.mem_append,or_and_right]
  have outside {x : Input} {d : Digest} (hit : cache step joint q w x = some d)
      (bad : Dead w xs d) : x ∈ keys xs := by
    rcases bad with rfl | ⟨y,hy,val⟩
    · exact (zero _ hit).elim
    by_cases e : x = y
    · exact e.symm ▸ hy
    exact (safe ⟨x,y,d,e,hit,(eq y d).mpr (.inl ⟨hy,val⟩)⟩).elim
  refine ⟨fun x d old => (eq x d).mpr (.inr old),Or.inl rfl,?_,?_,?_,?_⟩
  · intro x d hit live
    exact ((eq x d).mp hit).resolve_left fun h => live (.inr ⟨x,h⟩)
  · intro l j p d hit bad i
    exact Or.inr ((pre _ (outside hit bad)).2 l j p rfl i)
  · intro ctx i r v d hit bad
    exact (pre _ (outside hit bad)).1.1 rfl
  · intro ctx v
    apply Option.ext
    intro d
    rw [eq]
    exact ⟨Or.inr,fun h => h.resolve_left fun a => binding ctx v (pre _ a.1).1⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestWireKeys
