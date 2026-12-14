module
public import FormalProof4FHE.HasteBoots.WhirPreludeCases

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPacketMass
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory
open WhirMerkleCache (past reveal keys replay)
open WhirSharedMachine (view history shared)
open WhirPreludeCases (candidates includes tape filled)
open scoped Classical
noncomputable section

def extend (n : ℕ) (x : Input) (tails : Finset (List Observation)) :=
  WhirPreludeCases.gather n fun b =>
    tails.image (List.cons (.output x 0 (List.ofFn b)))

theorem extend_mem {n : ℕ} (x : Input) (b : Fin n → Byte)
    {tails : Finset (List Observation)} {l} (h : l ∈ tails) :
    .output x 0 (List.ofFn b) :: l ∈ extend n x tails :=
  WhirPreludeCases.included (n := n) (fun c =>
    tails.image (List.cons (.output x 0 (List.ofFn c)))) b
    (Finset.mem_image.mpr ⟨l,h,rfl⟩)

def completions (n : ℕ) : List Input → Finset (List Observation)
  | [] => {[]}
  | x :: xs => extend n x (completions n xs)

theorem completed (n : ℕ) (xs : List Input) (w : World) :
    xs.map (fun x => Observation.output x 0 (bytes w x 0 n)) ∈ completions n xs := by
  induction xs with
  | nil => exact Finset.mem_singleton_self _
  | cons x xs ih =>
    rw [completions,List.map_cons]
    exact extend_mem x (block w x 0 n) ih

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S) (q : ℕ)

def logOf (w : World) := (past step start q w).run.2

/-- Enumerate request logs and complete every observed digest. Filter
inconsistent and overlapping answers by deterministic replay. -/
def logs : Finset (List Observation) :=
  ((candidates (OracleMachine.take step q start)).biUnion fun l =>
    (completions 64 (keys l)).image (l.map view ++ ·)).filter fun l =>
      logOf step start q (tape l) = l

theorem restore (w : World) :
    (past step start q (tape (logOf step start q w))).run = (past step start q w).run := by
  have fix : (logOf step start q w).map view = logOf step start q w := by
    simp only [logOf,past,WriterT.run_mk,List.map_append,List.map_map]
    have idem : view ∘ view = view := by funext o; cases o <;> rfl
    have rev : view ∘ reveal w = reveal w := rfl
    rw [idem,rev]
  have ok := (replay step start q).truthful w
  have h : Agrees w ((logOf step start q w).map view) := by rw [fix]; exact ok
  have eq := filled h
  rw [fix] at eq
  exact (replay step start q).replay w _ (agrees_of_same _ _ _ ok eq)

theorem present (w : World) : logOf step start q w ∈ logs step start q := by
  refine Finset.mem_filter.mpr ⟨?_,congrArg Prod.snd (restore step start q w)⟩
  exact Finset.mem_biUnion.mpr ⟨_,includes _ (shared w),
    Finset.mem_image.mpr ⟨_,completed 64 _ w,rfl⟩⟩

def weight (l : List Observation) := (256 : ENNReal)⁻¹ ^ (footprint l).card

theorem mass (s : Set World)
    (det : ∀ u v, (past step start q u).run = (past step start q v).run → u ∈ s → v ∈ s) :
    law s = ∑ l ∈ (logs step start q).filter (fun l => tape l ∈ s), weight l := by
  let F := fun l => {w | logOf step start q w = l}
  let ls := (logs step start q).filter fun l => tape l ∈ s
  have eq (l) (hl : l ∈ ls) : logOf step start q (tape l) = l :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
  have fiber (l) (hl : l ∈ ls) : F l =
      {w | (past step start q w).run = (past step start q (tape l)).run} := by
    ext w
    constructor
    · intro hw
      change logOf step start q w = l at hw
      rw [← hw]
      exact (restore step start q w).symm
    · intro hw
      exact (congrArg Prod.snd hw).trans (eq l hl)
  have cover : s = ⋃ l ∈ ls, F l := by
    ext w
    constructor
    · intro hw
      exact Set.mem_biUnion (Finset.mem_filter.mpr
        ⟨present step start q w,det _ _ (restore step start q w).symm hw⟩) rfl
    · intro hw
      obtain ⟨l,hl,h⟩ := Set.mem_iUnion₂.mp hw
      rw [fiber l hl] at h
      exact det _ _ (Eq.symm h) (Finset.mem_filter.mp hl).2
  have dis : Set.PairwiseDisjoint ↑ls F := by
    intro l _ m _ ne
    exact Set.disjoint_left.mpr fun _ hl hm => ne ((Eq.symm hl).trans hm)
  have meas (l) (hl : l ∈ ls) : MeasurableSet (F l) := by
    rw [fiber l hl]
    exact fiber_measurable (replay step start q) _
  refine (congrArg law cover).trans ((measure_biUnion_finset dis meas).trans ?_)
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [fiber l hl,fiber_mass (replay step start q)]
  change weight (logOf step start q (tape l)) = _
  rw [eq l hl]

end
end FormalProof4FHE.HasteBoots.WhirPacketMass
