module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamScreen

@[expose] public section
/-! Separate the preparation domain while preserving its computation and the selected audit. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamDomain
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program run)
open WhirHonestStreamDesign (Request audit)
open WhirHonestStreamVerdict (loss)
open WhirHonestStreamRouting (program)
open WhirHonestAdaptivePlan (value cost)
open WhirLifetimeSearch (path member)
open WhirLogSelection (record Trace seen chosen)
open WhirSharedMachine (shared view)
open WhirPreludeCases (logs)
open ObservationReplay (coordinates footprint)
open scoped Classical
noncomputable section

variable {X : Type} (tag : Input)

def rename : Program X → Program X
  | .pure a => .pure a
  | .start x t => .start (tag ++ x) (rename t)
  | .read x off n f => .read (tag ++ x) off n fun y => rename (f y)
  | .hash x f => .hash (tag ++ x) fun d => rename (f d)

def domain (w : World) : World
  | .inl (x,i) => w (.inl (tag ++ x,i))
  | .inr (x,i) => w (.inr (tag ++ x,i))

def label : Observation → Observation
  | .start x => .start (tag ++ x)
  | .output x off ys => .output (tag ++ x) off ys
  | .hash x d => .hash (tag ++ x) d

theorem execution (p : Program X) (w : World) :
    value (rename tag p) w = value p (domain tag w) ∧
    path (rename tag p) w = (path p (domain tag w)).map (label tag) := by
  unfold path value
  induction p with
  | pure => exact ⟨rfl,rfl⟩
  | start x t ih =>
    rw [rename,run,run,ObservationReplay.run_bind,ObservationReplay.run_bind]
    exact ⟨ih.1,congrArg (List.cons (Observation.start (tag ++ x))) ih.2⟩
  | read x off n f ih =>
    rw [rename,run,run,ObservationReplay.run_bind,ObservationReplay.run_bind]
    let y := bytes (shared w) (tag ++ x) off n
    exact ⟨(ih y).1,congrArg (List.cons (Observation.output (tag ++ x) off y)) (ih y).2⟩
  | hash x f ih =>
    rw [rename,run,run,ObservationReplay.run_bind,ObservationReplay.run_bind]
    let d := sha512 (shared w) (tag ++ x)
    exact ⟨(ih d).1,congrArg (List.cons (Observation.hash (tag ++ x) (List.ofFn d))) (ih d).2⟩

theorem commands (p : Program X) (w : World) :
    cost (rename tag p) w = cost p (domain tag w) := by
  change (path _ _).length = (path _ _).length
  rw [(execution tag p w).2,List.length_map]

def name : Coordinate → Input
  | .inl (x,_) | .inr (x,_) => x

private theorem tagged (l : Trace) (c : Coordinate) (h : c ∈ seen (l.map (label tag))) :
    ∃ x, name c = tag ++ x := by
  obtain ⟨o,ho,m⟩ := Finset.mem_biUnion.mp h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ho)
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
  cases u with
  | start => cases (Finset.notMem_empty _ m)
  | output x | hash x =>
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact ⟨x,rfl⟩

variable (p : Program X) (route : X → Request)

def used := (logs (record p)).biUnion fun t =>
  (logs (record (audit (route (chosen p t))))).biUnion fun l => (seen l).image name

def Separate := ∀ x : Input, tag ++ x ∉ used p route

theorem disjoint (sep : Separate tag p route) (w : World) :
    WhirHonestStreamScreen.sharedBytes (rename tag p) route w = 0 := by
  unfold WhirHonestStreamScreen.sharedBytes WhirLogSelection.overlap
  obtain ⟨eq,trace⟩ := execution tag p w
  rw [eq,trace,Finset.card_eq_zero,← Finset.disjoint_iff_inter_eq_empty]
  apply Finset.disjoint_left.mpr
  intro c h m
  obtain ⟨x,hx⟩ := tagged tag _ c h
  apply sep x
  refine Finset.mem_biUnion.mpr ⟨_,member p (domain tag w),?_⟩
  rw [WhirLifetimeSearch.value]
  exact Finset.mem_biUnion.mpr ⟨_,member _ w,Finset.mem_image.mpr ⟨c,m,hx⟩⟩

theorem separated (sep : Separate tag p route) :
    law (loss (program (rename tag p) route)) ≤ 1 / 2^78 :=
  WhirHonestStreamScreen.fresh _ _ (disjoint tag p route sep)

def freshTag := List.replicate ((used p route).sup List.length + 1) (0 : Byte)

theorem isolated : law (loss (program (rename (freshTag p route) p) route)) ≤ 1 / 2^78 := by
  apply separated
  intro x h
  have le := Finset.le_sup (f := List.length) h
  simp only [freshTag,List.length_append,List.length_replicate] at le
  omega

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamDomain
