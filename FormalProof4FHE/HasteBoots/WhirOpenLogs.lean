module
public import FormalProof4FHE.HasteBoots.WhirOpenPath

@[expose] public section
/-! Check for repeated states using only the canonical tape of each
realizable selector log. Charge the remaining unresolved paths. -/
namespace FormalProof4FHE.HasteBoots.WhirOpenLogs
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case Trace seen record fixed)
open WhirLifetimeSearch (prefixAt output path member on_path)
open WhirPreludeCases (logs tape)
open WhirCertificateInterval (lower remainder pending)
open WhirForcedLifetime (uncertified)
open WhirOpenPath (openAt)
open WhirSharedMachine (shared view)
open WhirAuxFinish (cell)
open scoped Classical
noncomputable section

variable {S : Type} (step : S → OracleMachine.Command S Case) (start : S) (q : ℕ)

theorem replay {l : Trace} (hl : l ∈ logs (record (prefixAt step start q)))
    {w : World} (hw : w ∈ cell l) {i : ℕ} (le : i ≤ q) :
    output step start i w = output step start i (tape l) := by
  let p := prefixAt step start i
  have m := member p w
  have a := (on_path p _ m w).mpr rfl
  have sub : seen (path p w) ⊆ seen l := by
    intro c hc
    obtain ⟨o,ho,h⟩ := Finset.mem_biUnion.mp hc
    rw [← (on_path _ _ hl w).mp hw]
    have pre := (OracleMachine.log_prefix step i q le start (shared w)).sublist.map view
    exact Finset.mem_biUnion.mpr ⟨o,List.mem_toFinset.mpr
      (pre.subset (List.mem_toFinset.mp ho)),h⟩
  have b : tape l ∈ cell (path p w) :=
    fun c hc => (hw c (sub hc)).symm.trans (a c hc)
  exact (fixed p _ m w a).trans (fixed p _ m _ b).symm

theorem same {l : Trace} (hl : l ∈ logs (record (prefixAt step start q)))
    {w : World} (hw : w ∈ cell l) :
    w ∈ openAt step start q ↔ tape l ∈ openAt step start q := by
  have eq : (fun i : Fin (q+1) => output step start i.val w) =
      fun i : Fin (q+1) => output step start i.val (tape l) :=
    funext fun i => replay step start q hl hw (Nat.le_of_lt_succ i.isLt)
  simp only [openAt,pending,Set.mem_ofPred_eq,eq,replay step start q hl hw le_rfl]

def unresolved := (logs (record (prefixAt step start q))).filter fun l =>
  tape l ∈ openAt step start q

def width := ∑ l ∈ unresolved step start q, (256 : ENNReal)⁻¹ ^ (seen l).card

theorem cells : openAt step start q = ⋃ l ∈ unresolved step start q, cell l := by
  ext w
  constructor
  · intro h
    have m := member (prefixAt step start q) w
    have a := (on_path _ _ m w).mpr rfl
    exact Set.mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr
      ⟨m,(same step start q m a).mp h⟩,a⟩
  · intro h
    obtain ⟨l,m,a⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨hl,b⟩ := Finset.mem_filter.mp m
    exact (same step start q hl a).mpr b

theorem measurable : MeasurableSet (openAt step start q) := by
  rw [cells]
  exact MeasurableSet.biUnion (Finset.countable_toSet _) fun _ _ => assignment_measurable _ _

theorem mass : law (openAt step start q) = width step start q := by
  rw [WhirAdaptiveSearch.partition (prefixAt step start q),width,unresolved,Finset.sum_filter]
  refine Finset.sum_congr rfl fun l hl => ?_
  split
  next h =>
    have sub : cell l ⊆ openAt step start q := fun _ hw => (same step start q hl hw).mpr h
    rw [Set.inter_eq_self_of_subset_left sub,cell,assignment_mass]
    rfl
  next h =>
    have empty : cell l ∩ openAt step start q = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro w ⟨hw,b⟩
      exact h ((same step start q hl hw).mp b)
    rw [empty,measure_empty]

theorem closed : openAt step start q = ∅ ↔ unresolved step start q = ∅ := by
  constructor
  · intro h
    simp [unresolved,h]
  · intro h
    simp [cells step start q,h]

theorem tighter : width step start q ≤ remainder step start q := by
  rw [← mass,← WhirCertificateInterval.pending_mass]
  exact measure_mono fun _ m => m.1

theorem bound :
    law (uncertified step start) ≤ lower step start q + width step start q := by
  rw [← mass,← WhirCertificateInterval.failed_mass]
  exact (measure_mono (WhirOpenPath.cover step start q)).trans (measure_union_le _ _)

theorem exact (stop : unresolved step start q = ∅) :
    law (uncertified step start) = lower step start q :=
  WhirOpenPath.exact step start ((closed step start q).mpr stop)

theorem charged (stop : unresolved step start q = ∅)
    (budget : WhirCaseUnion.average step start q ≤ 4096) :
    law (uncertified step start) ≤ 1 / 2^80 :=
  WhirOpenPath.charged step start ((closed step start q).mpr stop) budget

end
end FormalProof4FHE.HasteBoots.WhirOpenLogs
