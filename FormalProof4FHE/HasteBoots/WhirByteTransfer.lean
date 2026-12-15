module
public import FormalProof4FHE.HasteBoots.WhirExtractionReplay

@[expose] public section
/-! Transfer by local changes in the law of a single fresh byte.
Equal partial assignments shared by different logs are charged once. -/
namespace FormalProof4FHE.HasteBoots.WhirByteTransfer
noncomputable section
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory
open WhirExtractionReplay (cell cell_eq stream_only)
open WhirPacketMass (logs weight)
open WhirPreludeCases (tape)
open scoped Classical

/-- Coordinate, assignment after revealing the byte, and assignment before it. -/
abbrev Edge := Coordinate × Set World × Set World

def steps (w : World) : List Coordinate → Finset Edge
  | [] => ∅
  | c :: cs => insert (c,assignment (insert c cs.toFinset) w,assignment cs.toFinset w)
      (steps w cs)

theorem included (w : World) (cs : List Coordinate) (e : Edge) (h : e ∈ steps w cs) :
    e.1 ∈ cs ∧ assignment cs.toFinset w ⊆ e.2.1 := by
  induction cs with
  | nil => simp [steps] at h
  | cons c cs ih =>
    rw [steps,Finset.mem_insert] at h
    rw [List.toFinset_cons]
    rcases h with rfl | h
    · exact ⟨List.mem_cons_self,Set.Subset.rfl⟩
    obtain ⟨mem,sub⟩ := ih h
    exact ⟨List.mem_cons_of_mem _ mem,fun v hv => sub (fun x hx => hv x
      (Finset.mem_insert_of_mem hx))⟩

def charge (μ : Measure World) (e : Edge) :=
  μ e.2.1 - (256 : ENNReal)⁻¹ * μ e.2.2

def relative (μ : Measure World) (e : Edge) := charge μ e / law e.2.1

theorem telescoping (μ : Measure World) [IsProbabilityMeasure μ]
    (w : World) (cs : List Coordinate) (nd : cs.Nodup) :
    μ (assignment cs.toFinset w) ≤
      (1 + ∑ e ∈ steps w cs, relative μ e) * law (assignment cs.toFinset w) := by
  induction cs with
  | nil =>
    have empty : assignment ∅ w = Set.univ := by ext; simp [assignment]
    simp [steps,empty]
  | cons c cs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    let a := assignment cs.toFinset w
    let b := assignment (insert c cs.toFinset) w
    let e : Edge := (c,b,a)
    have new : e ∉ steps w cs := fun h => fresh (included w cs e h).1
    have pos : law b ≠ 0 := by
      unfold b
      rw [assignment_mass]
      exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by finiteness))
    have cancel : relative μ e * law b = charge μ e :=
      ENNReal.div_mul_cancel pos (measure_ne_top _ _)
    rw [List.toFinset_cons,steps,Finset.sum_insert new,add_left_comm,add_mul,cancel]
    refine le_trans (b := charge μ e + (256 : ENNReal)⁻¹ * μ a) le_tsub_add
      (add_le_add le_rfl ?_)
    rw [fresh_assignment_mass _ _ _ (by simpa using fresh),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih tail) bot_le

/-- Deduplication after reversal retains the first occurrence in the log.
The tail of the list is the history already revealed. -/
def order (l : List Observation) :=
  (l.flatMap fun o => (coordinates o).toList).reverse.dedup

theorem order_set (l : List Observation) : (order l).toFinset = footprint l := by
  ext
  simp [order,footprint]

def path (l : List Observation) := steps (tape l) (order l)
def edges (ls : Finset (List Observation)) := ls.biUnion path

theorem contains (l : List Observation) (e : Edge) (h : e ∈ path l) : cell l ⊆ e.2.1 := by
  simpa only [order_set,cell] using (included (tape l) (order l) e h).2

variable {S R : Type} (st : S → OracleMachine.Command S R) (s₀ : S) (b : ℕ)
    (ls : Finset (List Observation))

theorem only_stream (sub : ls ⊆ logs st s₀ b) (e : Edge) (h : e ∈ edges ls) :
    ∃ x, e.1 = .inl x := by
  obtain ⟨l,m,p⟩ := Finset.mem_biUnion.mp h
  apply stream_only st s₀ b l (sub m)
  rw [← order_set]
  exact List.mem_toFinset.mpr (included (tape l) (order l) e p).1

/-- The ideal mass below a shared edge cannot exceed the mass of
the assignment after that byte. The observation cells are disjoint. -/
theorem below (sep : Set.PairwiseDisjoint ↑ls cell) (e : Edge) :
    ∑ l ∈ ls.filter (fun l => e ∈ path l), weight l ≤ law e.2.1 := by
  let ds := ls.filter (fun l => e ∈ path l)
  have dis : Set.PairwiseDisjoint ↑ds cell :=
    fun _ hi _ hj => sep (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
  have cover : (⋃ l ∈ ds, cell l) ⊆ e.2.1 := by
    intro w h
    obtain ⟨l,mem,hw⟩ := Set.mem_iUnion₂.mp h
    exact contains l e (Finset.mem_filter.mp mem).2 hw
  have h := measure_mono (μ := law) cover
  rw [measure_biUnion_finset dis fun _ _ => assignment_measurable _ _] at h
  simpa only [weight,cell,assignment_mass] using h

theorem accumulated (μ : Measure World) (sep : Set.PairwiseDisjoint ↑ls cell)
    (keep : Finset (List Observation)) (incl : ls ⊆ keep) (cap : ENNReal)
    (bound : ∑ l ∈ ls, weight l ≤ cap) :
    (∑ l ∈ ls, (∑ e ∈ path l, relative μ e) * weight l) ≤
      ∑ e ∈ edges keep, min (charge μ e) (relative μ e * cap) := by
  have eq (l) (h : l ∈ ls) :
      (∑ e ∈ path l, relative μ e) * weight l =
        ∑ e ∈ edges keep,
          @ite ENNReal _ (Classical.propDecidable (e ∈ path l)) (relative μ e * weight l) 0 := by
    rw [Finset.sum_mul]
    have filter := Finset.sum_filter (s := edges keep) (fun e => e ∈ path l)
      (fun e => relative μ e * weight l)
    refine Eq.trans ?_ filter
    have same : (edges keep).filter (fun e => e ∈ path l) = path l :=
      Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr
        (fun _ m => Finset.mem_biUnion.mpr ⟨l,incl h,m⟩))
    rw [same]
  rw [Finset.sum_congr rfl eq,Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e _
  have filter := Finset.sum_filter (s := ls) (fun l => e ∈ path l)
    (fun l => relative μ e * weight l)
  refine le_trans (le_of_eq filter.symm) ?_
  rw [← Finset.mul_sum]
  apply le_min
  · refine (mul_le_mul_of_nonneg_left (below ls sep e) bot_le).trans ?_
    by_cases zero : law e.2.1 = 0
    · simp [zero]
    exact (ENNReal.div_mul_cancel zero (measure_ne_top _ _)).le
  · exact mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans bound) bot_le

def loss (μ : Measure World) (keep : Finset (List Observation)) (cap : ENNReal) :=
  ∑ e ∈ edges keep, min (charge μ e) (relative μ e * cap)

/-- The same byte accounting applies to any disjoint collection of replay cells. -/
theorem sum_bound (μ : Measure World) [IsProbabilityMeasure μ]
    (sep : Set.PairwiseDisjoint ↑ls cell)
    (keep : Finset (List Observation)) (cov : ls ⊆ keep) (cap : ENNReal)
    (bound : ∑ l ∈ ls, weight l ≤ cap) :
    ∑ l ∈ ls, μ (cell l) ≤ cap + loss μ keep cap := by
  refine le_trans (b := ∑ l ∈ ls, (weight l + (∑ e ∈ path l, relative μ e) * weight l)) ?_ ?_
  · apply Finset.sum_le_sum
    intro l _
    have h := telescoping μ (tape l) (order l) (List.nodup_dedup _)
    rw [order_set,add_mul,one_mul,assignment_mass] at h
    exact h
  · rw [Finset.sum_add_distrib]
    exact add_le_add bound (accumulated ls μ sep keep cov cap bound)

theorem local_bound (μ : Measure World) [IsProbabilityMeasure μ]
    (event : Set World) (det : ∀ a v, (WhirMerkleCache.past st s₀ b a).run =
      (WhirMerkleCache.past st s₀ b v).run → a ∈ event → v ∈ event)
    (keep : Finset (List Observation))
    (incl : ∀ l ∈ logs st s₀ b, tape l ∈ event → l ∈ keep)
    (cap : ENNReal) (bound : law event ≤ cap) :
    μ event ≤ cap + loss μ keep cap := by
  let ds := (logs st s₀ b).filter (fun l => tape l ∈ event)
  rw [WhirExtractionReplay.mass st s₀ b μ event det]
  rw [WhirPacketMass.mass st s₀ b event det] at bound
  have sub : ds ⊆ logs st s₀ b := Finset.filter_subset _ _
  have cov : ds ⊆ keep := fun l hl => incl l (sub hl) (Finset.mem_filter.mp hl).2
  have sep : Set.PairwiseDisjoint ↑ds cell := by
    intro i hi j hj ne
    change Disjoint (cell i) (cell j)
    rw [cell_eq st s₀ b _ (sub hi),cell_eq st s₀ b _ (sub hj)]
    exact Set.disjoint_left.mpr fun _ a c => ne (Eq.trans (Eq.symm a) c)
  exact sum_bound ds μ sep keep cov cap bound

theorem fresh (w : World) (cs : List Coordinate) (nd : cs.Nodup)
    (e : Edge) (h : e ∈ steps w cs) :
    ∃ s : Finset Coordinate, e.1 ∉ s ∧ e.2.1 = assignment (insert e.1 s) w ∧
      e.2.2 = assignment s w := by
  induction cs with
  | nil => simp [steps] at h
  | cons c cs ih =>
    obtain ⟨new,tail⟩ := List.nodup_cons.mp nd
    rw [steps,Finset.mem_insert] at h
    rcases h with rfl | h
    · exact ⟨cs.toFinset,fun m => new (List.mem_toFinset.mp m),rfl,rfl⟩
    exact ih tail h

theorem loss_zero (μ : Measure World) (cap : ENNReal)
    (upper : ∀ e ∈ edges ls, μ e.2.1 ≤ (256 : ENNReal)⁻¹ * μ e.2.2) :
    loss μ ls cap = 0 := by
  refine Finset.sum_eq_zero fun e h => ?_
  exact bot_unique (min_le_left _ _ |>.trans (tsub_eq_zero_of_le (upper e h)).le)

theorem ideal (cap : ENNReal) : loss law ls cap = 0 := by
  apply loss_zero
  intro e h
  obtain ⟨l,_,m⟩ := Finset.mem_biUnion.mp h
  obtain ⟨s,new,after,before⟩ := fresh (tape l) (order l) (List.nodup_dedup _) e m
  rw [after,before,fresh_assignment_mass _ _ _ new]

open WhirLookupRegistration (Setup Prelude)
open WhirStageReader (Spec planAt)
open NativeRootMessage (Digest)
open WhirRootRegistration (Registry)
open WhirMainStages (Machine)
open WhirPointwiseAudit (failure)
open WhirExtractionReplay (core acceptedLogs stable)

variable {br ks : Setup} {k gl gr rl rr pl pk index n m : ℕ}
    (l : Spec pl rl) (z : Spec pk rr) (pow18 : Bool) (d : Digest)
    [NeZero k] (budget fuel attempts : ℕ) (mode : Prelude br ks index k)
    (reg : Registry l z br ks n m k) (ctx : Digest)
    (left : WhirTableInput.Side gl) (right : WhirTableInput.Side gr)
    (x y : Machine k budget) (lc rc : Digest)

/-- No assumption on the distribution of rejected transcripts or
on the values at addresses outside accepting paths. -/
theorem extraction (μ : Measure World) [IsProbabilityMeasure μ]
    (hq : budget ≤ 2^46) (hn : budget * n ≤ 2^140)
    (fl : (planAt l d).Admissible gl) (fr : (planAt z d).Admissible gr) :
    μ (failure l z pow18 d budget fuel attempts mode reg ctx left right x y lc rc) ≤
      1 / 2^80 + loss μ (acceptedLogs l z pow18 d budget fuel attempts mode reg ctx
        left right x y lc rc) (1 / 2^80) := by
  refine local_bound _ _ _ μ _ (stable l z pow18 d budget fuel attempts mode reg ctx
    left right x y lc rc) _ ?_ _ (WhirPointwiseAudit.risk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hq hn fl fr)
  rintro log mem ⟨a,p,o,ok,_⟩
  exact Finset.mem_filter.mpr ⟨mem,a,p,o,ok⟩

end
end FormalProof4FHE.HasteBoots.WhirByteTransfer
