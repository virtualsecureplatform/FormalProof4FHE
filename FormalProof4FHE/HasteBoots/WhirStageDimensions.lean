module
public import FormalProof4FHE.HasteBoots.WhirStageOffsets

@[expose] public section
/-! Derive the two challenge degree limits from the existing packed
allocation, without imposing a product limit on physical rows. -/
namespace FormalProof4FHE.HasteBoots.WhirStageDimensions
open WhirStageOffsets (stageSize tableSize maskStart crossBase advance requests Stage Table)
open WhirStageReader (Spec planAt)
open WhirStageWire (Shape Book)
open WhirStageWeights (usable)
open NativeRootMessage (Digest)
open Finset
noncomputable section

variable {p r t : ℕ} {sh : Shape}

/-- At least one table in each stage has a nonzero payload width. -/
def populated (sh : Shape) := ∀ i : Stage sh, ∃ j : Table sh i, 0 < (sh.cells i j).val

theorem query_pos (bk : Book sh p r t) (i : Stage sh) : 0 < (sh.queries i).val := by
  obtain ⟨u,rfl⟩ := (finCongr bk.count).surjective i
  have w := (bk.parts u).width
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h,zero_mul] at w
  omega

theorem queries_at (bk : Book sh p r t) (i : Stage sh)
    (used : ∃ j : Table sh i, 0 < (sh.cells i j).val) :
    0 < (sh.queries i).val ∧ (sh.queries i).val ≤ stageSize sh i := by
  obtain ⟨j,hj⟩ := used
  exact ⟨query_pos bk i,(Nat.le_mul_of_pos_right _ hj).trans
    (single_le_sum (f := tableSize sh i) (fun _ _ => Nat.zero_le _) (mem_univ j))⟩

theorem queries (bk : Book sh p r t) (full : populated sh) (i : Stage sh) :
    0 < (sh.queries i).val ∧ (sh.queries i).val ≤ stageSize sh i :=
  queries_at bk i (full i)

theorem selected (bk : Book sh p r t) (j : Fin (t+1))
    (stages : sh.stages.val ≤ 32260)
    (q : (sh.queries (finCongr bk.count j)).val ≤ 32260) :
    (bk.parts j).degree + t < 2^33 := by
  have count := bk.count
  have pos := query_pos bk (finCongr bk.count j)
  have lanes := ((bk.parts j).query ⟨0,pos⟩).fit
  have width : 4+p ≤ 2^18 := (Nat.le_mul_of_pos_left _ (by positivity)).trans lanes
  have total := Nat.mul_le_mul q width
  rw [(bk.parts j).width] at total
  omega

theorem dimensions (bk : Book sh p r t) (full : populated sh)
    (space : (∑ i, stageSize sh i) + 4 ≤ usable) (j : Fin (t+1)) :
    (bk.parts j).degree + t < 2^33 := by
  have stages : sh.stages.val ≤ ∑ i, stageSize sh i := by
    simpa only [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin] using
      sum_le_sum (s := univ) (f := fun _ => 1)
        (g := stageSize sh) (fun i _ => (queries bk full i).1.trans_le (queries bk full i).2)
  let i := finCongr bk.count j
  have le := (queries bk full i).2
  have q := le.trans (single_le_sum (f := stageSize sh) (fun _ _ => Nat.zero_le _) (mem_univ i))
  rw [(WhirStageWeights.layout 0).1] at space
  exact selected bk j (by omega) (q.trans (by omega))

theorem allocated (s : Spec p r) (pr : Digest) (full : populated s.shape)
    (space : (∑ i, stageSize s.shape i) + 4 ≤ usable) :
    (planAt s pr).DegreeBound :=
  fun _ => (dimensions s.book full space s.j).le.trans (by decide +kernel)

theorem cursor (s : Spec p r) (pr : Digest) (full : populated s.shape)
    {start stop : ℕ} (ok : advance (requests s.shape) start = some stop) : (planAt s pr).DegreeBound := by
  have cap := ((WhirStageOffsets.success s.shape start stop).mp ok).1
  unfold maskStart crossBase at cap
  exact allocated s pr full (by omega)

/-- A single present physical row in each stage suffices. -/
theorem of_routes (bk : Book sh p r t)
    (hit : ∀ j, ∃ i ref, (bk.parts j).route i = .inl ref) : populated sh := by
  intro i
  obtain ⟨j,rfl⟩ := (finCongr bk.count).surjective i
  obtain ⟨_,ref,_⟩ := hit j
  exact ⟨ref.table,lt_of_lt_of_le (by positivity) ref.fits⟩

/-- The packed reader already carries the cursor capacity proof. -/
theorem reader (start : ℕ) (bk : Book sh p r t) (j : Fin (t+1))
    (plain : (bk.parts j).transpose = id) (cap : maskStart sh start + 4 ≤ usable)
    (head middle : ℕ) (gamma : InputIndexedOracle.Input → WhirGoldFour.K)
    (base : InputIndexedOracle.Input → WhirStageWire.Batch r t)
    (pr : Digest) (full : populated sh) :
    (planAt (WhirStageOffsets.reader start bk j plain cap head middle gamma base) pr).DegreeBound := by
  refine allocated _ _ full ?_
  change (∑ i, stageSize sh i) + 4 ≤ usable
  unfold maskStart crossBase at cap
  omega

/-- Stages with no row payload may be represented in the cross block. -/
def emptyStages (sh : Shape) := univ.filter fun i : Stage sh => stageSize sh i = 0

/-- A count suffices. No routing or disjointness condition is needed. -/
theorem stage_count (start : ℕ) (cap : maskStart sh start + 4 ≤ usable)
    (covered : (emptyStages sh).card ≤ ∑ i, WhirStageOffsets.vectorSize sh i) :
    sh.stages.val ≤ 32260 := by
  have count : sh.stages.val ≤ (∑ i, stageSize sh i) + (emptyStages sh).card := by
    have one (i : Stage sh) : 1 ≤ stageSize sh i + (if stageSize sh i = 0 then 1 else 0) := by
      split <;> omega
    simpa [sum_add_distrib,emptyStages,Stage] using
      sum_le_sum (s := univ) (fun i _ => one i)
  unfold maskStart crossBase at cap
  rw [(WhirStageWeights.layout 0).1] at cap
  omega

/-- The referenced table stores every lane of every query. One
cell in each other nonempty stage pays for its beta exponent. -/
theorem routed (bk : Book sh p r t) (j : Fin (t+1))
    (ref : WhirStageWire.Present sh p (finCongr bk.count j)) :
    (bk.parts j).degree + t + 1 ≤ (∑ i, stageSize sh i) + (emptyStages sh).card := by
  let k := finCongr bk.count j
  have width : 4+p ≤ (sh.cells k ref.table).val :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos ref.row)).trans ref.fits
  have payload : (bk.parts j).degree + 1 ≤ stageSize sh k := by
    rw [← (bk.parts j).width]
    exact (Nat.mul_le_mul_left _ width).trans
      (single_le_sum (f := tableSize sh k) (fun _ _ => Nat.zero_le _) (mem_univ ref.table))
  have one (i : Stage sh) : 1 + (if i = k then (bk.parts j).degree else 0) ≤
      stageSize sh i + (if stageSize sh i = 0 then 1 else 0) := by
    by_cases eq : i = k
    · subst i
      simp only [↓reduceIte]
      omega
    simp only [ite_eq_right eq]
    split <;> omega
  have total := sum_le_sum (s := univ) (fun i _ => one i)
  have combined : sh.stages.val + (bk.parts j).degree ≤
      (∑ i, stageSize sh i) + (emptyStages sh).card := by
    simpa [sum_add_distrib,emptyStages,Stage] using total
  have count := bk.count
  omega

/-- No table-width or shared-query hypothesis is needed on any stage. -/
theorem by_size (s : Spec p r) (pr : Digest)
    (space : (∑ i, stageSize s.shape i) + (emptyStages s.shape).card ≤ 2^48 + 1) :
    (planAt s pr).DegreeBound := by
  rintro ⟨_,ref,_⟩
  exact Nat.le_of_succ_le_succ ((routed s.book s.j ref).trans space)

/-- Cross storage can pay for every stage with zero row payload. -/
theorem sparse (start : ℕ) (bk : Book sh p r t) (j : Fin (t+1))
    (plain : (bk.parts j).transpose = id) (cap : maskStart sh start + 4 ≤ usable)
    (head middle : ℕ) (gamma : InputIndexedOracle.Input → WhirGoldFour.K)
    (base : InputIndexedOracle.Input → WhirStageWire.Batch r t)
    (pr : Digest) (covered : (emptyStages sh).card ≤ ∑ i, WhirStageOffsets.vectorSize sh i) :
    (planAt (WhirStageOffsets.reader start bk j plain cap head middle gamma base) pr).DegreeBound := by
  apply by_size
  change (∑ i, stageSize sh i) + (emptyStages sh).card ≤ 2^48 + 1
  unfold maskStart crossBase at cap
  rw [(WhirStageWeights.layout 0).1] at cap
  omega

end
end FormalProof4FHE.HasteBoots.WhirStageDimensions
