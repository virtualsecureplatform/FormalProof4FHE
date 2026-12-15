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

variable {p r t g : ℕ} {sh : Shape}

/-- At least one table in each stage has a nonzero payload width. -/
def populated (sh : Shape) := ∀ i : Stage sh, ∃ j : Table sh i, 0 < (sh.cells i j).val

theorem queries (bk : Book sh p r t) (full : populated sh) (i : Stage sh) :
    0 < (sh.queries i).val ∧ (sh.queries i).val ≤ stageSize sh i := by
  obtain ⟨j,hj⟩ := full i
  constructor
  · obtain ⟨u,rfl⟩ := (finCongr bk.count).surjective i
    have w := (bk.parts u).width
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at w
    omega
  · exact (Nat.le_mul_of_pos_right _ hj).trans
      (single_le_sum (f := tableSize sh i) (fun _ _ => Nat.zero_le _) (mem_univ j))

theorem dimensions (bk : Book sh p r t) (full : populated sh)
    (space : (∑ i, stageSize sh i) + 4 ≤ usable) (j : Fin (t+1)) :
    (bk.parts j).degree + t < 2^33 := by
  have stages : sh.stages.val ≤ ∑ i, stageSize sh i := by
    simpa only [sum_const,smul_eq_mul,mul_one,card_univ,Fintype.card_fin] using
      sum_le_sum (s := univ) (f := fun _ => 1)
        (g := stageSize sh) (fun i _ => (queries bk full i).1.trans_le (queries bk full i).2)
  let i := finCongr bk.count j
  obtain ⟨pos,le⟩ := queries bk full i
  have q := le.trans (single_le_sum (f := stageSize sh) (fun _ _ => Nat.zero_le _) (mem_univ i))
  have count := bk.count
  have lanes := ((bk.parts j).query ⟨0,pos⟩).fit
  have width : 4+p ≤ 2^18 := (Nat.le_mul_of_pos_left _ (by positivity)).trans lanes
  rw [(WhirStageWeights.layout 0).1] at space
  have total := Nat.mul_le_mul (show (sh.queries i).val ≤ 32260 by omega) width
  unfold i at total
  rw [(bk.parts j).width] at total
  omega

theorem allocated (s : Spec p r) (pr : Digest) (full : populated s.shape)
    (space : (∑ i, stageSize s.shape i) + 4 ≤ usable) (groups : g ≤ 2^64 ∨ r ≤ 2^64) :
    (planAt s pr).Admissible g :=
  ⟨Or.inr ((dimensions s.book full space s.j).le.trans (by decide +kernel)),groups⟩

theorem cursor (s : Spec p r) (pr : Digest) (full : populated s.shape)
    {start stop : ℕ} (ok : advance (requests s.shape) start = some stop)
    (groups : g ≤ 2^64 ∨ r ≤ 2^64) : (planAt s pr).Admissible g := by
  have cap := ((WhirStageOffsets.success s.shape start stop).mp ok).1
  unfold maskStart crossBase at cap
  exact allocated s pr full (by omega) groups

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
    (pr : Digest) (full : populated sh) (groups : g ≤ 2^64 ∨ r ≤ 2^64) :
    (planAt (WhirStageOffsets.reader start bk j plain cap head middle gamma base) pr).Admissible g := by
  refine allocated _ _ full ?_ groups
  change (∑ i, stageSize sh i) + 4 ≤ usable
  unfold maskStart crossBase at cap
  omega

end
end FormalProof4FHE.HasteBoots.WhirStageDimensions
