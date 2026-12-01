module
public import FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingLaw
@[expose] public section

/-! Analysis coverage at one actual first-read position. Witnesses retain
original decoded sources, native entries and context cuts. Comparing safe
witnesses inside one completed posterior incurs no counterfactual bad-event
charge and no union over original jobs or trusted relations. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent
open ClassicalGoldRoleBundle (Bundle Stage)
open NativeGoldRadixProgram (Context Reached linearContext)
open NativeGoldLinearPairFiber (Ready)
open NativeGoldLinearReaderCuts (phase)
open NativeRootMessage (Digest)
open InputIndexedOracle (World law)
open OracleProgram (Program run runPrefix)
open MeasureTheory ProbabilityTheory
noncomputable section

abbrev completedPrefix {A : Type} (program : Program A) (position : ℕ) :=
  ReceiptCandidateCompletion.extend (fun candidate => runPrefix position program candidate)

structure Witness {A Memory : Type} (program : Program A) (bundle : Bundle) (stage : Stage) (bits : NativeGoldPbsDigits.Bits)
    (single : NativeGoldPcsProgram.Scheduler Memory) (dummy : Digest) (position : ℕ) (world : World) where
  context : Context
  reached : Reached Memory
  layout : NativeGoldRadixLayout.Spec context reached
  common : OriginalGoldLinearValues.Common bundle stage program dummy (linearContext context reached.assembly reached.relations)
    single world reached.linearWork reached.linear
  ready : Ready program bundle stage (linearContext context reached.assembly reached.relations) world reached.linearWork
  stop : OriginalGoldLinearFirstZero.Stop bundle stage context world reached layout program dummy single common
  index : Fin reached.linearWork.bound.first.parameters.numVariables.val
  reader : NativeGoldLinearReaders.Reader reached.linearWork.bound.first.parameters.width context.runtime.fieldFuel world reached.linearWork.bound.parent
    reached.linearWork.compression (run program world).run.2 index.val
  atStop : index.val = stop.index
  first : ProgramFirstStreamRead.First program world (phase reader).pending.input
  atPosition : first.position = position
  canonical : context.input.config.bits = bits

def Hazard {A Memory : Type} (program : Program A) (bundle : Bundle) (stage : Stage) (bits : NativeGoldPbsDigits.Bits)
    (single : NativeGoldPcsProgram.Scheduler Memory) (dummy : Digest) (position : ℕ) (world : World) : Prop :=
  Nonempty (Witness program bundle stage bits single dummy position world) ∧
    ¬ ProgramReceiptCoverage.Bad program world ∧ ¬ ProgramReceiptCollision.Bad program world

theorem input_eq {A Memory : Type} {program : Program A} {bundle : Bundle} {stage : Stage} {bits : NativeGoldPbsDigits.Bits}
    {single : NativeGoldPcsProgram.Scheduler Memory} {dummy : Digest} {position : ℕ} {world other : World}
    (left : Witness program bundle stage bits single dummy position world) (right : Witness program bundle stage bits single dummy position other)
    (fiber : (completedPrefix program position other).run = (completedPrefix program position world).run) :
    (phase left.reader).pending.input = (phase right.reader).pending.input := by
  have old := ReceiptCandidateCompletion.old_packet (fun candidate => runPrefix position program candidate) world other fiber
  have first := left.first.selected
  have second := right.first.selected
  rw [left.atPosition] at first
  rw [right.atPosition,old] at second
  exact Option.some.inj (first.symm.trans second)

theorem fixed_event {A Memory : Type} {program : Program A} {bundle : Bundle} {stage : Stage} {bits : NativeGoldPbsDigits.Bits}
    {single : NativeGoldPcsProgram.Scheduler Memory} {dummy : Digest} {position : ℕ} {world other : World}
    (left : Witness program bundle stage bits single dummy position world) (right : Witness program bundle stage bits single dummy position other)
    (fiber : (completedPrefix program position other).run = (completedPrefix program position world).run)
    (safe : ¬ ProgramReceiptCoverage.Bad program world) (otherSafe : ¬ ProgramReceiptCoverage.Bad program other)
    (collisionSafe : ¬ ProgramReceiptCollision.Bad program world) :
    OriginalGoldLinearStoppingLaw.killed bundle stage left.stop.remaining (phase left.reader) left.stop.table other := by
  have same := input_eq left right fiber
  have atFirst : (completedPrefix program left.first.position other).run = (completedPrefix program left.first.position world).run := by
    simpa only [left.atPosition] using fiber
  have table := OriginalGoldLinearResidualFiber.table_heq program bundle stage left.context right.context world other left.reached right.reached
    left.layout right.layout single dummy left.common right.common left.ready right.ready left.stop right.stop left.index right.index
    left.reader right.reader left.atStop right.atStop same (left.canonical.trans right.canonical.symm) left.first atFirst safe otherSafe collisionSafe
  have ordinal := (NativeGoldLinearMatchedSlots.binding program program _ _ world other _ _ left.ready.1 right.ready.1
    left.index right.index left.reader right.reader same).2.2.1
  have count : left.stop.remaining = right.stop.remaining := by
    have leftArity := MatrixFoldFirstZero.arity left.stop.cut
    have rightArity := MatrixFoldFirstZero.arity right.stop.cut
    have leftIndex := left.atStop
    have rightIndex := right.atStop
    omega
  have transfer (n m : ℕ) (equal : n = m)
      (values : MatrixFold.Cube (n+1) → Fin (ClassicalGoldRoleBundle.parameters bundle stage).width.val → NativeFields.Goldilocks)
      (otherValues : MatrixFold.Cube (m+1) → Fin (ClassicalGoldRoleBundle.parameters bundle stage).width.val → NativeFields.Goldilocks)
      (tables : HEq values otherValues) :
      OriginalGoldLinearStoppingLaw.killed bundle stage m (phase right.reader) otherValues other →
      OriginalGoldLinearStoppingLaw.killed bundle stage n (phase left.reader) values other := by
    cases equal
    cases eq_of_heq tables
    exact (OriginalGoldLinearStoppingLaw.input_congr bundle stage n (phase left.reader) (phase right.reader) values other same rfl).mpr
  exact transfer _ _ count left.stop.table right.stop.table table
    (OriginalGoldLinearStoppingLaw.actual program bundle stage right.context other right.reached right.layout single dummy right.common right.ready
      right.stop right.index right.reader right.atStop)

theorem conditional {A Memory : Type} (program : Program A) (bundle : Bundle) (stage : Stage) (bits : NativeGoldPbsDigits.Bits)
    (single : NativeGoldPcsProgram.Scheduler Memory) (dummy : Digest) (position : ℕ) (world : World) :
    (law[|{other | (completedPrefix program position other).run = (completedPrefix program position world).run}])
      {other | Hazard program bundle stage bits single dummy position other} ≤ OriginalGoldLinearStoppingLaw.rate bundle stage := by
  have replay := ReceiptCandidateCompletion.replay (OracleProgram.prefix_replay position program)
  by_cases existsWitness : ∃ other, (completedPrefix program position other).run = (completedPrefix program position world).run ∧
      Hazard program bundle stage bits single dummy position other
  · obtain ⟨reference,packet,⟨⟨left⟩,safe,collisionSafe⟩⟩ := existsWitness
    rw [←packet]
    have restricted := NativeShakeProjection.conditional_event_congr replay reference
      (Hazard program bundle stage bits single dummy position)
      (fun other => Hazard program bundle stage bits single dummy position other ∧
        (completedPrefix program position other).run = (completedPrefix program position reference).run)
      (by intro other same; simp only [same,and_true])
    rw [restricted]
    have included : {other | Hazard program bundle stage bits single dummy position other ∧
        (completedPrefix program position other).run = (completedPrefix program position reference).run} ⊆
        {other | OriginalGoldLinearStoppingLaw.killed bundle stage left.stop.remaining (phase left.reader) left.stop.table other} := by
      rintro other ⟨⟨⟨right⟩,otherSafe,_⟩,same⟩
      exact fixed_event left right same safe otherSafe collisionSafe
    apply (measure_mono included).trans
    simpa only [left.atPosition] using OriginalGoldLinearStoppingLaw.conditional program bundle stage left.context reference left.reached left.layout
      single dummy left.common left.ready left.stop left.index left.reader left.first
  · have empty := NativeShakeProjection.conditional_event_congr replay world
      (Hazard program bundle stage bits single dummy position) (fun _ => False) (by
        intro other same
        exact ⟨fun member => existsWitness ⟨other,same,member⟩,False.elim⟩)
    rw [empty]
    simp only [Set.ofPred_false,measure_empty]
    exact zero_le

theorem covers {A Memory : Type} (program : Program A) (bundle : Bundle) (stage : Stage) (bits : NativeGoldPbsDigits.Bits) (ctx : Context)
    (world : World) (reached : Reached Memory) (layout : NativeGoldRadixLayout.Spec ctx reached)
    (single : NativeGoldPcsProgram.Scheduler Memory) (dummy : Digest)
    (common : OriginalGoldLinearValues.Common bundle stage program dummy (linearContext ctx reached.assembly reached.relations)
      single world reached.linearWork reached.linear)
    (ready : Ready program bundle stage (linearContext ctx reached.assembly reached.relations) world reached.linearWork)
    (miss : OriginalGoldLinearCompression.Miss bundle stage ctx world reached layout program dummy single common)
    (canonical : ctx.input.config.bits = bits) :
    (∃ position, Hazard program bundle stage bits single dummy position world) ∨
      ProgramReceiptCoverage.Bad program world ∨ ProgramReceiptCollision.Bad program world := by
  by_cases safe : ProgramReceiptCoverage.Bad program world
  · exact Or.inr (Or.inl safe)
  by_cases collision : ProgramReceiptCollision.Bad program world
  · exact Or.inr (Or.inr collision)
  obtain ⟨stop⟩ := OriginalGoldLinearFirstZero.stopped bundle stage ctx world reached layout program dummy single common miss
  obtain ⟨index,atStop,reader,_,⟨first⟩⟩ := OriginalGoldLinearFirstZero.reader bundle stage ctx world reached layout program dummy single common ready.2.2.2 stop
  exact Or.inl ⟨first.position,⟨⟨⟨ctx,reached,layout,common,ready,stop,index,reader,atStop,first,rfl,canonical⟩⟩,safe,collision⟩⟩

end
end FormalProof4FHE.HasteBoots.OriginalGoldLinearStoppingEvent
