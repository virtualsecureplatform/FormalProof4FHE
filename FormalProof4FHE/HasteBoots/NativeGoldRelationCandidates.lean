module
public import FormalProof4FHE.HasteBoots.NativeGoldRelationKeyDecoder
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductCandidates
public import FormalProof4FHE.HasteBoots.NativeGoldSingleSourceMeaning
public import FormalProof4FHE.HasteBoots.NativeGoldSingleSelectedTable
public import FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityValues
public import FormalProof4FHE.HasteBoots.FirstReadMissKernel
public import FormalProof4FHE.HasteBoots.ProgramSourceReadCut
@[expose] public section

/-! Relation instances for the ZeroCheck kernels. A relation instance
(`Candidates`) computes, from the observations before a first stream read and
the stream input, a finite list of candidate factor tables together with their
packed shape. `keyed` is the instance of a single canonical packed relation
whose factors are all committed sources: the shape and the ordered source
keys are decoded from the last relation frame of the input, and each factor
table is read by a per-slot `Reader` from its key and the owner log selected
by the earlier observations.

Claimed: the size bound of `keyed`; the slice family of an instance for
`FirstReadMissKernel` and the inclusion of an equality miss of a member in its
event (`equality_event`); the natural reading of the cube of a rectangular
source table (`reading`) agrees with the cube of an accepted view
(`reading_view`); a key of the decoded frame has the same selected owner log
at the first read and in the full history (`frozen`). Not claimed: that any
verifier run produces a member, or any probability bound. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRelationCandidates
open NativeGoldPackedShape (Shape Admitted)
open NativeRootInputView (relationSources)
open NativeGoldKeySwitchProductCandidates (natural)
open NativeBrakedownContext (Parameters)
open NativeGoldBlockCode (Stored)
open NativeCanonicalLookupWire (Source)
open NativeRootFamilySourceSelection (Log)
open FirstReadMissKernel (Slices Family Missed)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (Input World)
open OracleProgram (Program run runPrefix)
noncomputable section

/-- Candidate factor tables of a ZeroCheck together with their shape. -/
abbrev Member := Σ shape : Shape, NativeGoldRelationRecovery.Source shape

/-- A relation instance: the candidates available at a first stream read,
computed from the earlier observations and the stream input. -/
abbrev Candidates := List Observation → Input → List Member

/-- Per-slot reader of a factor table from its source key and owner log, at a
nominal lane width. -/
abbrev Reader := ℕ → Source → Log → (width : ℕ) → ℕ → Fin width → Goldilocks

/-- Factor tables of a decoded relation frame for the owner logs selected by `history`. -/
def tables (reader : Reader) (history : List Observation) (shape : Shape) (keys : List Source) :
    NativeGoldRelationRecovery.Source shape :=
  fun factor => match keys[factor.val]? with
    | none => fun _ _ => 0
    | some key => reader factor.val key (SourceHistoryOwnerLog.selected history key.1 key.2) shape.width.val

/-- The instance of a single canonical packed relation of committed sources. -/
def keyed (reader : Reader) : Candidates :=
  fun history input => match NativeGoldRelationKeyDecoder.decode input with
    | none => []
    | some fields => [⟨fields.1,tables reader history fields.1 (relationSources fields)⟩]

theorem keyed_size (reader : Reader) (history : List Observation) (input : Input) :
    (keyed reader history input).length ≤ input.length := by
  unfold keyed
  cases decoded : NativeGoldRelationKeyDecoder.decode input with
  | none => exact Nat.zero_le _
  | some fields =>
    exact Nat.pos_of_ne_zero (fun empty => NativeGoldRelationKeyDecoder.decode_nonempty input fields decoded
      (List.eq_nil_of_length_eq_zero empty))

theorem keyed_member (reader : Reader) (history : List Observation) (input : Input)
    (fields : NativeRootInputView.RelationBindingFields) (decoded : NativeGoldRelationKeyDecoder.decode input = some fields) :
    (⟨fields.1,tables reader history fields.1 (relationSources fields)⟩ : Member) ∈ keyed reader history input := by
  unfold keyed
  rw [decoded]
  exact List.mem_singleton.mpr rfl

/-- Slices at another pair of equal dimensions. -/
def transport {w v width vars : ℕ} (sameWidth : w = width) (sameVars : v = vars) (slices : Slices w v) : Slices width vars :=
  sameWidth ▸ sameVars ▸ slices

theorem missed_transport {w v width vars : ℕ} (sameWidth : w = width) (sameVars : v = vars) (slices : Slices w v)
    (input : Input) (world : World) (missed : Missed slices input world) :
    Missed (transport sameWidth sameVars slices) input world := by
  subst sameWidth sameVars
  exact missed

open Classical in
/-- Equality slices of a member of the given dimensions. -/
def slices (width vars : ℕ) (member : Member) : Option (Slices width vars) :=
  if fits : Admitted member.1 ∧ member.1.width.val = width ∧ member.1.numVariables.val-1 = vars then
    some (transport fits.2.1 fits.2.2 (NativeGoldSingleEqualityValues.slices member.1 fits.1 member.2))
  else none

/-- Slice family of a relation instance at fixed dimensions. -/
def family (candidates : Candidates) (width vars : ℕ) : Family width vars :=
  fun history input => (candidates history input).filterMap (slices width vars)

theorem family_size (candidates : Candidates) (size : ∀ history input, (candidates history input).length ≤ input.length)
    (width vars : ℕ) (history : List Observation) (input : Input) :
    (family candidates width vars history input).length ≤ input.length :=
  (List.length_filterMap_le _ _).trans (size history input)

/-- An equality miss of a member at a first read is a kernel event of the family. -/
theorem equality_event {A : Type} (candidates : Candidates) (width vars : ℕ) (program : Program A) (world : World)
    (input : Input) (first : ProgramFirstStreamRead.First program world input) (shape : Shape)
    (source : NativeGoldRelationRecovery.Source shape)
    (member : (⟨shape,source⟩ : Member) ∈ candidates (runPrefix first.position program world).run.2 input)
    (admitted : Admitted shape) (sameWidth : shape.width.val = width) (sameVars : shape.numVariables.val-1 = vars)
    (missed : Missed (NativeGoldSingleEqualityValues.slices shape admitted source) input world) :
    FirstReadMissKernel.Event (family candidates width vars) program world := by
  refine ⟨input,first,transport sameWidth sameVars (NativeGoldSingleEqualityValues.slices shape admitted source),?_,
    missed_transport sameWidth sameVars _ input world missed⟩
  apply List.mem_filterMap.mpr
  refine ⟨⟨shape,source⟩,member,?_⟩
  unfold slices
  rw [dite_eq_left ⟨admitted,sameWidth,sameVars⟩]

theorem natural_reindex {n m w : ℕ} (equal : n = m) (table : MatrixFold.Cube m → Fin w → Goldilocks) (width : ℕ) :
    natural (QueryReindex.source equal table) width = natural table width := by
  subst equal
  rfl

/-- Natural cell/lane reading of the cube of a rectangular source table; zero
when the row length is not the power of two of the native split. -/
def reading (parameters : Parameters Stored)
    (table : Fin (2^parameters.leftVariables.val) → Fin parameters.code.messageLength.val → Fin parameters.width.val → Goldilocks)
    (width : ℕ) : ℕ → Fin width → Goldilocks :=
  if length : parameters.code.messageLength.val = 2^(parameters.numVariables.val-parameters.leftVariables.val) then
    natural (QueryRectangularNativeMeaning.source parameters (parameters.numVariables.val-parameters.leftVariables.val) length table) width
  else fun _ _ => 0

/-- The cube of an accepted view is the reading of the common decoder at the
view's key and log, for any equal parameter object. -/
theorem reading_view {dummy : Digest} {ctx : NativeGoldPcsExecution.Context} {world : World}
    {work : NativeGoldPcsWorkers.Prepared} {history : List Observation} {origin : CacheBackedSingleOpening.Origin ctx}
    (view : SingleOpeningRectangularAcceptance.View dummy ctx world work history origin)
    (parameters : Parameters Stored) (same : ctx.parameters = parameters)
    (primitive : GoldCommonSourceTable.Primitive parameters) (capacity : GoldCommonSourceTable.Capacity parameters)
    (radius width : ℕ) :
    natural (NativeGoldSingleSourceMeaning.View.cube view radius) width =
      reading parameters (GoldCommonSourceTable.rectangular parameters primitive capacity dummy view.context ctx.root view.log radius)
        width := by
  subst same
  have dimensions := SingleOpeningExtractedTableMeaning.prepared_dimensions ctx world work view.prepared
  unfold reading NativeGoldSingleSourceMeaning.View.cube NativeGoldSingleSourceMeaning.View.tableCube
  rw [dite_eq_left dimensions.2,natural_reindex,NativeGoldSingleSelectedTable.view_table view radius]

/-- A key of the relation frame decoded from a first-read input has the same
selected owner log before the read and in the full history. -/
theorem frozen {A : Type} (dummy : Digest) {program : Program A} {world : World} {input : Input}
    (first : ProgramFirstStreamRead.First program world input) (fields : NativeRootInputView.RelationBindingFields)
    (decoded : NativeGoldRelationKeyDecoder.decode input = some fields) (key : Source) (member : key ∈ relationSources fields) :
    SourceHistoryOwnerLog.selected (run program world).run.2 key.1 key.2 =
      SourceHistoryOwnerLog.selected (runPrefix first.position program world).run.2 key.1 key.2 :=
  ProgramSourceReadCut.resolved dummy first key (by
    rw [← ProgramSourceReadCut.sourceKeys_eq_native]
    exact (ProgramSourceReadCut.direct_sourceKeys _ _).subset
      (NativeGoldRelationKeyDecoder.decode_mentions input fields decoded member))

end
end FormalProof4FHE.HasteBoots.NativeGoldRelationCandidates
