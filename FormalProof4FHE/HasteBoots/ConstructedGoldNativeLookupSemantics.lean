module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork
public import FormalProof4FHE.HasteBoots.CanonicalLookupMembership
@[expose] public section

/-! Application-facing lookup tuples read the actual constructed rectangular
descriptor at original native word addresses. The canonical native source
family is proved equal internally; no new source, opening truth or padding
certificate is supplied. Every one of the four coefficient lanes is kept. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open ConstructedGoldNativeIdentityWork (Caller)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeGoldBatchOpening (Opening)
open InputIndexedOracle (World sha512)
open OracleProgram (Program run)
open MatrixFold (Cube)
noncomputable section

variable {Memory A : Type} {bundle : Bundle} {stage : Stage} {roots : Vector Digest}
    {template : NativeGoldHelperVerification.Context (Vector Opening)} {program : Program A} {world : World}

local notation "Ctx" => ConstructedGoldNativeLookupContext.context bundle stage roots template

def sources (caller : Caller Memory bundle stage roots template program world)
    (index : Fin caller.origin.ready.jobs.length) (dummy : Digest) :=
  ConstructedGoldNativeLookupSources.logicalSources bundle stage roots template caller.origin index (caller.job index) dummy (run program world).run.2

theorem sources_eq (caller : Caller Memory bundle stage roots template program world)
    (index : Fin caller.origin.ready.jobs.length) (dummy : Digest) :
    CanonicalAllocatedJob.sources (caller.data index) dummy = sources caller index dummy :=
  ConstructedGoldNativeLookupSources.sources_eq_logical bundle stage roots template caller.origin index (caller.job index)
    (caller.data index).geometry dummy (run program world).run.2

def tuples (caller : Caller Memory bundle stage roots template program world)
    (index : Fin caller.origin.ready.jobs.length) (dummy : Digest) :=
  LookupTupleTest.tuples (caller.origin.ready.jobs.get index).tag.request
    (NativeScalarQueryShape.checked_power _ _ _ (caller.job index).view.shape) (caller.job index).view.enough (sources caller index dummy)

theorem tuples_eq (caller : Caller Memory bundle stage roots template program world)
    (index : Fin caller.origin.ready.jobs.length) (dummy : Digest) :
    CanonicalLookupMembership.tuples (caller.data index) dummy = tuples caller index dummy := by
  unfold CanonicalLookupMembership.tuples tuples
  rw [sources_eq caller index dummy]
  rfl

def word (caller : Caller Memory bundle stage roots template program world)
    (index : Fin caller.origin.ready.jobs.length) (dummy : Digest)
    (position : Fin (caller.origin.ready.jobs.get index).tag.request.terminal.logicalLength.val)
    (column : Fin (caller.origin.ready.jobs.get index).tag.request.columns) :=
      SubclaimSourceLayout.lookup
        (ConstructedGoldNativeSource.decoded bundle stage dummy (sha512 world (GoldContextInput.bytes (parameters bundle stage)))
          ((Ctx).registry.val.get ((caller.job index).slots.slot column)).root
          (SourceHistoryOwnerLog.selected (run program world).run.2 (sha512 world (GoldContextInput.bytes (parameters bundle stage)))
            ((Ctx).registry.val.get ((caller.job index).slots.slot column)).root))
        (position.val/4)
        (Fin.cast (ConstructedGoldRoleSourceDescriptors.source_width bundle stage caller.original).symm
          ⟨position.val%4,Nat.mod_lt _ (by decide)⟩)

/-- The original active word address has low two lane bits and remaining
row bits. Reading it uses the same raw-decoded physical matrix and immutable
source owner as the application descriptor, including unused high rows. -/
theorem tuple_component (caller : Caller Memory bundle stage roots template program world)
    (index : Fin caller.origin.ready.jobs.length) (dummy : Digest)
    (position : Fin (caller.origin.ready.jobs.get index).tag.request.terminal.logicalLength.val)
    (column : Fin (caller.origin.ready.jobs.get index).tag.request.columns) :
    tuples caller index dummy position column = word caller index dummy position column := by
  unfold word
  let shape := NativeScalarQueryShape.checked_power _ _ _ (caller.job index).view.shape
  let enough := Nat.add_sub_of_le (caller.job index).view.enough
  let cell := LookupReciprocalEnforcement.cells enough (position.castAdd _)
  let row := (LookupSourceFlattening.split cell).2
  let lane := (ExtensionQuery.nativeLanes shape).symm (LookupSourceFlattening.split cell).1
  have width : 3+caller.origin.padding = 4 :=
    (ConstructedGoldNativeLookupSources.source_width bundle stage roots template caller.origin ((caller.job index).slots.slot column)).symm.trans
      (ConstructedGoldRoleSourceDescriptors.source_width bundle stage caller.original)
  have address : position.val = lane.val+(3+caller.origin.padding)*(FlatMatrixFold.index caller.lookup.body.sourceVariables row).val :=
    (LookupReciprocalEnforcement.cells_address enough (position.castAdd _)).symm.trans (LookupSourceFlattening.flatten_address shape cell)
  have small : lane.val < 4 := by rw [← width]; exact lane.isLt
  have address4 : position.val = lane.val+4*(FlatMatrixFold.index caller.lookup.body.sourceVariables row).val :=
    address.trans (congrArg (fun width => lane.val+width*(FlatMatrixFold.index caller.lookup.body.sourceVariables row).val) width)
  have rowEq : (FlatMatrixFold.index caller.lookup.body.sourceVariables row).val = position.val/4 := by omega
  have laneEq : lane.val = position.val%4 := by omega
  change SubclaimSourceLayout.lookup _ (FlatMatrixFold.index caller.lookup.body.sourceVariables row).val
    (Fin.cast (ConstructedGoldNativeLookupSources.source_width bundle stage roots template caller.origin ((caller.job index).slots.slot column)).symm lane) = _
  rw [rowEq]
  congr 1
  apply Fin.ext
  exact laneEq

/-- A smaller application view reads this same physical word whenever its
row address fits. Zero high bits change the presentation, not the source. -/
theorem word_at_arity (caller : Caller Memory bundle stage roots template program world)
    (index : Fin caller.origin.ready.jobs.length) (dummy : Digest)
    (position : Fin (caller.origin.ready.jobs.get index).tag.request.terminal.logicalLength.val)
    (column : Fin (caller.origin.ready.jobs.get index).tag.request.columns) (arity : ℕ) (fits : position.val/4 < 2^arity) :
    word caller index dummy position column =
      ConstructedGoldNativeSource.logical bundle stage dummy (sha512 world (GoldContextInput.bytes (parameters bundle stage)))
        ((Ctx).registry.val.get ((caller.job index).slots.slot column)).root (run program world).run.2 arity
        ((FlatMatrixFold.index arity).symm ⟨position.val/4,fits⟩)
        (Fin.cast (ConstructedGoldRoleSourceDescriptors.source_width bundle stage caller.original).symm
          ⟨position.val%4,Nat.mod_lt _ (by decide)⟩) := by
  unfold word ConstructedGoldNativeSource.logical PaddedSourceAddress.logical
  rw [Equiv.apply_symm_apply]

/-- Distinct registry slots with the same original root share the whole
constructed source, even if a lookup repeats or aliases their addresses. -/
theorem root_alias (caller : Caller Memory bundle stage roots template program world)
    (index : Fin caller.origin.ready.jobs.length) (dummy : Digest)
    (left right : Fin (caller.origin.ready.jobs.get index).tag.request.columns)
    (same : ((Ctx).registry.val.get ((caller.job index).slots.slot left)).root =
      ((Ctx).registry.val.get ((caller.job index).slots.slot right)).root) :
    sources caller index dummy left = sources caller index dummy right := by
  unfold sources ConstructedGoldNativeLookupSources.logicalSources ConstructedGoldNativeLookupSources.logicalAt
  rw [same]

theorem tuples_word (caller : Caller Memory bundle stage roots template program world)
    (index : Fin caller.origin.ready.jobs.length) (dummy : Digest) :
    tuples caller index dummy = word caller index dummy := by
  funext position column
  exact tuple_component caller index dummy position column

def Nonmember (caller : Caller Memory bundle stage roots template program world)
    (index : Fin caller.origin.ready.jobs.length) (dummy : Digest) : Prop :=
  ∃ position, ∀ row, word caller index dummy position ≠ LookupTupleTest.publicRows (caller.origin.ready.jobs.get index).tag.request row

theorem nonmember_iff (caller : Caller Memory bundle stage roots template program world)
    (index : Fin caller.origin.ready.jobs.length) (dummy : Digest) :
    Nonmember caller index dummy ↔ CanonicalLookupMembership.Nonmember (caller.data index) dummy := by
  unfold Nonmember CanonicalLookupMembership.Nonmember
  rw [tuples_eq caller index dummy,tuples_word caller index dummy]
  rfl

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSemantics
