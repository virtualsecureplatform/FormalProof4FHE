module
public import FormalProof4FHE.HasteBoots.ConstructedGoldBlindSourceParameters
public import FormalProof4FHE.HasteBoots.ConstructedGoldRectangularSource
public import FormalProof4FHE.HasteBoots.RectangularSourceGeometry
@[expose] public section

/-! Original blind lookup sources and helpers use the actual retained Gold
allocations. Original packing is four lanes; helper packing is three lanes
with four code symbols. Query counts come from their respective stored records. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry
open ClassicalGoldRoleBundle (Bundle parameters entry)
open ConstructedGoldSourceDescriptor (Configuration heights)
open ConstructedGoldBlindSourceParameters (source queries)
open PaddedMixedWidthLookupOpeningFamily (Root)
noncomputable section

def helper (bundle : Bundle) (radius : ℕ) :
    RecordedRectangularSource.Parameters NativeFields.Goldilocks Configuration heights 3 4 :=
  ConstructedGoldRectangularSource.helper bundle .helper (Or.inl rfl) radius

def helperQueries (bundle : Bundle) : ℕ := (parameters bundle .helper).queries.val

/-- Native helper allocation supplies its full physical row dimension. -/
theorem helper_dimensions (bundle : Bundle) (radius : ℕ) :
    (helper bundle radius).front + (helper bundle radius).suffix = 21 := by
  have retained := ConstructedGoldRectangularSource.reindex_geometry
    (ConstructedGoldRectangularSource.descriptor (NativeGoldRoleConstruction.ofCalibrated bundle) .helper radius)
    (ConstructedGoldRoleSourceDescriptors.helper_widths bundle .helper (Or.inl rfl)).1
    (ConstructedGoldRoleSourceDescriptors.block_width bundle .helper)
  have physical := ConstructedGoldSourceDescriptor.physical_dimensions (entry bundle 1)
    (ClassicalGoldRoleBundle.entry_good bundle 1)
  have configured := ClassicalGoldRoleBundle.stage_geometry bundle .helper
  calc
    _ = (ConstructedGoldRectangularSource.descriptor (NativeGoldRoleConstruction.ofCalibrated bundle) .helper radius).front +
        (ConstructedGoldRectangularSource.descriptor (NativeGoldRoleConstruction.ofCalibrated bundle) .helper radius).suffix :=
      congrArg (fun dimensions : ℕ × ℕ × ℕ => dimensions.1 + dimensions.2.1) retained
    _ = (parameters bundle .helper).numVariables.val := physical
    _ = 21 := configured.1.trans (by decide +kernel)

theorem fits (bundle : Bundle) (sourceRadius helperRadius : ℕ) :
    2+((source bundle sourceRadius).front+(source bundle sourceRadius).suffix) ≤
      (helper bundle helperRadius).front+(helper bundle helperRadius).suffix := by
  have geometry := ConstructedGoldBlindSourceParameters.source_geometry bundle sourceRadius
  rw [geometry.1,geometry.2.1,helper_dimensions]

variable {count jobs : ℕ}

/-- Three test coordinates and one original-source padding lane compile to
four source lanes; helper code symbols retain their independent width four. -/
def geometry (bundle : Bundle) (sourceRadius helperRadius : ℕ) :
    PaddedMixedWidthLookupOpeningFamily.Geometry 2
      ((source bundle sourceRadius).front+(source bundle sourceRadius).suffix) count jobs :=
  RectangularSourceGeometry.geometry (e := 3) (padding := 1) (helperPadding := 0)
    (source bundle sourceRadius) (helper bundle helperRadius) (fits bundle sourceRadius helperRadius)
    (queries bundle) (helperQueries bundle)

def tag (bundle : Bundle) (sourceRadius helperRadius : ℕ) : Root count jobs → Configuration :=
  RectangularSourceGeometry.tag (source bundle sourceRadius).tag (helper bundle helperRadius).tag

def symbolWidth : Root count jobs → ℕ := RectangularSourceGeometry.symbolWidth 4 4

def domain (bundle : Bundle) (sourceRadius helperRadius : ℕ) :
    (root : Root count jobs) → Fin (2^heights (tag bundle sourceRadius helperRadius root)) ↪ NativeFields.Goldilocks :=
  RectangularSourceGeometry.domain (F := NativeFields.Goldilocks) (H := heights)
    (count := count) (repetitions := jobs) (e := 3) (padding := 1) (helperPadding := 0) (symbols := 4)
    (source bundle sourceRadius) (helper bundle helperRadius)

theorem capacity (bundle : Bundle) (sourceRadius helperRadius : ℕ) :
    ∀ root : Root count jobs, 2^(geometry (count := count) (jobs := jobs) bundle sourceRadius helperRadius).suffix root ≤
      (geometry (count := count) (jobs := jobs) bundle sourceRadius helperRadius).m root * symbolWidth root :=
  RectangularSourceGeometry.capacity (e := 3) (padding := 1) (helperPadding := 0)
    (source bundle sourceRadius) (helper bundle helperRadius) (fits bundle sourceRadius helperRadius)
    (queries bundle) (helperQueries bundle)

def radius (sourceRadius helperRadius : ℕ) : Root count jobs → ℕ :=
  RectangularSourceGeometry.radius sourceRadius helperRadius

theorem source_symbols (sourceIndex : Fin count) :
    symbolWidth (jobs := jobs) (.inl sourceIndex) = 4 := rfl

/-- The original comparison source decoder is the retained native descriptor,
without a metadata-identity premise or a decoded source-value certificate. -/
theorem source_parameters (bundle : Bundle) (sourceRadius helperRadius : ℕ) (sourceIndex : Fin count) :
    RectangularLookupSourceInterpretation.squareParameters (d := 3) (padding := 1)
      (g := geometry bundle sourceRadius helperRadius) (tag := tag bundle sourceRadius helperRadius)
      (symbolWidth := symbolWidth) (domain bundle sourceRadius helperRadius)
      (capacity bundle sourceRadius helperRadius) (radius sourceRadius helperRadius)
      (source_symbols (jobs := jobs)) sourceIndex = source bundle sourceRadius := rfl

/-- No physical padding is introduced by these admitted native source/helper
layouts; source row dimension nineteen and helper dimension twenty-one match. -/
theorem padding_zero (bundle : Bundle) (sourceRadius helperRadius : ℕ) (root : Root count jobs) :
    (geometry (count := count) (jobs := jobs) bundle sourceRadius helperRadius).extra root = 0 := by
  cases root with
  | inl sourceIndex => rfl
  | inr job =>
    change (helper bundle helperRadius).front + (helper bundle helperRadius).suffix -
      (2+((source bundle sourceRadius).front+(source bundle sourceRadius).suffix)) = 0
    have geometry := ConstructedGoldBlindSourceParameters.source_geometry bundle sourceRadius
    rw [helper_dimensions,geometry.1,geometry.2.1]

theorem helper_widths (job : Fin jobs) :
    PaddedMixedWidthLookupOpeningFamily.packedWidth (count := count) 4 3 (.inr job) = 3 ∧
      symbolWidth (count := count) (.inr job) = 4 := ⟨rfl,rfl⟩

theorem query_counts (bundle : Bundle) (sourceRadius helperRadius : ℕ) (sourceIndex : Fin count) (job : Fin jobs) :
    544 ≤ (geometry (count := count) (jobs := jobs) bundle sourceRadius helperRadius).queries (.inl sourceIndex) ∧
      544 ≤ (geometry (count := count) (jobs := jobs) bundle sourceRadius helperRadius).queries (.inr job) :=
  ⟨(ConstructedGoldBlindSourceParameters.source_geometry bundle sourceRadius).2.2.2.2,
    (ClassicalGoldRoleBundle.stage_geometry bundle .helper).2.2.2⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldBlindLookupGeometry
