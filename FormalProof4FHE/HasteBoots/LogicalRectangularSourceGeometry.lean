module
public import FormalProof4FHE.HasteBoots.RectangularSourceGeometry
@[expose] public section

/-! Retained rectangular lookup geometry for a logical subcube. Original
sources and helpers keep their own physical descriptors and high-zero padding. -/
namespace FormalProof4FHE.HasteBoots.LogicalRectangularSourceGeometry
open PaddedMixedWidthLookupOpeningFamily
noncomputable section
variable {F Cfg : Type} [Field F] {H : Cfg → ℕ}
  {e padding helperPadding symbols c logical count jobs : ℕ}
  (source : RecordedPaddedSource.Parameters F Cfg H (e+padding))
  (helper : RecordedRectangularSource.Parameters F Cfg H (e+helperPadding) symbols)
  (sourceFits : logical ≤ source.front+source.suffix)
  (helperFits : c+logical ≤ helper.front+helper.suffix)

def geometry (sourceQueries helperQueries : ℕ) : Geometry c logical count jobs where
  front := fun root => match root with | .inl _ => source.front | .inr _ => helper.front
  suffix := fun root => match root with | .inl _ => source.suffix | .inr _ => helper.suffix
  m := fun root => match root with | .inl _ => source.degree | .inr _ => helper.degree
  queries := fun root => match root with | .inl _ => sourceQueries | .inr _ => helperQueries
  extra := fun root => match root with
    | .inl _ => source.front+source.suffix-logical
    | .inr _ => helper.front+helper.suffix-(c+logical)
  sourceArity := fun _ => Nat.sub_add_cancel sourceFits
  helperArity := fun _ => Nat.sub_add_cancel helperFits

def tag : Root count jobs → Cfg := RectangularSourceGeometry.tag source.tag helper.tag

def symbolWidth : Root count jobs → ℕ := RectangularSourceGeometry.symbolWidth (e+padding) symbols

def domain : (root : Root count jobs) → Fin (2^H (tag source helper root)) ↪ F :=
  RectangularSourceGeometry.domain (e := e) (padding := padding) (helperPadding := helperPadding) source helper

theorem capacity (sourceQueries helperQueries : ℕ) :
    ∀ root : Root count jobs, 2^(geometry source helper sourceFits helperFits sourceQueries helperQueries).suffix root ≤
      (geometry source helper sourceFits helperFits sourceQueries helperQueries).m root * symbolWidth (e := e) (padding := padding) (symbols := symbols) root
  | .inl _ => source.capacity
  | .inr _ => helper.capacity

def radius (sourceRadius helperRadius : ℕ) : Root count jobs → ℕ :=
  RectangularSourceGeometry.radius sourceRadius helperRadius

theorem source_symbols (index : Fin count) :
    symbolWidth (e := e) (padding := padding) (symbols := symbols) (jobs := jobs) (.inl index) = e+padding := rfl

/-- Logical padding changes the selected subcube, never the original decoder. -/
theorem source_parameters (sourceQueries helperQueries : ℕ) (index : Fin count) :
    RectangularLookupSourceInterpretation.squareParameters (d := e) (padding := padding)
      (g := geometry source helper sourceFits helperFits sourceQueries helperQueries)
      (tag := tag source helper) (symbolWidth := symbolWidth (e := e) (padding := padding) (symbols := symbols))
      (domain source helper) (capacity source helper sourceFits helperFits sourceQueries helperQueries)
      (radius source.radius helper.radius) (source_symbols (jobs := jobs)) index = source := rfl

theorem source_padding (sourceQueries helperQueries : ℕ) (index : Fin count) :
    (geometry (jobs := jobs) source helper sourceFits helperFits sourceQueries helperQueries).extra (.inl index) =
      source.front+source.suffix-logical := rfl

theorem helper_padding (sourceQueries helperQueries : ℕ) (index : Fin jobs) :
    (geometry (count := count) source helper sourceFits helperFits sourceQueries helperQueries).extra (.inr index) =
      helper.front+helper.suffix-(c+logical) := rfl

end
end FormalProof4FHE.HasteBoots.LogicalRectangularSourceGeometry
