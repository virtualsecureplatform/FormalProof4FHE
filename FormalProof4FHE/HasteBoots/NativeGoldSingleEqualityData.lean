module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityHistory
public import FormalProof4FHE.HasteBoots.NativeGoldSingleFirstMeaning
@[expose] public section

/-! Original raw equality-point coordinates come from the actual equality
draw in contiguous row order. The flattening and getter identities retain
every word, including repeated samples and all zero-dimensional rows. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroVerifier (Draw Subclaim equalityPoints)
open NativeGoldSingleZeroVerifier (execute initial)
open NativeGoldPackedZeroPublicFactor (pointWords)
open NativeGoldSingleRoundMeaning (wordVector)
open NativeFieldRepresentation (GoldWord)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)

def address {width vars : ℕ} (point : Fin width) (coordinate : Fin vars) : Fin (width*vars) :=
  ⟨point.val*vars+coordinate.val,by have := point.isLt; have := coordinate.isLt; nlinarith⟩

theorem address_eq {width vars : ℕ} (point : Fin width) (coordinate : Fin vars) :
    address point coordinate = finProdFinEquiv (point,coordinate) := by
  apply Fin.ext
  change point.val*vars+coordinate.val = coordinate.val+vars*point.val
  ac_rfl

theorem point_getter (width vars : ℕ) (values : List GoldWord) (size : values.length = width*vars)
    (count : (equalityPoints width vars values).length = width)
    (widths : ∀ point ∈ equalityPoints width vars values, point.length = vars)
    (point : Fin width) (coordinate : Fin vars) :
    pointWords width vars (equalityPoints width vars values) count widths point coordinate =
      wordVector (width*vars) values size (address point coordinate) := by
  by_cases zero : vars = 0
  · subst vars
    exact Fin.elim0 coordinate
  · simp only [pointWords,NativeGoldPackedZeroPublicFactor.coordinates,equalityPoints,zero,ite_false,
      List.getElem_map,List.getElem_range,List.getElem_take,List.getElem_drop,wordVector,address]

theorem points_flatten (width vars : ℕ) (values : List GoldWord) (size : values.length = width*vars) :
    (equalityPoints width vars values).flatten = values := by
  have dimensions := NativeGoldPackedZeroDimensions.equalityPoints_dimensions width vars values size
  have rebuild := NativeGoldPackedZeroPublicFactor.pointWords_rebuild width vars (equalityPoints width vars values) dimensions.1 dimensions.2
  calc
    _ = (List.ofFn (fun point => List.ofFn (pointWords width vars (equalityPoints width vars values) dimensions.1 dimensions.2 point))).flatten :=
      (congrArg List.flatten rebuild).symm
    _ = List.ofFn (wordVector (width*vars) values size) := by
      rw [NativeGoldPackedMeaning.flatten_ofFn]
      apply congrArg List.ofFn
      funext index
      rw [point_getter width vars values size dimensions.1 dimensions.2]
      congr 1
      exact (address_eq _ _).trans (finProdFinEquiv.apply_symm_apply index)
    _ = values := NativeGoldSingleRoundMeaning.wordVector_rebuild _ _ _

structure Facts (world : World) (parent : Transcript) (shape : Shape) (machine : NativeGoldPackedZeroVerifier.Machine)
    (draw : Draw) (points : List (List GoldWord)) : Prop where
  member : draw ∈ machine.draws
  header : NativeGoldSingleEqualityHistory.Header parent shape draw.request
  completed : NativeGoldPackedZeroFieldInvariant.DrawValid world draw
  stored : machine.state.equalities = [points]
  drawn : points = equalityPoints shape.width.val (shape.numVariables.val-1) (draw.coefficients.values.map NativePrimeRequest.goldWord)
  sampleSize : draw.coefficients.values.length = shape.width.val*(shape.numVariables.val-1)
  count : points.length = shape.width.val
  widths : ∀ point ∈ points, point.length = shape.numVariables.val-1
  flatten : points.flatten = draw.coefficients.values.map NativePrimeRequest.goldWord
  canonical : ∀ value ∈ draw.coefficients.values, (NativePrimeRequest.goldWord value).val = value ∧
    (NativePrimeRequest.goldWord value).val < NativeFields.goldilocksModulus

theorem initialized (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World) (output : List Subclaim)
    (finished : (execute shape proof fuel (initial parent shape proof) world).1.inner.control = .finished output) :
    ∃ draw points, Facts world parent shape (execute shape proof fuel (initial parent shape proof) world).1.inner draw points := by
  obtain ⟨draw,member,header,_,stored⟩ := NativeGoldSingleEqualityHistory.initialized parent shape proof fuel world output finished
  have complete := NativeGoldSingleZeroFieldInvariant.completed_draw world parent shape proof fuel draw member
  have size : (draw.coefficients.values.map NativePrimeRequest.goldWord).length = shape.width.val*(shape.numVariables.val-1) :=
    complete.2.1.trans header.2.2.2
  have dimensions := NativeGoldPackedZeroDimensions.equalityPoints_dimensions _ _ _ size
  refine ⟨draw,_,member,header,complete.1,stored,rfl,?_,dimensions.1,dimensions.2,points_flatten _ _ _ size,complete.2.2⟩
  simpa only [List.length_map] using size

theorem original_coordinate (world : World) (parent : Transcript) (shape : Shape) (machine : NativeGoldPackedZeroVerifier.Machine)
    (draw : Draw) (points : List (List GoldWord)) (facts : Facts world parent shape machine draw points)
    (point : Fin shape.width.val) (coordinate : Fin (shape.numVariables.val-1)) :
    pointWords shape.width.val (shape.numVariables.val-1) points facts.count facts.widths point coordinate =
      NativePrimeRequest.goldWord (draw.coefficients.values[(address point coordinate).val]'(by
        rw [facts.sampleSize]; exact (address point coordinate).isLt)) := by
  have values := facts.drawn
  subst points
  have size : (draw.coefficients.values.map NativePrimeRequest.goldWord).length = shape.width.val*(shape.numVariables.val-1) := by
    simpa only [List.length_map] using facts.sampleSize
  rw [point_getter _ _ _ size facts.count facts.widths point coordinate]
  simp only [wordVector,List.getElem_map]

end FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData
