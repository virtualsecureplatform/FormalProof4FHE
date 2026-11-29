module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedZeroReturned
public import FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEqualityMeaning
@[expose] public section

/-! The public EQ factor of an actual initialized successful packed verifier.
Original matrix payload validity follows from actual completed requests and
constructors; point/mixing functions are getters into the original stored
raw lists. No independent public-factor or query certificate is an input. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor
open NativeGoldPackedZeroVerifier
open NativeGoldPackedZeroDimensions
open NativeGoldPackedZeroProgress
open NativeGoldPackedZeroReturned (Contract)
open NativeGoldPackedZeroWire (Statement Proof)
open NativeGoldCoefficientsQuery (Pair)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeTranscript (Transcript)
open NativeGoldPackedMeaning (pairValue)
open InputIndexedOracle (World)

private theorem draw_count (world : World) (machine : Machine)
    (valid : NativeGoldPackedZeroFieldInvariant.AllDraws world machine) (draw : Draw) (member : draw ∈ machine.draws) :
    (draw.coefficients.values.map NativePrimeRequest.goldWord).length = draw.request.count.val := by
  have complete := valid draw member
  have count := complete.1.1
  rw [complete.2.1,zero_add] at count
  simpa only [List.length_map] using count

private theorem contract_query_valid {statement : Statement} {proof : Proof} (geometry : Geometry statement proof)
    (machine : Machine) (first : Pair) (output : List Subclaim) (contract : Contract geometry machine first output)
    (world : World) (draws : NativeGoldPackedZeroFieldInvariant.AllDraws world machine) :
    ∀ pair ∈ first::machine.state.tail,
      NativeGoldMatrix.validate pair.zero geometry.first.width.val = true ∧
        NativeGoldMatrix.validate pair.one geometry.first.width.val = true := by
  obtain ⟨draw,original,initialExpected,member,_,requested,_,firstAt,paired,_,chain⟩ := contract.progress.origin
  have count := draw_count world machine draws draw member
  have points : ((draw.coefficients.values.map NativePrimeRequest.goldWord).drop
      (geometry.first.width.val*geometry.first.width.val)).length = geometry.first.width.val := by
    rw [List.length_drop,count,requested]
    omega
  have firstValid := challenge_valid _ original paired
  rw [points] at firstValid
  have same := Option.some.inj (firstAt.symm.trans contract.firstAt)
  intro pair present
  rcases List.mem_cons.mp present with isFirst | later
  · subst pair
    rw [←same]
    exact firstValid
  · have pairs : machine.state.tail = machine.rounds.map CompletedRound.pair := contract.progress.tail
    rw [pairs] at later
    obtain ⟨entry,entryAt,entryPair⟩ := List.mem_map.mp later
    obtain ⟨index,indexAt⟩ := List.mem_iff_get.mp entryAt
    have found : machine.rounds[index.val]? = some entry := by
      rw [List.getElem?_eq_getElem index.isLt]
      exact congrArg some (by simpa only [List.get_eq_getElem] using indexAt)
    have round := chain_at proof geometry.first.width.val 0 initialExpected _ _ chain index.val entry found
    have values := draw_count world machine draws entry.draw (contract.progress.draws entry entryAt)
    have size : entry.challenges.length = geometry.first.width.val := by
      rw [round.values,values,round.count]
    have valid := challenge_valid entry.challenges entry.pair round.pair
    rw [size] at valid
    rw [←entryPair]
    exact valid

theorem query_valid (transcript : Transcript) (statement : Statement) (proof : Proof) (fuel : ℕ) (world : World)
    (output : List Subclaim)
    (finished : (execute statement proof fuel (initial transcript statement proof) world).1.control = .finished output) :
    ∃ (geometry : Geometry statement proof) (first : Pair),
      Contract geometry (execute statement proof fuel (initial transcript statement proof) world).1 first output ∧
      ∀ pair ∈ first::(execute statement proof fuel (initial transcript statement proof) world).1.state.tail,
        NativeGoldMatrix.validate pair.zero geometry.first.width.val = true ∧
          NativeGoldMatrix.validate pair.one geometry.first.width.val = true := by
  obtain ⟨_,_,_,geometry,first,contract⟩ := NativeGoldPackedZeroReturned.returned transcript statement proof fuel world output finished
  exact ⟨geometry,first,contract,contract_query_valid geometry _ first output contract world
    (NativeGoldPackedZeroFieldInvariant.initialized world transcript statement proof fuel).1⟩

def coordinates {A : Type} (count : ℕ) (values : List A) (size : values.length = count) : Fin count → A :=
  fun index => values[index.val]'(by rw [size]; exact index.isLt)

theorem coordinates_rebuild {A : Type} (count : ℕ) (values : List A) (size : values.length = count) :
    List.ofFn (coordinates count values size) = values := by
  apply List.ext_getElem (by simp only [List.length_ofFn,size])
  intro index inside other
  simp only [List.getElem_ofFn,coordinates]

def pointWords (width vars : ℕ) (points : List (List GoldWord)) (count : points.length = width)
    (widths : ∀ point ∈ points, point.length = vars) : Fin width → Fin vars → GoldWord :=
  fun index => coordinates vars (coordinates width points count index)
    (widths _ (List.getElem_mem (by rw [count]; exact index.isLt)))

theorem pointWords_rebuild (width vars : ℕ) (points : List (List GoldWord)) (count : points.length = width)
    (widths : ∀ point ∈ points, point.length = vars) :
    List.ofFn (fun index => List.ofFn (pointWords width vars points count widths index)) = points := by
  calc _ = List.ofFn (coordinates width points count) := by
         apply congrArg List.ofFn
         funext index
         exact coordinates_rebuild vars _ _
       _ = points := coordinates_rebuild width points count

def mixingWords (width : ℕ) (values : List GoldWord) (size : values.length = width*width) :
    Fin width → Fin width → GoldWord :=
  fun row column => coordinates (width*width) values size (finProdFinEquiv (row,column))

theorem mixingWords_rebuild (width : ℕ) (values : List GoldWord) (size : values.length = width*width) :
    (List.ofFn (fun row => List.ofFn (mixingWords width values size row))).flatten = values := by
  rw [NativeGoldPackedMeaning.flatten_ofFn]
  have same : (fun address : Fin (width*width) =>
      mixingWords width values size (finProdFinEquiv.symm address).1 (finProdFinEquiv.symm address).2) =
      coordinates (width*width) values size := by
    funext address
    simp only [mixingWords,Prod.mk.eta,Equiv.apply_symm_apply]
  rw [same]
  exact coordinates_rebuild (width*width) values size

/-- Every returned public factor is the fold of the native mixed EQ table
from its original instance's stored points and the actual joint mixing
draw. The existential contract and all dimensions are derived by this run. -/
theorem public_factors (transcript : Transcript) (statement : Statement) (proof : Proof) (fuel : ℕ) (world : World)
    (output : List Subclaim)
    (finished : (execute statement proof fuel (initial transcript statement proof) world).1.control = .finished output) :
    let machine := (execute statement proof fuel (initial transcript statement proof) world).1
    ∃ (geometry : Geometry statement proof) (first : Pair) (contract : Contract geometry machine first output),
      ∀ claim ∈ output, ∃ entry,
        entry ∈ ((statement.val.zip machine.state.equalities).zip machine.state.expected) ∧ claim.expected = entry.2 ∧
        ∃ (pointCount : entry.1.2.length = geometry.first.width.val)
          (pointWidths : ∀ point ∈ entry.1.2, point.length = machine.state.tail.length),
          claim.equality.map goldValue = List.ofFn
            (FlatMatrixFold.foldAll (machine.state.tail.map (pairValue geometry.first.width.val))
              (PackedPublicEquality.nativeMixedTable
                (fun index => NativeGoldPackedPublicEqualityMeaning.pointValues geometry.first.width.val machine.state.tail
                  (pointWords geometry.first.width.val machine.state.tail.length entry.1.2 pointCount pointWidths index))
                (fun lane index => goldValue
                  (mixingWords geometry.first.width.val machine.state.mixing contract.progress.mixing lane index)))) := by
  obtain ⟨geometry,first,contract,valid⟩ := query_valid transcript statement proof fuel world output finished
  refine ⟨geometry,first,contract,?_⟩
  intro claim member
  obtain ⟨entry,present,_,expectedAt,equalityAt⟩ := related_right contract.ordered claim member
  have original := zip_members entry.1 _ _ (zip_members entry _ _ present).1
  have common := geometry.common entry.1.1 original.1
  have points := contract.progress.equalities.widths entry.1.2 original.2
  have tailLength : (execute statement proof fuel (initial transcript statement proof) world).1.state.tail.length =
      geometry.first.numVariables.val-1 := by
    have pairs : (execute statement proof fuel (initial transcript statement proof) world).1.state.tail =
        (execute statement proof fuel (initial transcript statement proof) world).1.rounds.map CompletedRound.pair := contract.progress.tail
    have rounds : (execute statement proof fuel (initial transcript statement proof) world).1.state.round =
        (execute statement proof fuel (initial transcript statement proof) world).1.rounds.length := contract.progress.round
    rw [pairs,List.length_map,←rounds,contract.complete]
  have pointWidths : ∀ point ∈ entry.1.2, point.length =
      (execute statement proof fuel (initial transcript statement proof) world).1.state.tail.length := by
    intro point member
    exact (points.2 point member).trans tailLength.symm
  refine ⟨entry,present,expectedAt,points.1,pointWidths,?_⟩
  have meaning := NativeGoldPackedPublicEqualityMeaning.native_fold_value geometry.first.width.val
    (execute statement proof fuel (initial transcript statement proof) world).1.state.tail
    (fun pair member => valid pair (List.mem_cons_of_mem first member))
    (pointWords geometry.first.width.val _ entry.1.2 points.1 pointWidths)
    (mixingWords geometry.first.width.val _ contract.progress.mixing)
  rw [pointWords_rebuild,mixingWords_rebuild] at meaning
  rw [congrArg (fun n : NativeUsizeMessage.Usize => n.val) common.2] at equalityAt
  rw [equalityAt] at meaning
  exact Option.some.inj meaning

end FormalProof4FHE.HasteBoots.NativeGoldPackedZeroPublicFactor
