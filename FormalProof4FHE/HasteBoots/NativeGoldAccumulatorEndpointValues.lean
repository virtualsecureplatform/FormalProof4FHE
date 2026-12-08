module
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorRowQuery
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorEndpointValues
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks)
open NativeGoldMatrix (Matrix)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldTailSource (fold step)
open NativeGoldAccumulatorArithmeticMiss (Flat)
open scoped Matrix
noncomputable section

def lanes (width : ℕ) (words : List GoldWord) (i : Fin width) : Goldilocks :=
  goldValue (words[i.val]?.getD 0)

theorem lanes_of_map {width : ℕ} (words : List GoldWord) (f : Fin width → Goldilocks)
    (agree : words.map goldValue = List.ofFn f) : lanes width words = f := by
  funext i
  have h := congrArg (fun xs : List Goldilocks => xs[i.val]?) agree
  rw [List.getElem?_map,List.getElem?_ofFn,dite_eq_left i.isLt] at h
  obtain ⟨v,atIndex,same⟩ := Option.map_eq_some_iff.mp h
  simpa only [lanes,atIndex,Option.getD_some] using same

theorem accumulate (width : ℕ) (m : Matrix) (xs init out : List GoldWord)
    (ok : NativeGoldMatrixAccumulate.apply width m xs init = some out) :
    lanes width out = lanes width init + NativeGoldMatrixWeights.value width m *ᵥ lanes width xs := by
  unfold NativeGoldMatrixAccumulate.apply at ok
  split at ok
  · rename_i sizes
    split at ok
    · rename_i valid
      cases Option.some.inj ok
      apply lanes_of_map
      have eq := NativeGoldMatrixAccumulate.payload_value width m valid
        (fun i : Fin width => xs[i.val]?.getD 0) (fun i : Fin width => init[i.val]?.getD 0)
      rw [NativeGoldPackedFold.ofFn_words _ _ sizes.1,NativeGoldPackedFold.ofFn_words _ _ sizes.2,
        ←NativeGoldMatrixWeights.value_checked width m valid] at eq
      exact eq
    · contradiction
  · contradiction

theorem zero_lanes (width : ℕ) : lanes width (List.replicate width 0) = 0 := by
  funext i
  unfold lanes
  rw [List.getElem?_replicate,ite_eq_left i.isLt]
  rfl

/-- The native endpoint calculation applies the row weight separately to
each half before applying the two final challenge matrices. -/
theorem mix (base : List Pair) (last : Pair) (atLast : base.getLast? = some last)
    (left right out : List GoldWord) (weight : Matrix) (width : weight.width = 4)
    (mixed : NativeGoldAccumulatorChecks.mixHalves base [left,right] weight = some out) :
    lanes 4 out = NativeGoldPackedMeaning.pairValue 4 last false *ᵥ
        (NativeGoldMatrixWeights.value 4 weight *ᵥ lanes 4 left) +
      NativeGoldPackedMeaning.pairValue 4 last true *ᵥ
        (NativeGoldMatrixWeights.value 4 weight *ᵥ lanes 4 right) := by
  unfold NativeGoldAccumulatorChecks.mixHalves at mixed
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.bind_some,atLast,width] at mixed
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp mixed
  obtain ⟨b,hb,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨v,hv,hw⟩ := Option.bind_eq_some_iff.mp rest
  rw [accumulate _ _ _ _ _ hw,accumulate _ _ _ _ _ hv,accumulate _ _ _ _ _ ha,accumulate _ _ _ _ _ hb,
    zero_lanes,zero_add,zero_add,zero_add]
  rfl

def halfWords (endpoint : NativeLookupRequestWire.Row) (half : ℕ) : List GoldWord :=
  (endpoint.val.drop (half*1024)).take 1024

def halfTable (endpoint : NativeLookupRequestWire.Row) (half : ℕ) : Flat :=
  fun cell lane => goldValue ((halfWords endpoint half)[cell*4+lane.val]?.getD 0)

/-- Reading the 2048 public endpoint words yields exactly two evaluated
1024-word halves, in ciphertext order. -/
theorem coefficients (shape : NativeGoldAccumulatorWire.Shape) (width : NativeUsizeMessage.Usize)
    (four : width.val = 4) (c : NativeGoldAccumulatorWire.coefficientVariables shape width = some 8)
    (n : shape.polynomialSize.val = 1024) (base : List Pair) (endpoint : NativeLookupRequestWire.Row)
    (length : endpoint.val.length = 2048) (rows : List (List GoldWord))
    (computed : NativeGoldAccumulatorChecks.coefficientValues shape width base endpoint = some rows) :
    ∃ l r, rows = [l,r] ∧ lanes 4 l = fold 4 (base.take 8) (halfTable endpoint 0) 0 ∧
      lanes 4 r = fold 4 (base.take 8) (halfTable endpoint 1) 0 := by
  unfold NativeGoldAccumulatorChecks.coefficientValues at computed
  rw [c,Option.bind_some,n,length,four] at computed
  change List.mapM (fun half => NativeGoldPackedFold.evaluate ⟨8,4,halfWords endpoint half⟩ (base.take 8)) [0,1] = some rows at computed
  simp only [List.mapM_cons,List.mapM_nil,pure,Option.bind_eq_bind] at computed
  obtain ⟨l,hl,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨tail,ht,same⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨r,hr,eq⟩ := Option.bind_eq_some_iff.mp ht
  cases Option.some.inj eq
  cases Option.some.inj same
  exact ⟨l,r,rfl,lanes_of_map _ _ (NativeGoldTailSource.evaluation _ _ _ hl),
    lanes_of_map _ _ (NativeGoldTailSource.evaluation _ _ _ hr)⟩

def endpointFold (endpoint : NativeLookupRequestWire.Row) (base : List Pair) (last : Pair) : Fin 4 → Goldilocks :=
  step 4 last (fun half => fold 4 (base.take 8) (halfTable endpoint half) 0) 0

/-- Both unweighted values in the verifier's prepared check are the public
endpoint folds, using the same coefficient challenges and final challenge. -/
theorem prepared_endpoints (shape : NativeGoldAccumulatorWire.Shape)
    (initial final : NativeLookupRequestWire.Row) (base : List Pair) (last : Pair)
    (values : NativePrefixCodec.Vector NativeLookupRequestWire.Table) (expected : NativeGoldAccumulatorChecks.Expected)
    (computed : NativeGoldAccumulatorChecks.prepare shape initial final base values = some expected)
    (four : expected.width.val = 4) (n : shape.polynomialSize.val = 1024)
    (initialSize : initial.val.length = 2048) (finalSize : final.val.length = 2048)
    (atLast : base.getLast? = some last) :
    lanes 4 expected.initial = endpointFold initial base last ∧ lanes 4 expected.final = endpointFold final base last := by
  unfold NativeGoldAccumulatorChecks.prepare at computed
  obtain ⟨input,_,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨row,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨init,il,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨fin,fl,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨unit,ident,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨a,ma,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨b,mb,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp rest
  subst expected
  let width : NativeUsizeMessage.Usize := ⟨row.val.length,row.property⟩
  change width.val = 4 at four
  change NativeGoldAccumulatorQueries.identity width.val = some unit at ident
  rw [four] at ident
  have id4 : NativeGoldAccumulatorQueries.identity 4 = some (NativeGoldMatrixWeights.identity 4) := by decide +kernel
  cases Option.some.inj (ident.symm.trans id4)
  have c : NativeGoldAccumulatorWire.coefficientVariables shape width = some 8 := by
    unfold NativeGoldAccumulatorWire.coefficientVariables
    rw [four,n]
    decide +kernel
  have side (endpoint : NativeLookupRequestWire.Row) (size : endpoint.val.length = 2048) (halves : List (List GoldWord))
      (got : NativeGoldAccumulatorChecks.coefficientValues shape width base endpoint = some halves)
      (v : List GoldWord) (checked : NativeGoldAccumulatorChecks.mixHalves base halves (NativeGoldMatrixWeights.identity 4) = some v) :
      lanes 4 v = endpointFold endpoint base last := by
    obtain ⟨l,r,rfl,hl,hr⟩ := coefficients shape width four c n base endpoint size halves got
    rw [mix base last atLast l r v _ rfl checked,NativeGoldMatrixWeights.identity_value,
      Matrix.one_mulVec,Matrix.one_mulVec,hl,hr]
    rfl
  exact ⟨side initial initialSize init il a ma,side final finalSize fin fl b mb⟩

/-- The physical 512-cell row, with its two ciphertext halves adjacent. -/
def rowSlice (source : Flat) (row : ℕ) : Flat :=
  fun cell => source ((1024*(cell/256)+row)*256+cell%256)

def publicSlice (endpoint : NativeLookupRequestWire.Row) : Flat :=
  fun cell => halfTable endpoint (cell/256) (cell%256)

/-- Endpoint linkage is tested on the eight coefficient draws and the final
half draw. The ten row selectors contribute no random challenges to this test. -/
theorem endpoint_residual_zero (source : Flat) (row : ℕ) (endpoint : NativeLookupRequestWire.Row)
    (front middle : List Pair) (last : Pair) (size : front.length = 8)
    (equal : step 4 last (fun half => fold 4 front source (1024*half+row)) 0 =
      endpointFold endpoint (front++middle++[last]) last) :
    fold 4 (front++[last]) (rowSlice source row-publicSlice endpoint) 0 = 0 := by
  have slice (half : ℕ) : fold 4 front (rowSlice source row) half = fold 4 front source (1024*half+row) := by
    apply NativeGoldAccumulatorDuplicate.fold_block
    intro j bound
    rw [size] at bound ⊢
    change rowSlice source row (256*half+j) = source (256*(1024*half+row)+j)
    have div : (256*half+j)/256 = half := by omega
    have rem : (256*half+j)%256 = j := by omega
    rw [rowSlice,div,rem]
    rw [Nat.mul_comm (1024*half+row)]
  have publicRow (half : ℕ) : fold 4 front (publicSlice endpoint) half = fold 4 front (halfTable endpoint half) 0 := by
    apply NativeGoldAccumulatorDuplicate.fold_block
    intro j bound
    rw [size] at bound ⊢
    change publicSlice endpoint (256*half+j) = halfTable endpoint half (256*0+j)
    have div : (256*half+j)/256 = half := by omega
    have rem : (256*half+j)%256 = j := by omega
    rw [publicSlice,div,rem,Nat.mul_zero,Nat.zero_add]
  have take : (front++middle++[last]).take 8 = front := by
    rw [List.append_assoc,←size,List.take_left]
  rw [NativeGoldNttCompressionRounds.fold_sub]
  apply sub_eq_zero.mpr
  simp only [NativeGoldTailSource.fold_append,fold]
  rw [funext slice,funext publicRow]
  simpa only [endpointFold,take] using equal

end
end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorEndpointValues
