module
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorArithmeticMiss
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeGoldAccumulatorDuplicate
open NativeGoldAccumulatorArithmeticMiss (Flat)
open ConstructedGoldPbsBlindSplit (Tables WrongDuplicate poly)
open NativeFields (Goldilocks)
open NativeGoldTailSource (fold step)
open NativeGoldCoefficientsQuery (Pair)
noncomputable section

/-- Duplicate the specified ciphertext half over both halves of the physical table. -/
def duplicate (source : Flat) (half : Bool) : Flat :=
  fun cell => source (cell % 2^18 + (if half then 2^18 else 0))

def residual (s : Tables) (half : Bool) : Flat := s.radix half - duplicate s.difference half

theorem nonzero (s : Tables) (wrong : WrongDuplicate s) :
    ∃ half cell, cell < 2^19 ∧ residual s half cell ≠ 0 := by
  obtain ⟨row,half,copy,different⟩ := wrong
  by_contra! zero
  apply different
  funext index
  let pos (h : Bool) := (row.val + 1024*(if h then 1 else 0))*1024+index.val
  have r : row.val < 728 := row.isLt
  have k : index.val < 1024 := index.isLt
  have small : pos copy / 4 < 2^19 := by dsimp [pos]; split <;> omega
  let lane : Fin 4 := ⟨pos copy % 4,Nat.mod_lt _ (by decide)⟩
  have eq := congrFun (zero half (pos copy/4) small) lane
  change s.radix half (pos copy/4) lane - s.difference ((pos copy/4)%2^18 + (if half then 2^18 else 0)) lane = 0 at eq
  have cell : (pos copy/4)%2^18 + (if half then 2^18 else 0) = pos half/4 := by
    cases half <;> cases copy <;> dsimp [pos] <;> omega
  rw [cell] at eq
  change s.radix half (pos copy/4) lane = s.difference (pos half/4) ⟨pos half%4,Nat.mod_lt _ (by decide)⟩
  have same : lane = ⟨pos half%4,Nat.mod_lt _ (by decide)⟩ := by
    apply Fin.ext
    cases half <;> cases copy <;> dsimp [lane,pos] <;> omega
  exact (sub_eq_zero.mp eq).trans (congrArg _ same)

/-- Folding a block of low bits reads just that block, for arbitrary matrix pairs. -/
theorem fold_block (width : ℕ) (pairs : List Pair) (s t : ℕ → Fin width → Goldilocks) (a b : ℕ)
    (equal : ∀ j < 2^pairs.length, s (2^pairs.length*a+j) = t (2^pairs.length*b+j)) :
    fold width pairs s a = fold width pairs t b := by
  induction pairs generalizing s t with
  | nil => simpa [fold] using equal 0 (by decide)
  | cons pair rest ih =>
    apply ih
    intro j bound
    have size : 2^(pair::rest).length = 2^rest.length*2 := by simp [pow_succ]
    rw [size] at equal
    have l := equal (2*j) (by omega)
    have r := equal (2*j+1) (by omega)
    have address (x v : ℕ) : 2*(2^rest.length*x+j)+v = 2^rest.length*2*x+(2*j+v) := by ring
    have left (x : ℕ) : 2*(2^rest.length*x+j) = 2^rest.length*2*x+2*j := by ring
    unfold step
    rw [address a 1,address b 1,left a,left b,l,r]

/-- Both folded copies read the chosen difference half after the first 18 draws. -/
theorem duplicate_fold (pairs : List Pair) (size : pairs.length = 18) (s : Flat) (half : Bool) (copy : ℕ) :
    fold 4 pairs (duplicate s half) copy = fold 4 pairs s (if half then 1 else 0) := by
  apply fold_block
  intro j bound
  rw [size] at bound ⊢
  unfold duplicate
  rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt bound]
  cases half <;> simp [Nat.add_comm]

/-- After selecting a half, adding the two final challenge matrices gives the
same fold as evaluating the original challenge on the duplicated table. -/
theorem selector_fold (front : List Pair) (size : front.length = 18) (last selected : Pair)
    (s : Flat) (half : Bool)
    (chosen : NativeGoldPackedMeaning.pairValue 4 selected half =
      NativeGoldPackedMeaning.pairValue 4 last false + NativeGoldPackedMeaning.pairValue 4 last true)
    (other : NativeGoldPackedMeaning.pairValue 4 selected (!half) = 0) :
    fold 4 (front++[last]) (duplicate s half) 0 = fold 4 (front++[selected]) s 0 := by
  simp only [NativeGoldTailSource.fold_append,fold,step,Nat.mul_zero,Nat.zero_add]
  rw [duplicate_fold front size s half 0,duplicate_fold front size s half 1]
  cases half <;> simp_all [Matrix.add_mulVec]


theorem matrixAdd_value (left right sum : NativeGoldMatrix.Matrix)
    (vl : NativeGoldMatrix.validate left 4 = true) (vr : NativeGoldMatrix.validate right 4 = true)
    (added : NativeGoldAccumulatorQueries.matrixAdd left right = some sum) :
    NativeGoldMatrixWeights.value 4 sum = NativeGoldMatrixWeights.value 4 left + NativeGoldMatrixWeights.value 4 right := by
  have original := (NativeGoldMatrix.checked_iff _ _ _).mp added
  rw [original.2.2.2]
  funext row col
  have address := NativeGoldMatrixMeaning.address_bound 4 row col
  have l : row.val*4+col.val < left.values.length := by rw [((NativeGoldMatrix.validate_iff _ _).mp vl).2.2.2]; exact address
  have r : row.val*4+col.val < right.values.length := by rw [((NativeGoldMatrix.validate_iff _ _).mp vr).2.2.2]; exact address
  have z : row.val*4+col.val < (left.values.zip right.values).length := by simp [l,r]
  simp only [NativeGoldMatrixWeights.value,Matrix.add_apply,List.getElem?_map,List.getElem?_eq_getElem z,
    Option.map_some,Option.getD_some,List.getElem_zip,List.getElem?_eq_getElem l,List.getElem?_eq_getElem r,NativeGoldArithmetic.add_value]


/-- The native half-query constructor selects the indicated difference half
with the sum of the final matrices, exactly matching the duplicated table. -/
theorem halfQuery_fold (front : List Pair) (size : front.length = 18) (last : Pair)
    (width : NativeUsizeMessage.Usize) (four : width.val = 4) (half : Bool) (query : List Pair)
    (built : NativeGoldAccumulatorQueries.halfQuery width (front++[last]) half = some query)
    (vl : NativeGoldMatrix.validate last.zero 4 = true) (vr : NativeGoldMatrix.validate last.one 4 = true)
    (s : Flat) : fold 4 query s 0 = fold 4 (front++[last]) (duplicate s half) 0 := by
  unfold NativeGoldAccumulatorQueries.halfQuery at built
  simp only [List.getLast?_append_cons,List.getLast?_singleton,Option.bind_some,four] at built
  obtain ⟨sum,added,rest⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨pair,selected,replaced⟩ := Option.bind_eq_some_iff.mp rest
  have sumAt := matrixAdd_value _ _ sum vl vr added
  have zeros : NativeGoldAccumulatorQueries.zero 4 = some ⟨4,List.replicate 16 0⟩ := by decide +kernel
  have zeroAt : NativeGoldMatrixWeights.value 4 ⟨4,List.replicate 16 0⟩ = 0 := by
    funext r c
    have small : r.val*4+c.val < 16 := NativeGoldMatrixMeaning.address_bound 4 r c
    change NativeFieldRepresentation.goldValue ((List.replicate 16 (0 : NativeFieldRepresentation.GoldWord))[r.val*4+c.val]?.getD 0) = 0
    rw [List.getElem?_replicate,ite_eq_left small]
    rfl
  unfold NativeGoldAccumulatorQueries.selector at selected
  rw [zeros,Option.map_some] at selected
  unfold NativeGoldAccumulatorQueries.replace at replaced
  simp at replaced
  subst query
  apply Eq.symm
  apply selector_fold front size
  · cases Option.some.inj selected
    cases half <;> exact sumAt
  · cases Option.some.inj selected
    cases half <;> exact zeroAt


/-- Equality of the true opening values for the radix base query and the
difference half query forces the native compression of their residual to vanish. -/
theorem folded_zero (source : Tables) (front : List Pair) (size : front.length = 18) (last : Pair)
    (width : NativeUsizeMessage.Usize) (four : width.val = 4) (half : Bool) (query : List Pair)
    (built : NativeGoldAccumulatorQueries.halfQuery width (front++[last]) half = some query)
    (vl : NativeGoldMatrix.validate last.zero 4 = true) (vr : NativeGoldMatrix.validate last.one 4 = true)
    (equal : fold 4 (front++[last]) (source.radix half) 0 = fold 4 query source.difference 0) :
    fold 4 (front++[last]) (residual source half) 0 = 0 := by
  rw [residual,NativeGoldNttCompressionRounds.fold_sub]
  exact sub_eq_zero.mpr (equal.trans (halfQuery_fold front size last width four half query built vl vr source.difference))


end
end FormalProof4FHE.HasteBoots.NativeGoldAccumulatorDuplicate
