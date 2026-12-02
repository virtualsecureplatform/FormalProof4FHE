module
public import FormalProof4FHE.HasteBoots.NativeGoldNttLinkEvents
public import FormalProof4FHE.HasteBoots.NativeGoldVectorEventLaw
@[expose] public section

/-! Round decomposition of a compression miss of the folded NTT link. The
native packed fold of a flat table is linear in the table. A compression miss
of two polynomials whose packed cells fill the cube of the compression query
has a first round after which the two partial folds agree on the remaining
cube although they differed on it before. In such a round every lane
challenge is a root of one nonzero polynomial of degree at most `2*w-1` that
is a function of the partial-fold difference only (the interpolant of the
least nonzero pair of adjacent cells).

Claimed: linearity of `step` and `fold`; the round decomposition (`round`,
`round_difference`); the root polynomial of one round (`polynomial`,
`polynomial_ne_zero`, `polynomial_degree`, `polynomial_roots`); the uniform
bound `((2*w-1)/q)^w` of one round (`polynomial_bound`). Not claimed: any
statement about a verifier run, a transcript or a machine history. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldNttCompressionRounds
open NativeGoldTailSource (fold step fold_append)
open NativeGoldNttLinkEvents (cells CompressionMiss)
open NativeGoldPackedMeaning (pairValue)
open NativeGoldCoefficientsQuery (Pair)
open NativeFields (Goldilocks)
open MeasureTheory ProbabilityTheory OracleSpec OracleComp
open scoped BigOperators Matrix
noncomputable section

theorem step_add (w : ℕ) (pair : Pair) (left right : ℕ → Fin w → Goldilocks) :
    step w pair (left+right) = step w pair left + step w pair right := by
  funext position
  simp only [step,Pi.add_apply,Matrix.mulVec_add]
  abel

theorem step_sub (w : ℕ) (pair : Pair) (left right : ℕ → Fin w → Goldilocks) :
    step w pair (left-right) = step w pair left - step w pair right := by
  funext position
  simp only [step,Pi.sub_apply,Matrix.mulVec_sub]
  abel

theorem step_smul (w : ℕ) (pair : Pair) (scalar : Goldilocks) (table : ℕ → Fin w → Goldilocks) :
    step w pair (scalar • table) = scalar • step w pair table := by
  funext position
  simp only [step,Pi.smul_apply,Matrix.mulVec_smul,smul_add]

theorem fold_add (w : ℕ) (pairs : List Pair) (left right : ℕ → Fin w → Goldilocks) :
    fold w pairs (left+right) = fold w pairs left + fold w pairs right := by
  induction pairs generalizing left right with
  | nil => rfl
  | cons pair rest ih =>
    change fold w rest (step w pair (left+right)) = fold w rest (step w pair left) + fold w rest (step w pair right)
    rw [step_add,ih]

theorem fold_sub (w : ℕ) (pairs : List Pair) (left right : ℕ → Fin w → Goldilocks) :
    fold w pairs (left-right) = fold w pairs left - fold w pairs right := by
  induction pairs generalizing left right with
  | nil => rfl
  | cons pair rest ih =>
    change fold w rest (step w pair (left-right)) = fold w rest (step w pair left) - fold w rest (step w pair right)
    rw [step_sub,ih]

theorem fold_smul (w : ℕ) (pairs : List Pair) (scalar : Goldilocks) (table : ℕ → Fin w → Goldilocks) :
    fold w pairs (scalar • table) = scalar • fold w pairs table := by
  induction pairs generalizing table with
  | nil => rfl
  | cons pair rest ih =>
    change fold w rest (step w pair (scalar • table)) = scalar • fold w rest (step w pair table)
    rw [step_smul,ih]

/-- One more pair of the query is one more native fold step. -/
theorem fold_take_succ (w : ℕ) (pairs : List Pair) (index : ℕ) (pair : Pair) (found : pairs[index]? = some pair)
    (table : ℕ → Fin w → Goldilocks) :
    fold w (pairs.take (index+1)) table = step w pair (fold w (pairs.take index) table) := by
  obtain ⟨inside,located⟩ := List.getElem?_eq_some_iff.mp found
  rw [List.take_succ_eq_append_getElem inside,fold_append,located]
  rfl

/-- A property that holds at zero and fails at `count` is lost at some step. -/
theorem last_step (count : ℕ) (holds : ℕ → Prop) (start : holds 0) (finish : ¬holds count) :
    ∃ index, index < count ∧ holds index ∧ ¬holds (index+1) := by
  classical
  have failing : ∃ index, ¬holds index := ⟨count,finish⟩
  have least := Nat.find_spec failing
  cases found : Nat.find failing with
  | zero =>
    rw [found] at least
    exact False.elim (least start)
  | succ index =>
    rw [found] at least
    have bounded := Nat.find_min' failing finish
    have earlier : ¬¬holds index := Nat.find_min failing (by omega)
    exact ⟨index,by omega,not_not.mp earlier,least⟩

/-- Two polynomials that differ, differ in some packed cell of the cube. -/
theorem cells_differ (L w count : ℕ) (received correct : Fin (2^L) → Goldilocks) (size : 2^count*w = 2^L)
    (different : received ≠ correct) :
    ∃ cell, cell < 2^count ∧ cells L w received cell ≠ cells L w correct cell := by
  obtain ⟨index,differs⟩ := Function.ne_iff.mp different
  have positive : 0 < w := by
    rcases Nat.eq_zero_or_pos w with zero | positive
    · rw [zero,Nat.mul_zero] at size
      exact False.elim ((Nat.pos_of_ne_zero (by positivity : 2^L ≠ 0)).ne size)
    · exact positive
  have split : index.val/w*w+index.val%w = index.val := Nat.div_add_mod' index.val w
  have bound : index.val < 2^count*w := by rw [size]; exact index.isLt
  refine ⟨index.val/w,(Nat.div_lt_iff_lt_mul positive).mpr bound,?_⟩
  intro same
  have lane := congrFun same ⟨index.val%w,Nat.mod_lt _ positive⟩
  have inside : index.val/w*w+index.val%w < 2^L := by rw [split]; exact index.isLt
  simp only [cells,dite_eq_left inside] at lane
  have located : (⟨index.val/w*w+index.val%w,inside⟩ : Fin (2^L)) = index := Fin.ext split
  rw [located] at lane
  exact differs lane

/-- A compression miss on a full cube has a round whose partial folds differ
before it on the remaining cube and agree after it. -/
theorem round (L w : ℕ) (pairs : List Pair) (received correct : Fin (2^L) → Goldilocks)
    (size : 2^pairs.length*w = 2^L) (miss : CompressionMiss L w pairs received correct) :
    ∃ index, index < pairs.length ∧
      (∃ cell, cell < 2^(pairs.length-index) ∧
        fold w (pairs.take index) (cells L w received) cell ≠ fold w (pairs.take index) (cells L w correct) cell) ∧
      ∀ cell, cell < 2^(pairs.length-index-1) →
        fold w (pairs.take (index+1)) (cells L w received) cell = fold w (pairs.take (index+1)) (cells L w correct) cell := by
  obtain ⟨index,bound,before,after⟩ := last_step pairs.length
    (fun index => ∃ cell, cell < 2^(pairs.length-index) ∧
      fold w (pairs.take index) (cells L w received) cell ≠ fold w (pairs.take index) (cells L w correct) cell)
    (cells_differ L w pairs.length received correct size miss.1) (by
      rintro ⟨cell,inside,differs⟩
      rw [Nat.sub_self,pow_zero,Nat.lt_one_iff] at inside
      rw [inside,List.take_length] at differs
      exact differs miss.2)
  refine ⟨index,bound,before,?_⟩
  intro cell inside
  by_contra differs
  exact after ⟨cell,by rw [show pairs.length-(index+1) = pairs.length-index-1 by omega]; exact inside,differs⟩

/-- The round of a compression miss in terms of the folded difference: it is
nonzero on the remaining cube before the round and its next fold step
vanishes on the halved cube. -/
theorem round_difference (L w : ℕ) (pairs : List Pair) (received correct : Fin (2^L) → Goldilocks)
    (size : 2^pairs.length*w = 2^L) (miss : CompressionMiss L w pairs received correct) :
    ∃ index pair, pairs[index]? = some pair ∧
      (∃ cell, cell < 2^(pairs.length-index) ∧
        fold w (pairs.take index) (cells L w received-cells L w correct) cell ≠ 0) ∧
      ∀ cell, cell < 2^(pairs.length-index-1) →
        step w pair (fold w (pairs.take index) (cells L w received-cells L w correct)) cell = 0 := by
  obtain ⟨index,bound,⟨cell,inside,differs⟩,after⟩ := round L w pairs received correct size miss
  refine ⟨index,pairs[index],List.getElem?_eq_getElem bound,⟨cell,inside,?_⟩,?_⟩
  · rw [fold_sub,Pi.sub_apply]
    exact sub_ne_zero.mpr differs
  · intro other small
    rw [← fold_take_succ w pairs index pairs[index] (List.getElem?_eq_getElem bound),fold_sub,Pi.sub_apply]
    exact sub_eq_zero.mpr (after other small)

open Classical in
/-- Interpolant of the least nonzero pair of adjacent cells among the first
`2^(m+1)` cells of a flat table; zero if they all vanish. -/
def polynomial {w : ℕ} (nodes : PackedSumcheckRound.Node w ↪ Goldilocks) (m : ℕ) (table : ℕ → Fin w → Goldilocks) :
    Polynomial Goldilocks :=
  if nonzero : ∃ position, position < 2^m ∧ (table (2*position) ≠ 0 ∨ table (2*position+1) ≠ 0) then
    PackedSumcheckRound.factorPolynomial nodes
      (fun bit lane => table (2*Nat.find nonzero+(if bit then 1 else 0)) lane)
  else 0

theorem polynomial_degree {w : ℕ} (nodes : PackedSumcheckRound.Node w ↪ Goldilocks) (m : ℕ)
    (table : ℕ → Fin w → Goldilocks) : (polynomial nodes m table).natDegree ≤ 2*w-1 := by
  unfold polynomial
  split
  · exact PackedSumcheckRound.factorPolynomial_degree nodes _
  · simp only [Polynomial.natDegree_zero,Nat.zero_le]

theorem polynomial_ne_zero {w : ℕ} (nodes : PackedSumcheckRound.Node w ↪ Goldilocks) (m : ℕ)
    (table : ℕ → Fin w → Goldilocks) (nonzero : ∃ cell, cell < 2^(m+1) ∧ table cell ≠ 0) :
    polynomial nodes m table ≠ 0 := by
  classical
  obtain ⟨cell,inside,value⟩ := nonzero
  have paired : ∃ position, position < 2^m ∧ (table (2*position) ≠ 0 ∨ table (2*position+1) ≠ 0) := by
    refine ⟨cell/2,by rw [pow_succ] at inside; omega,?_⟩
    rcases Nat.mod_two_eq_zero_or_one cell with even | odd
    · exact Or.inl (by rw [show 2*(cell/2) = cell by omega]; exact value)
    · exact Or.inr (by rw [show 2*(cell/2)+1 = cell by omega]; exact value)
  unfold polynomial
  rw [dite_eq_left paired]
  intro vanishes
  have node (bit : Bool) (lane : Fin w) : table (2*Nat.find paired+(if bit then 1 else 0)) lane = 0 := by
    have evaluated := PackedSumcheckRound.factorPolynomial_node nodes
      (fun bit lane => table (2*Nat.find paired+(if bit then 1 else 0)) lane) bit lane
    rw [vanishes,Polynomial.eval_zero] at evaluated
    exact evaluated.symm
  rcases (Nat.find_spec paired).2 with left | right
  · exact left (funext (fun lane => by simpa only [Bool.false_eq_true,ite_false,Nat.add_zero,Pi.zero_apply] using node false lane))
  · exact right (funext (fun lane => by simpa only [ite_true,Pi.zero_apply] using node true lane))

/-- If the fold step by a challenge pair vanishes on the halved cube, every
lane challenge is a root of the polynomial of the table. -/
theorem polynomial_roots {w : ℕ} (nodes : PackedSumcheckRound.Node w ↪ Goldilocks) (m : ℕ)
    (table : ℕ → Fin w → Goldilocks) (pair : Pair) (challenge : Fin w → Goldilocks)
    (paired : pairValue w pair = PackedSumcheckRound.challengePair nodes challenge)
    (vanishes : ∀ cell, cell < 2^m → step w pair table cell = 0) (lane : Fin w) :
    (polynomial nodes m table).eval (challenge lane) = 0 := by
  classical
  unfold polynomial
  split
  · rename_i nonzero
    have folded := PackedSumcheckRound.challengePair_fold nodes challenge
      (fun bit lane => table (2*Nat.find nonzero+(if bit then 1 else 0)) lane) lane
    rw [← folded]
    have zero := congrFun (vanishes (Nat.find nonzero) (Nat.find_spec nonzero).1) lane
    simp only [step,paired,Pi.add_apply,Pi.zero_apply] at zero
    simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero,Pi.add_apply]
    rw [add_comm]
    exact zero
  · exact Polynomial.eval_zero

/-- Uniform bound of one round: independent lanes are all roots of the
polynomial of a table that is nonzero on the cube. -/
theorem polynomial_bound {w : ℕ} (nodes : PackedSumcheckRound.Node w ↪ Goldilocks) (m : ℕ)
    (table : ℕ → Fin w → Goldilocks) (nonzero : ∃ cell, cell < 2^(m+1) ∧ table cell ≠ 0) :
    Pr{let values ← $ᵗ (Fin w → Goldilocks)}[∀ lane, (polynomial nodes m table).eval (values lane) = 0] ≤
      (((2*w-1 : ℕ) : ENNReal)/Fintype.card Goldilocks)^w :=
  NativeGoldVectorEventLaw.roots_bound w (2*w-1) _ (polynomial_ne_zero nodes m table nonzero)
    (polynomial_degree nodes m table)

end
end FormalProof4FHE.HasteBoots.NativeGoldNttCompressionRounds
