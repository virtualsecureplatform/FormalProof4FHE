module

public import FormalProof4FHE.HasteBoots.PackedSumcheckExecution
public import FormalProof4FHE.HasteBoots.FlatMatrixFold

@[expose] public section

/-!
# Source-independent packed-sumcheck subclaims

The verifier returns an ordered matrix query and expected terminal value. It
does not inspect factor tables. Query dimension is indexed in the type; the
list projection preserves native variable order and low-bit source addresses.
Truthfulness is an analysis predicate on this returned obligation, to be
discharged later by authenticated factor openings.
-/

namespace FormalProof4FHE.HasteBoots.PackedSumcheckSubclaim

inductive Query (F : Type) (k : ℕ) : ℕ → Type
  | nil : Query F k 0
  | cons {n : ℕ} (pair : Bool → Matrix (Fin k) (Fin k) F) (tail : Query F k n) : Query F k (n + 1)

namespace Query

variable {F : Type} {k n : ℕ}

def toList : {n : ℕ} → Query F k n → List (Bool → Matrix (Fin k) (Fin k) F)
  | _, .nil => []
  | _, .cons pair tail => pair :: tail.toList

theorem length_toList (query : Query F k n) : query.toList.length = n := by
  induction query with
  | nil => rfl
  | cons pair tail ih => simp only [toList, List.length_cons, ih]

/-- The list conversion changes dimension bookkeeping, not Boolean coordinates. -/
def cubeEquiv : {n : ℕ} → (query : Query F k n) → MatrixFold.Cube n ≃ MatrixFold.Cube query.toList.length
  | _, .nil => Equiv.refl _
  | _, .cons _ tail => Equiv.prodCongr (Equiv.refl Bool) tail.cubeEquiv

theorem index_cubeEquiv (query : Query F k n) (cell : MatrixFold.Cube n) :
    (FlatMatrixFold.index query.toList.length (query.cubeEquiv cell)).val =
      (FlatMatrixFold.index n cell).val := by
  induction query with
  | nil => rfl
  | cons pair tail ih =>
    rcases cell with ⟨bit, suffix⟩
    change (FlatMatrixFold.index (tail.toList.length + 1) (bit, tail.cubeEquiv suffix)).val =
      (FlatMatrixFold.index (_ + 1) (bit, suffix)).val
    rw [FlatMatrixFold.index_succ_val, FlatMatrixFold.index_succ_val, ih suffix]

variable [Field F]

def fold : {n : ℕ} → Query F k n → (MatrixFold.Cube n → Fin k → F) → Fin k → F
  | _, .nil, table => table ()
  | _, .cons pair tail, table => tail.fold (MatrixFold.foldFirst pair table)

/-- Returned query matrices have exactly the already-proved native list-fold
semantics, with no source-dependent query construction. -/
theorem fold_eq_list (query : Query F k n) (table : MatrixFold.Cube n → Fin k → F) :
    query.fold table = MatrixFold.foldAll query.toList (fun cell => table (query.cubeEquiv.symm cell)) := by
  induction query with
  | nil => rfl
  | cons pair tail ih =>
    change tail.fold (MatrixFold.foldFirst pair table) = MatrixFold.foldAll (pair :: tail.toList)
      (fun cell => table ((Equiv.prodCongr (Equiv.refl Bool) tail.cubeEquiv).symm cell))
    rw [ih, MatrixFold.foldAll]
    congr 1

theorem fold_zero (query : Query F k n) : query.fold 0 = 0 := by
  induction query with
  | nil => rfl
  | @cons m pair tail ih =>
    change tail.fold (MatrixFold.foldFirst pair 0) = 0
    have zero : MatrixFold.foldFirst (n := m) pair 0 = 0 := by
      funext cell
      change (∑ bit : Bool, Matrix.mulVec (pair bit) (0 : Fin k → F)) = 0
      simp
    rw [zero, ih]

/-- A round erases a difference when its incoming table is nonzero and
the table after applying that round's matrices is zero. -/
def erasesAt : {n : ℕ} → Query F k n → (MatrixFold.Cube n → Fin k → F) → Fin n → Prop
  | 0, .nil, _, round => Fin.elim0 round
  | _ + 1, .cons pair tail, table, round =>
    Fin.cases (table ≠ 0 ∧ MatrixFold.foldFirst pair table = 0)
      (tail.erasesAt (MatrixFold.foldFirst pair table)) round

/-- A nonzero table that folds to zero has a round where it first vanishes. -/
theorem exists_erasing_round (query : Query F k n) (table : MatrixFold.Cube n → Fin k → F)
    (nonzero : table ≠ 0) (erased : query.fold table = 0) :
    ∃ round, query.erasesAt table round := by
  induction query with
  | nil =>
    exfalso
    apply nonzero
    funext cell
    cases cell
    exact erased
  | cons pair tail ih =>
    by_cases vanishes : MatrixFold.foldFirst pair table = 0
    · exact ⟨0, nonzero, vanishes⟩
    · obtain ⟨round, atRound⟩ := ih _ vanishes erased
      exact ⟨round.succ, by simpa only [erasesAt, Fin.cases_succ] using atRound⟩

theorem fold_eq_zero_of_erasesAt (query : Query F k n)
    (table : MatrixFold.Cube n → Fin k → F) (round : Fin n)
    (erased : query.erasesAt table round) : query.fold table = 0 := by
  induction query with
  | nil => exact Fin.elim0 round
  | cons pair tail ih =>
    refine Fin.cases ?_ (fun earlier => ?_) round erased
    · intro atZero
      change table ≠ 0 ∧ MatrixFold.foldFirst pair table = 0 at atZero
      change tail.fold (MatrixFold.foldFirst pair table) = 0
      rw [atZero.2, fold_zero]
    · intro atRound
      exact ih _ earlier (by simpa only [erasesAt, Fin.cases_succ] using atRound)

/-- Apply one matrix pair while retaining the residual table dimension. -/
def partialFoldStep (state : Σ arity, MatrixFold.Cube arity → Fin k → F)
    (pair : MatrixFold.Pair (F := F) (Lane := Fin k)) :
    Σ arity, MatrixFold.Cube arity → Fin k → F :=
  match state with
  | ⟨0, table⟩ => ⟨0, table⟩
  | ⟨arity+1, table⟩ => ⟨arity, MatrixFold.foldFirst pair table⟩

/-- The incoming table at an erasing round is obtained by applying exactly
the matrices preceding that round in the original ordered query. -/
theorem erasesAt_prefix (query : Query F k n) (table : MatrixFold.Cube n → Fin k → F)
    (round : Fin n) (erased : query.erasesAt table round) :
    ∃ (remaining : ℕ) (incoming : MatrixFold.Cube (remaining+1) → Fin k → F)
      (pair : MatrixFold.Pair (F := F) (Lane := Fin k)),
      ((query.toList.take round.val).foldl partialFoldStep ⟨n, table⟩) = ⟨remaining+1, incoming⟩ ∧
      query.toList[round.val]? = some pair ∧ incoming ≠ 0 ∧ MatrixFold.foldFirst pair incoming = 0 := by
  induction query with
  | nil => exact Fin.elim0 round
  | @cons arity pair tail ih =>
    refine Fin.cases ?_ (fun later => ?_) round erased
    · intro first
      exact ⟨arity, table, pair, rfl, rfl, first.1, first.2⟩
    · intro laterErased
      obtain ⟨remaining, incoming, current, folded, atPair, nonzero, zero⟩ :=
        ih (MatrixFold.foldFirst pair table) later
          (by simpa only [erasesAt, Fin.cases_succ] using laterErased)
      refine ⟨remaining, incoming, current, ?_, ?_, nonzero, zero⟩
      · simpa only [Fin.val_succ, toList, List.take_succ_cons, List.foldl_cons, partialFoldStep] using folded
      · simpa only [Fin.val_succ, toList, List.getElem?_cons_succ] using atPair

/-- Every output row selects the same branch and lane. The matrix entries
are the node evaluations of the packed challenge coefficients. -/
def selectorPair (branch : Bool) (lane : Fin k) : MatrixFold.Pair (F := F) (Lane := Fin k) :=
  fun bit _ input => if bit = branch ∧ input = lane then 1 else 0

/-- Select a Boolean cell in the original variable order. -/
def selectorQuery : {n : ℕ} → MatrixFold.Cube n → Fin k → Query F k n
  | 0, _, _ => .nil
  | _ + 1, cell, lane => .cons (selectorPair cell.1 lane) (selectorQuery cell.2 lane)

open scoped Classical in
/-- A nonempty sequence of node selections gives exactly one coordinate
weight in every output lane. -/
theorem selector_weight {n : ℕ} (target cell : MatrixFold.Cube (n + 1))
    (input row column : Fin k) :
    MatrixFold.weight (selectorQuery (F := F) target input).toList
        ((selectorQuery (F := F) target input).cubeEquiv cell) row column =
      if cell = target ∧ column = input then 1 else 0 := by
  classical
  induction n generalizing row column with
  | zero =>
    rcases target with ⟨targetBit, ⟨⟩⟩
    rcases cell with ⟨bit, ⟨⟩⟩
    change ((1 : Matrix (Fin k) (Fin k) F) * selectorPair (F := F) targetBit input bit) row column = _
    have equal : ((bit, ()) : MatrixFold.Cube 1) = (targetBit, ()) ↔ bit = targetBit := by
      change ((bit, ()) : Bool × Unit) = (targetBit, ()) ↔ bit = targetBit
      simp
    erw [propext equal]
    simp [selectorPair]
  | succ n ih =>
    rcases target with ⟨targetBit, targetTail⟩
    rcases cell with ⟨bit, tail⟩
    change (∑ j : Fin k, MatrixFold.weight (selectorQuery (F := F) targetTail input).toList
      ((selectorQuery (F := F) targetTail input).cubeEquiv tail) row j *
        selectorPair (F := F) targetBit input bit j column) = _
    have entries (j : Fin k) := ih targetTail tail row j
    simp only [entries]
    have equal : ((bit, tail) : MatrixFold.Cube (n + 2)) = (targetBit, targetTail) ↔
        bit = targetBit ∧ tail = targetTail := by
      simp only [Prod.mk.injEq]
    erw [propext equal]
    by_cases bits : bit = targetBit <;> by_cases cells : tail = targetTail <;>
      by_cases lanes : column = input <;>
      simp [selectorPair, bits, cells, lanes]

/-- For any output row, the composed node-selection weights span the entire
space of functionals on the original cell and lane coordinates. -/
theorem span_selector_weights {n : ℕ} (row : Fin k) :
    Submodule.span F (Set.range
      (fun (target : MatrixFold.Cube (n + 1) × Fin k)
          (cell : MatrixFold.Cube (n + 1) × Fin k) =>
        MatrixFold.weight (selectorQuery (F := F) target.1 target.2).toList
          ((selectorQuery (F := F) target.1 target.2).cubeEquiv cell.1) row cell.2)) = ⊤ := by
  classical
  let weight (target cell : MatrixFold.Cube (n + 1) × Fin k) :=
    MatrixFold.weight (selectorQuery (F := F) target.1 target.2).toList
      ((selectorQuery (F := F) target.1 target.2).cubeEquiv cell.1) row cell.2
  change Submodule.span F (Set.range weight) = ⊤
  have coordinate (target : MatrixFold.Cube (n + 1) × Fin k) :
      Pi.single target (1 : F) = weight target := by
    funext cell
    simp [weight, selector_weight, Pi.single_apply, Prod.ext_iff]
  apply top_unique
  intro f _
  have expansion : (∑ i, f i • Pi.single i (1 : F)) = f := by
    funext cell
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  rw [← expansion]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (coordinate i ▸ Submodule.subset_span ⟨i, rfl⟩)

end Query

structure Subclaim (F : Type) (k n : ℕ) where
  query : Query F k n
  expected : Fin k → F

namespace Subclaim

variable {F Factor Term : Type} [Field F] [Fintype Term] {k n : ℕ}

def prepend (pair : MatrixFold.Pair (F := F) (Lane := Fin k)) (claim : Subclaim F k n) : Subclaim F k (n + 1) :=
  ⟨.cons pair claim.query, claim.expected⟩

def Truthful (arity : Term → ℕ) (coefficient : Term → F)
    (indices : (term : Term) → Fin (arity term) → Factor)
    (tables : PackedSumcheckExecution.Tables F Factor n k) (claim : Subclaim F k n) : Prop :=
  claim.expected = fun lane => PackedSumcheckRound.expression arity coefficient indices
    (fun factor => claim.query.fold (tables factor) lane)

theorem truthful_zero_iff (arity : Term → ℕ) (coefficient : Term → F)
    (indices : (term : Term) → Fin (arity term) → Factor)
    (tables : PackedSumcheckExecution.Tables F Factor 0 k) (expected : Fin k → F) :
    Truthful arity coefficient indices tables ⟨.nil, expected⟩ ↔
      expected = PackedSumcheckExecution.sum arity coefficient indices tables := by
  have same : (fun lane => PackedSumcheckRound.expression arity coefficient indices
      (fun factor => tables factor () lane)) = PackedSumcheckExecution.sum arity coefficient indices tables := by
    funext lane
    change (PackedSumcheckRound.expression arity coefficient indices (fun factor => tables factor () lane)) =
      ∑ cell : Unit, PackedSumcheckRound.expression arity coefficient indices (fun factor => tables factor cell lane)
    exact (Fintype.sum_subsingleton
      (fun cell : Unit => PackedSumcheckRound.expression arity coefficient indices (fun factor => tables factor cell lane)) ()).symm
  constructor
  · intro truthful
    exact truthful.trans same
  · intro equal
    exact equal.trans same.symm

/-- Consuming the first returned matrix pair folds the same original factor
sources once; it never chooses a new source for the remaining query. -/
theorem truthful_prepend_iff (arity : Term → ℕ) (coefficient : Term → F)
    (indices : (term : Term) → Fin (arity term) → Factor)
    (tables : PackedSumcheckExecution.Tables F Factor (n + 1) k)
    (pair : MatrixFold.Pair (F := F) (Lane := Fin k)) (claim : Subclaim F k n) :
    Truthful arity coefficient indices tables (prepend pair claim) ↔
      Truthful arity coefficient indices (fun factor => MatrixFold.foldFirst pair (tables factor)) claim := Iff.rfl

end Subclaim

end FormalProof4FHE.HasteBoots.PackedSumcheckSubclaim
