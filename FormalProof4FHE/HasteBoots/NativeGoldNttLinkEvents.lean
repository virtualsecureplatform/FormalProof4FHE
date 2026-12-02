module
public import FormalProof4FHE.HasteBoots.NTTRowCheck
public import FormalProof4FHE.HasteBoots.NTTButterfly
public import FormalProof4FHE.HasteBoots.NativeGoldTailSource
@[expose] public section

/-! Semantic vocabulary of one folded NTT link of the native Goldilocks
verifier, on flat cell/lane tables. A committed source of `2^rv` polynomial
rows of size `2^L` is a table `ℕ → Fin w → Goldilocks` read at
`position/w`, lane `position%w`; polynomial row `row` occupies positions
`row*2^L ..`. The verifier folds the rows by tensor weights of `w` row points
(`NTTRowCheck.fold`), receives the folded polynomials, recomputes their
transform, and compares packed evaluations at the compression query.

Definitions only: the two events of a link are `RowMiss` (the committed
tables violate the transform relation, yet every row-point fold satisfies it)
and `CompressionMiss` (a received folded polynomial differs from the fold of
its committed table, yet both have the same packed evaluation; `NativeGoldTailSource.fold` is the native ordered
packed fold on flat tables). No theorem
about any verifier run and no probability bound is claimed here. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldNttLinkEvents
open NativeFields (Goldilocks)
open NativeFieldRepresentation (GoldWord goldValue)
open NativeGoldCoefficientsQuery (Pair)
noncomputable section

/-- Polynomial row `row` of a flat cell/lane table; zero if the lane width is zero. -/
def block (L : ℕ) {w : ℕ} (table : ℕ → Fin w → Goldilocks) (row : ℕ) : Fin (2^L) → Goldilocks :=
  fun index => if positive : 0 < w then
      table ((row*2^L+index.val)/w) ⟨(row*2^L+index.val)%w,Nat.mod_lt _ positive⟩
    else 0

/-- The `2^rv` polynomial rows of a flat table, indexed by the row cube. -/
def sourceRows (L rv : ℕ) {w : ℕ} (table : ℕ → Fin w → Goldilocks) : MatrixFold.Cube rv → Fin (2^L) → Goldilocks :=
  fun row => block L table (FlatMatrixFold.index rv row).val

/-- Native negacyclic transform at the table root `psi`. -/
def transform (L : ℕ) (psi : Goldilocks) : (Fin (2^L) → Goldilocks) →ₗ[Goldilocks] (Fin (2^L) → Goldilocks) :=
  NTTRowCheck.evaluation (NTTButterfly.nodes L psi)

/-- Packed cells of one polynomial; zero outside. -/
def cells (L w : ℕ) (poly : Fin (2^L) → Goldilocks) : ℕ → Fin w → Goldilocks :=
  fun cell lane => if inside : cell*w+lane.val < 2^L then poly ⟨cell*w+lane.val,inside⟩ else 0

/-- Field view of a received polynomial row. -/
def proposed (L : ℕ) (words : List GoldWord) : Fin (2^L) → Goldilocks :=
  fun index => goldValue (words[index.val]?.getD 0)

/-- Row point `j` of a flat draw of `w*rv` words: coordinate `c` is word `j*rv+c`. -/
def points (w rv : ℕ) (words : List GoldWord) : Fin w → Fin rv → Goldilocks :=
  fun point coordinate => goldValue (words[point.val*rv+coordinate.val]?.getD 0)

/-- The committed tables violate the transform relation, yet the folds at
all row points satisfy it. -/
def RowMiss (L rv : ℕ) {w k : ℕ} (psi : Goldilocks) (co ev : ℕ → Fin w → Goldilocks)
    (rowPoints : Fin k → Fin rv → Goldilocks) : Prop :=
  ¬NTTRowCheck.Relation (transform L psi) (sourceRows L rv co) (sourceRows L rv ev) ∧
    NTTRowCheck.RowsPass (transform L psi) (sourceRows L rv co) (sourceRows L rv ev) rowPoints

/-- A received polynomial differs from the correct one, yet both have the
same packed evaluation at the compression query. -/
def CompressionMiss (L w : ℕ) (query : List Pair) (received correct : Fin (2^L) → Goldilocks) : Prop :=
  received ≠ correct ∧
    NativeGoldTailSource.fold w query (cells L w received) 0 = NativeGoldTailSource.fold w query (cells L w correct) 0

/-- Some received folded polynomial of a link has a compression miss against
the fold of its committed table (`side = false`: coefficients). -/
def LinkCompressionMiss (L rv : ℕ) {w : ℕ} (query : List Pair)
    (co ev : ℕ → Fin w → Goldilocks) (rowPoints : Fin w → Fin rv → Goldilocks)
    (coefficients evaluations : List (List GoldWord)) : Prop :=
  ∃ (j : Fin w) (side : Bool),
    CompressionMiss L w query
      (proposed L (((if side then evaluations else coefficients)[j.val]?).getD []))
      (NTTRowCheck.fold (rowPoints j) (sourceRows L rv (if side then ev else co)))

end
end FormalProof4FHE.HasteBoots.NativeGoldNttLinkEvents
