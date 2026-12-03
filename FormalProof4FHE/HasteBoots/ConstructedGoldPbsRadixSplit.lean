module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsNttSplit
public import FormalProof4FHE.HasteBoots.RadixCanonicity
@[expose] public section

/-! Canonical-digit identity of the final key-switch radix stage on flat
width-4 tables of two rows of size `2^10`, and the deterministic split of
`ConstructedGoldPbsNttSplit.WrongCoefficientDigits`.

`entry flat position` is the scalar at flat position `position` (cell
`position/4`, lane `position%4`); `rows flat half index` is the entry at
`half*2^10+index` (`rows_entry`).

Pure identity (`canonical`): for an input table, thirteen digit tables and
fourteen borrow tables, if both input rows are `-mask`, and at every position
below `2*2^10` the input is `∑ 32^i * digit_i`, borrow 0 and borrow 13 vanish,
and every triple `(digit_i, borrow_i, borrow_{i+1})` is a row of
`RadixCanonicity.table q 32 (modulusDigit q 32 i)` (the field reading of the
native comparison table, `NativeGoldRadixComparison.table_rows`), then every
digit table reads as `digit 5 i (-mask)`. The integer content is
`RadixCanonicity.digits_of_constraints` with `q - 1 < 32^13`.

Split (`split`): on the history candidate tables `source` of the
final-coefficient parameter object, `WrongCoefficientDigits` implies
`WrongInput`, `WrongReconstruction` or `WrongLookup`. Roots are read from
lists with `dummy` as default.

Not claimed: any relation between these three events and an accepted verifier
run; any probability bound. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsRadixSplit
open ConstructedGoldPbsNttLinks (table rows)
open ConstructedGoldPbsNttSplit (WrongCoefficientDigits)
open ConstructedGoldPbsAlgebraicWork (parameters)
open ClassicalGoldRoleBundle (Bundle)
open NativeBlindRotation (Poly digit)
open NativeFields (Goldilocks goldilocksModulus)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
noncomputable section

/-- Scalar at flat position `position` of a width-4 cell/lane table. -/
def entry (flat : ℕ → Fin 4 → Goldilocks) (position : ℕ) : Goldilocks :=
  flat (position/4) ⟨position%4,Nat.mod_lt _ (by decide)⟩

theorem rows_entry (flat : ℕ → Fin 4 → Goldilocks) (half : Bool) (index : Fin (2^10)) :
    rows flat half index = entry flat ((if half then 1 else 0)*2^10+index.val) := by
  unfold rows NativeGoldNttLinkEvents.block entry
  rw [dite_eq_left (by decide)]

/-- The three linear relations at one position: reconstruction of the input
from the digits in radix 32, and both borrow endpoints zero. -/
def Reconstructed (input : ℕ → Fin 4 → Goldilocks) (digits : Fin 13 → ℕ → Fin 4 → Goldilocks)
    (borrows : Fin 14 → ℕ → Fin 4 → Goldilocks) (position : ℕ) : Prop :=
  entry input position = ∑ i : Fin 13, (32 : Goldilocks)^i.val * entry (digits i) position ∧
    entry (borrows 0) position = 0 ∧ entry (borrows (Fin.last 13)) position = 0

/-- The comparison lookup of limb `limb` at one position. -/
def Member (digits : Fin 13 → ℕ → Fin 4 → Goldilocks) (borrows : Fin 14 → ℕ → Fin 4 → Goldilocks)
    (limb : Fin 13) (position : ℕ) : Prop :=
  ![entry (digits limb) position,entry (borrows limb.castSucc) position,entry (borrows limb.succ) position] ∈
    RadixCanonicity.table goldilocksModulus 32 (RadixCanonicity.modulusDigit goldilocksModulus 32 limb.val)

/-- The 28 registry slots at one position, in the order input, digits, borrows. -/
def slots (input : ℕ → Fin 4 → Goldilocks) (digits : Fin 13 → ℕ → Fin 4 → Goldilocks)
    (borrows : Fin 14 → ℕ → Fin 4 → Goldilocks) (position : ℕ) :
    Fin (2*13+2) → MatrixFold.Cube 0 → Fin 1 → Goldilocks :=
  fun factor _ _ =>
    if factor.val = 0 then entry input position
    else if small : factor.val ≤ 13 then entry (digits ⟨factor.val-1,by omega⟩) position
    else entry (borrows ⟨factor.val-14,by have := factor.isLt; omega⟩) position

theorem slots_digit (input : ℕ → Fin 4 → Goldilocks) (digits : Fin 13 → ℕ → Fin 4 → Goldilocks)
    (borrows : Fin 14 → ℕ → Fin 4 → Goldilocks) (position : ℕ) (i : Fin 13) (cell : MatrixFold.Cube 0) (lane : Fin 1) :
    slots input digits borrows position (DecompositionLinear.digit i) cell lane = entry (digits i) position := by
  have bound := i.isLt
  unfold slots DecompositionLinear.digit
  rw [ite_eq_right (by simp),dite_eq_left (by change i.val+1 ≤ 13; omega)]
  rfl

theorem slots_borrow (input : ℕ → Fin 4 → Goldilocks) (digits : Fin 13 → ℕ → Fin 4 → Goldilocks)
    (borrows : Fin 14 → ℕ → Fin 4 → Goldilocks) (position : ℕ) (i : Fin 14) (cell : MatrixFold.Cube 0) (lane : Fin 1) :
    slots input digits borrows position (DecompositionLinear.borrow i) cell lane = entry (borrows i) position := by
  unfold slots DecompositionLinear.borrow
  rw [ite_eq_right (by simp),dite_eq_right (by change ¬13+1+i.val ≤ 13; omega)]
  congr 2
  apply Fin.ext
  change 13+1+i.val-14 = i.val
  omega

/-- Integer content at one position: each digit is the radix-32 digit of the
canonical representative of the input. -/
theorem digit_entry (input : ℕ → Fin 4 → Goldilocks) (digits : Fin 13 → ℕ → Fin 4 → Goldilocks)
    (borrows : Fin 14 → ℕ → Fin 4 → Goldilocks) (position : ℕ)
    (linear : Reconstructed input digits borrows position) (lookup : ∀ limb, Member digits borrows limb position)
    (i : Fin 13) :
    (entry (digits i) position).val = (entry input position).val/32^i.val%32 := by
  have valid : DecompositionLinear.Relation ((32 : ℕ) : Goldilocks) (slots input digits borrows position) := by
    intro cell lane
    refine ⟨?_,?_,?_⟩
    · simp only [slots_digit]
      rw [Nat.cast_ofNat]
      exact linear.1
    · exact (slots_borrow input digits borrows position _ cell lane).trans linear.2.1
    · exact (slots_borrow input digits borrows position _ cell lane).trans linear.2.2
  let cell : MatrixFold.Cube 0 := ()
  have member : RadixCanonicity.LookupAt goldilocksModulus 32 (slots input digits borrows position) cell 0 := by
    intro limb
    rw [slots_digit,slots_borrow,slots_borrow]
    exact lookup limb
  have result := RadixCanonicity.digits_of_constraints (p := goldilocksModulus) (radix := 32) (d := 13) (by decide)
    (by decide +kernel) (by decide +kernel) (slots input digits borrows position) valid cell 0 member i
  rw [slots_digit] at result
  exact result

/-- Canonical-digit identity of the radix stage. -/
theorem canonical (mask : Poly goldilocksModulus (2^10)) (input : ℕ → Fin 4 → Goldilocks)
    (digits : Fin 13 → ℕ → Fin 4 → Goldilocks) (borrows : Fin 14 → ℕ → Fin 4 → Goldilocks)
    (known : ∀ half, rows input half = -mask)
    (linear : ∀ position < 2*2^10, Reconstructed input digits borrows position)
    (lookup : ∀ position < 2*2^10, ∀ limb, Member digits borrows limb position)
    (level : Fin 13) (half : Bool) : rows (digits level) half = digit 5 level (-mask) := by
  funext index
  have inside : (if half then 1 else 0)*2^10+index.val < 2*2^10 := by
    have := index.isLt
    cases half <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega
  have value := digit_entry input digits borrows _ (linear _ inside) (lookup _ inside) level
  rw [← rows_entry,← rows_entry,known half] at value
  unfold digit
  rw [← ZMod.natCast_zmod_val (rows (digits level) half index),value]
  rfl

variable (bundle : Bundle) (dummy : Digest) (world : World) (history : List Observation)

/-- Candidate table in `history` of the source with root `root` under the
final-coefficient parameter object, at width 4. -/
def source (root : Digest) : ℕ → Fin 4 → Goldilocks :=
  table bundle dummy history (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle)),root) 4

/-- Candidate tables of a list of roots, with `dummy` as default root. -/
def sources {count : ℕ} (roots : List Digest) : Fin count → ℕ → Fin 4 → Goldilocks :=
  fun i => source bundle dummy world history (roots.getD i.val dummy)

/-- Some row of the candidate table of the known-input source is not the negated mask. -/
def WrongInput (inputRoot : Digest) (mask : Poly goldilocksModulus (2^10)) : Prop :=
  ∃ half, rows (source bundle dummy world history inputRoot) half ≠ -mask

/-- The linear relations fail at some position of the candidate tables. -/
def WrongReconstruction (inputRoot : Digest) (digitRoots borrowRoots : List Digest) : Prop :=
  ∃ position < 2*2^10, ¬Reconstructed (source bundle dummy world history inputRoot)
    (sources bundle dummy world history digitRoots) (sources bundle dummy world history borrowRoots) position

/-- Some comparison triple of the candidate tables is not a row of its public table. -/
def WrongLookup (digitRoots borrowRoots : List Digest) : Prop :=
  ∃ position < 2*2^10, ∃ limb, ¬Member (sources bundle dummy world history digitRoots)
    (sources bundle dummy world history borrowRoots) limb position

/-- A wrong coefficient digit source is a wrong known-input table, a failed
linear relation or a failed comparison lookup on the candidate tables. -/
theorem split (inputRoot : Digest) (digitRoots borrowRoots : List Digest) (mask : Poly goldilocksModulus (2^10))
    (wrong : WrongCoefficientDigits bundle dummy world history digitRoots mask) :
    WrongInput bundle dummy world history inputRoot mask ∨
      WrongReconstruction bundle dummy world history inputRoot digitRoots borrowRoots ∨
      WrongLookup bundle dummy world history digitRoots borrowRoots := by
  classical
  by_cases input : WrongInput bundle dummy world history inputRoot mask
  · exact Or.inl input
  by_cases linear : WrongReconstruction bundle dummy world history inputRoot digitRoots borrowRoots
  · exact Or.inr (Or.inl linear)
  by_cases lookup : WrongLookup bundle dummy world history digitRoots borrowRoots
  · exact Or.inr (Or.inr lookup)
  obtain ⟨level,root,half,found,different⟩ := wrong
  refine (different ?_).elim
  have same : source bundle dummy world history root =
      sources bundle dummy world history (count := 13) digitRoots level := by
    unfold sources
    rw [List.getD_eq_getElem?_getD,found]
    rfl
  change rows (source bundle dummy world history root) half = _
  rw [same]
  exact canonical mask _ _ _ (fun half => not_not.mp (fun bad => input ⟨half,bad⟩))
    (fun position inside => not_not.mp (fun bad => linear ⟨position,inside,bad⟩))
    (fun position inside limb => not_not.mp (fun bad => lookup ⟨position,inside,limb,bad⟩)) level half

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsRadixSplit
