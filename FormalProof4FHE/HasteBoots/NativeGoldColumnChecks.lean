module

public import FormalProof4FHE.HasteBoots.NativeGoldArithmetic
public import FormalProof4FHE.HasteBoots.NativeColumnLayout
public import FormalProof4FHE.HasteBoots.NativeBrakedownParameters

@[expose] public section

/-! Raw single-opening coordinate loops. Multiplication and accumulation keep
native lazy u64 representatives; equality compares field values. The array
sizes needed by native indexing are checked separately by the PCS prefix.
Optional getters only totalize this source model outside those preconditions. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldColumnChecks

open NativeFieldRepresentation (GoldWord goldCanonical goldValue)
open NativeFields (Goldilocks goldilocksModulus)
open NativeGoldArithmetic (epsilon)
open NativeBrakedownParameters (Geometry)

def dot (rows block : ℕ) (weights values : List GoldWord) (lane coordinate : ℕ) : GoldWord :=
  NativeGoldArithmetic.sum (List.ofFn (fun row : Fin rows =>
    NativeGoldArithmetic.mul (weights[lane*rows+row.val]?.getD 0) (values[row.val*block+coordinate]?.getD 0)))

def equal (left right : GoldWord) : Bool := decide (goldCanonical left = goldCanonical right)

def coordinate (geometry : Geometry) (random structured test evaluation values : List GoldWord)
    (index lane component : ℕ) : Bool :=
  let address := lane*geometry.stride+index*geometry.blockWidth+component
  equal (dot geometry.rows geometry.blockWidth random values lane component) (test[address]?.getD 0) &&
    equal (dot geometry.rows geometry.blockWidth structured values lane component) (evaluation[address]?.getD 0)

/-- Ascending packing lanes and symbol coordinates, with the native test-first
short circuit inside each coordinate. -/
def check (geometry : Geometry) (width : ℕ) (random structured test evaluation values : List GoldWord)
    (index : ℕ) : Bool :=
  (List.range width).all (fun lane => (List.range geometry.blockWidth).all
    (fun component => coordinate geometry random structured test evaluation values index lane component))

private theorem registerAdd_carry {w : ℕ} (a b : BitVec w) :
    a + b < a ↔ 2 ^ w ≤ a.toNat + b.toNat := by
  rw [BitVec.lt_def, BitVec.toNat_add]
  have aBound := a.isLt
  have bBound := b.isLt
  by_cases carry : 2 ^ w ≤ a.toNat + b.toNat
  · rw [Nat.mod_eq_sub_mod carry, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The folded addition detects the first carry by comparison with the
original accumulator. The second correction uses the carry of the next add. -/
def accumulateRegister {w : ℕ} (acc term correction : BitVec w) : BitVec w :=
  let wrapped := acc + term
  let carryWord := if wrapped < acc then correction else 0
  let corrected := wrapped + carryWord
  corrected + if corrected < wrapped then correction else 0

def accumulateWrapped (modulus acc term correction : ℕ) : ℕ :=
  let wrapped := (acc + term) % modulus
  let carryWord := if modulus ≤ acc + term then correction else 0
  let corrected := (wrapped + carryWord) % modulus
  (corrected + if modulus ≤ wrapped + carryWord then correction else 0) % modulus

private theorem accumulateRegister_wrapped {w : ℕ} (acc term correction : BitVec w) :
    (accumulateRegister acc term correction).toNat =
      accumulateWrapped (2 ^ w) acc.toNat term.toNat correction.toNat := by
  simp only [accumulateRegister, accumulateWrapped, registerAdd_carry, BitVec.toNat_add, apply_ite BitVec.toNat]
  rfl

theorem accumulateRegister_toNat (acc term : GoldWord) :
    (accumulateRegister ⟨acc⟩ ⟨term⟩ (BitVec.ofNat 64 epsilon)).toNat =
      NativeGoldArithmetic.addRaw acc term := by
  have correctionBound : epsilon < 2 ^ 64 := by decide
  have correctionNat : (BitVec.ofNat 64 epsilon).toNat = epsilon :=
    Nat.mod_eq_of_lt correctionBound
  have width : 2 ^ 64 = NativeFieldRepresentation.wordModulus := by decide
  have wrappedWidth := congrArg (fun modulus => accumulateWrapped modulus acc.val term.val epsilon) width
  simp only [accumulateRegister_wrapped, BitVec.toNat_ofFin, correctionNat]
  rw [wrappedWidth]
  have model : accumulateWrapped NativeFieldRepresentation.wordModulus acc.val term.val epsilon =
      NativeGoldArithmetic.addRaw acc term % NativeFieldRepresentation.wordModulus := rfl
  rw [model]
  exact Nat.mod_eq_of_lt (NativeGoldArithmetic.add_bounds acc term).1

/-- Register addition takes the reduced product as its input. -/
def openingRegisterAdd (acc term : GoldWord) : GoldWord :=
  let result := accumulateRegister ⟨acc⟩ ⟨term⟩ (BitVec.ofNat 64 epsilon)
  ⟨result.toNat, result.isLt⟩

theorem openingRegisterAdd_eq (acc term : GoldWord) :
    openingRegisterAdd acc term = NativeGoldArithmetic.add acc term :=
  Fin.ext (accumulateRegister_toNat acc term)

/-- The full result of the worker's unsigned 64-by-64 multiply. -/
def openingWideRegister (coefficient column : GoldWord) : BitVec 128 :=
  BitVec.ofNat 128 coefficient.val * BitVec.ofNat 128 column.val

theorem openingWideRegister_toNat (coefficient column : GoldWord) :
    (openingWideRegister coefficient column).toNat =
      (NativeGoldArithmetic.mulWide coefficient column).val := by
  have widen : 2 ^ 64 < 2 ^ 128 := by decide
  have c : coefficient.val < 2 ^ 128 := coefficient.isLt.trans widen
  have x : column.val < 2 ^ 128 := column.isLt.trans widen
  simp only [openingWideRegister, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt c, Nat.mod_eq_of_lt x]
  exact Nat.mod_eq_of_lt (NativeGoldArithmetic.mulWide coefficient column).isLt

/-- Reduction reads RAX and the two halves of RDX in the multiply result. -/
theorem openingWideRegister_parts (coefficient column : GoldWord) :
    let wide := openingWideRegister coefficient column
    let model := NativeGoldArithmetic.mulWide coefficient column
    (wide.truncate 64).toNat = NativeGoldArithmetic.low model ∧
      ((wide >>> (64 : ℕ)).truncate 32).toNat = NativeGoldArithmetic.highLow model ∧
      (wide >>> (96 : ℕ)).toNat = NativeGoldArithmetic.highHigh model := by
  dsimp only
  have value := openingWideRegister_toNat coefficient column
  have twoPowers : (2 : ℕ)^64 * 2^32 = 2^96 := by rw [← Nat.pow_add]
  refine ⟨?_, ?_, ?_⟩
  · change (openingWideRegister coefficient column).toNat % 2^64 = _
    rw [value]
    rfl
  · change ((openingWideRegister coefficient column) >>> (64 : ℕ)).toNat % 2^32 = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, value]
    rfl
  · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, value]
    unfold NativeGoldArithmetic.highHigh
    rw [Nat.div_div_eq_div_mul]
    change _ / 2^96 = _ / (2^64 * 2^32)
    rw [twoPowers]

def reduceRegisterParts {w : ℕ} (lo hiLo hiHi modulus correction : BitVec w) : BitVec w × BitVec w :=
  let difference := lo - hiHi
  let selected := if lo < hiHi then difference + modulus else difference
  let term := hiLo * correction
  let total := selected + term
  (total, if total < selected then correction else 0)

def reduceRegisters {w : ℕ} (lo hiLo hiHi modulus correction : BitVec w) : BitVec w :=
  let parts := reduceRegisterParts lo hiLo hiHi modulus correction
  parts.1 + parts.2

def reduceRegisterValues (bound lo hiLo hiHi modulus correction : ℕ) : ℕ :=
  let difference := (bound - hiHi + lo) % bound
  let selected := if lo < hiHi then (difference + modulus) % bound else difference
  let term := (hiLo * correction) % bound
  let total := selected + term
  (total % bound + if bound ≤ total then correction else 0) % bound

private theorem reduceRegisters_toNat {w : ℕ} (lo hiLo hiHi modulus correction : BitVec w) :
    (reduceRegisters lo hiLo hiHi modulus correction).toNat =
      reduceRegisterValues (2 ^ w) lo.toNat hiLo.toNat hiHi.toNat modulus.toNat correction.toNat := by
  dsimp only [reduceRegisters, reduceRegisterParts, reduceRegisterValues]
  simp only [registerAdd_carry]
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.lt_def, apply_ite BitVec.toNat]
  rfl

private theorem reduceRegisters_of_values {w : ℕ} (lo hiLo hiHi modulus correction : BitVec w)
    {a b c p eps : ℕ} (ha : lo.toNat = a) (hb : hiLo.toNat = b) (hc : hiHi.toNat = c)
    (hp : modulus.toNat = p) (he : correction.toNat = eps) :
    (reduceRegisters lo hiLo hiHi modulus correction).toNat = reduceRegisterValues (2^w) a b c p eps := by
  rw [reduceRegisters_toNat, ha, hb, hc, hp, he]

/-- With the measured limb bounds, the register reducer implements the
Goldilocks reduction of the wide product. -/
theorem reduceRegisterValues_eq (model : NativeGoldArithmetic.WideWord)
    (lowProduct : NativeGoldArithmetic.highLow model * epsilon < NativeFieldRepresentation.wordModulus)
    (highFits : NativeGoldArithmetic.highHigh model ≤ NativeFieldRepresentation.wordModulus) :
    reduceRegisterValues NativeFieldRepresentation.wordModulus
      (NativeGoldArithmetic.low model) (NativeGoldArithmetic.highLow model) (NativeGoldArithmetic.highHigh model)
      goldilocksModulus epsilon = NativeGoldArithmetic.reduceRaw model := by
  have difference : NativeFieldRepresentation.wordModulus - NativeGoldArithmetic.highHigh model +
      NativeGoldArithmetic.low model =
      NativeGoldArithmetic.low model + NativeFieldRepresentation.wordModulus - NativeGoldArithmetic.highHigh model := by
    omega
  have agrees : reduceRegisterValues NativeFieldRepresentation.wordModulus
      (NativeGoldArithmetic.low model) (NativeGoldArithmetic.highLow model) (NativeGoldArithmetic.highHigh model)
      goldilocksModulus epsilon = NativeGoldArithmetic.openingReduce model := by
    dsimp only [reduceRegisterValues, NativeGoldArithmetic.openingReduce]
    rw [Nat.mod_eq_of_lt lowProduct, difference]
  exact agrees.trans (NativeGoldArithmetic.openingReduce_eq model)

/-- Register reduction agrees with the wide-word model whenever its three
input registers hold the corresponding limbs. -/
theorem reduceRegisters_eq (model : NativeGoldArithmetic.WideWord)
    (lo hiLo hiHi modulus correction : BitVec 64)
    (a : lo.toNat = NativeGoldArithmetic.low model)
    (b : hiLo.toNat = NativeGoldArithmetic.highLow model)
    (c : hiHi.toNat = NativeGoldArithmetic.highHigh model)
    (p : modulus.toNat = goldilocksModulus) (eps : correction.toNat = epsilon)
    (lowProduct : NativeGoldArithmetic.highLow model * epsilon < NativeFieldRepresentation.wordModulus)
    (highFits : NativeGoldArithmetic.highHigh model ≤ NativeFieldRepresentation.wordModulus) :
    (reduceRegisters lo hiLo hiHi modulus correction).toNat = NativeGoldArithmetic.reduceRaw model := by
  have width : 2^64 = NativeFieldRepresentation.wordModulus := by decide
  have transport := congrArg (fun bound => reduceRegisterValues bound
    (NativeGoldArithmetic.low model) (NativeGoldArithmetic.highLow model) (NativeGoldArithmetic.highHigh model)
    goldilocksModulus epsilon) width
  exact (reduceRegisters_of_values lo hiLo hiHi modulus correction a b c p eps).trans
    (transport.trans (reduceRegisterValues_eq model lowProduct highFits))

def reduceWideRegisterParts (wide : BitVec 128) : BitVec 64 × BitVec 64 :=
  reduceRegisterParts (wide.truncate 64)
    (BitVec.ofNat 64 ((wide >>> (64 : ℕ)).truncate 32).toNat)
    (BitVec.ofNat 64 (wide >>> (96 : ℕ)).toNat)
    (BitVec.ofNat 64 goldilocksModulus) (BitVec.ofNat 64 epsilon)

def reduceWideRegister (wide : BitVec 128) : BitVec 64 :=
  let parts := reduceWideRegisterParts wide
  parts.1 + parts.2

private theorem wideRegisterHighLow (wide : BitVec 128) :
    (BitVec.ofNat 64 ((wide >>> (64 : ℕ)).truncate 32).toNat).toNat =
      NativeGoldArithmetic.highLow wide.toFin := by
  have bound : ((wide >>> (64 : ℕ)).truncate 32).toNat < 2^32 := BitVec.isLt _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bound.trans (by decide : 2^32 < 2^64))]
  change (wide >>> (64 : ℕ)).toNat % 2^32 = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem wideRegisterHighHigh_lt (wide : BitVec 128) :
    (wide >>> (96 : ℕ)).toNat < 2^32 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have bound := wide.isLt
  omega

private theorem wideRegisterHighHigh (wide : BitVec 128) :
    (BitVec.ofNat 64 (wide >>> (96 : ℕ)).toNat).toNat = NativeGoldArithmetic.highHigh wide.toFin := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((wideRegisterHighHigh_lt wide).trans (by decide : 2^32 < 2^64)),
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold NativeGoldArithmetic.highHigh
  rw [Nat.div_div_eq_div_mul]
  change wide.toNat / 2^96 = wide.toNat / (2^64 * 2^32)
  rw [← Nat.pow_add]

private theorem wideRegisterProductBound (wide : BitVec 128) :
    NativeGoldArithmetic.highLow wide.toFin * epsilon < NativeFieldRepresentation.wordModulus := by
  have lowBound : NativeGoldArithmetic.highLow wide.toFin < 2^32 :=
    Nat.mod_lt _ (by decide : 0 < 2^32)
  unfold NativeFieldRepresentation.wordModulus epsilon
  omega

private theorem wideRegisterHighBound (wide : BitVec 128) :
    NativeGoldArithmetic.highHigh wide.toFin ≤ NativeFieldRepresentation.wordModulus := by
  have fits : (BitVec.ofNat 64 (wide >>> (96 : ℕ)).toNat).toNat < 2^32 := by
    rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ((wideRegisterHighHigh_lt wide).trans (by decide : 2^32 < 2^64))]
    exact wideRegisterHighHigh_lt wide
  rw [wideRegisterHighHigh wide] at fits
  unfold NativeFieldRepresentation.wordModulus
  omega

theorem reduceWideRegister_toNat (wide : BitVec 128) :
    (reduceWideRegister wide).toNat = NativeGoldArithmetic.reduceRaw wide.toFin :=
  reduceRegisters_eq wide.toFin (wide.truncate 64)
    (BitVec.ofNat 64 ((wide >>> (64 : ℕ)).truncate 32).toNat)
    (BitVec.ofNat 64 (wide >>> (96 : ℕ)).toNat)
    (BitVec.ofNat 64 goldilocksModulus) (BitVec.ofNat 64 epsilon)
    rfl (wideRegisterHighLow wide) (wideRegisterHighHigh wide)
    (Nat.mod_eq_of_lt (by decide : goldilocksModulus < 2^64))
    (Nat.mod_eq_of_lt (by decide : epsilon < 2^64))
    (wideRegisterProductBound wide) (wideRegisterHighBound wide)

theorem reduceWideRegister_toFin (wide : BitVec 128) :
    (⟨(reduceWideRegister wide).toNat, (reduceWideRegister wide).isLt⟩ : GoldWord) =
      NativeGoldArithmetic.reduce wide.toFin := by
  apply Fin.ext
  exact reduceWideRegister_toNat wide

def openingRegisterProduct (coefficient column : GoldWord) : GoldWord :=
  let reduced := reduceWideRegister (openingWideRegister coefficient column)
  ⟨reduced.toNat, reduced.isLt⟩

theorem openingRegisterProduct_eq (coefficient column : GoldWord) :
    openingRegisterProduct coefficient column = NativeGoldArithmetic.mul coefficient column := by
  have wide : (openingWideRegister coefficient column).toFin =
      NativeGoldArithmetic.mulWide coefficient column := Fin.ext (openingWideRegister_toNat coefficient column)
  exact (reduceWideRegister_toFin (openingWideRegister coefficient column)).trans
    (congrArg NativeGoldArithmetic.reduce wide)

/-- The inlined loop adds the product correction to the accumulator before
adding the low product word. The first carry compares the wrapped result
with the original accumulator. -/
def accumulateRegisterParts {w : ℕ} (acc low carryWord correction : BitVec w) : BitVec w :=
  let wrapped := (carryWord + acc) + low
  let corrected := wrapped + if wrapped < acc then correction else 0
  corrected + if corrected < wrapped then correction else 0

theorem accumulateRegisterParts_eq {w : ℕ} (acc low carryWord correction : BitVec w) :
    accumulateRegisterParts acc low carryWord correction = accumulateRegister acc (low + carryWord) correction := by
  have reorder : (carryWord + acc) + low = acc + (low + carryWord) := by
    rw [BitVec.add_comm carryWord acc, BitVec.add_assoc, BitVec.add_comm carryWord low]
  dsimp only [accumulateRegisterParts, accumulateRegister]
  rw [reorder]

private theorem accumulateRegisterParts_word (acc : GoldWord) (parts : BitVec 64 × BitVec 64) :
    (⟨(accumulateRegisterParts ⟨acc⟩ parts.1 parts.2 (BitVec.ofNat 64 epsilon)).toNat,
      (accumulateRegisterParts ⟨acc⟩ parts.1 parts.2 (BitVec.ofNat 64 epsilon)).isLt⟩ : GoldWord) =
      openingRegisterAdd acc ⟨(parts.1 + parts.2).toNat, (parts.1 + parts.2).isLt⟩ := by
  apply Fin.ext
  have same := accumulateRegisterParts_eq ⟨acc⟩ parts.1 parts.2 (BitVec.ofNat 64 epsilon)
  exact congrArg BitVec.toNat same

def openingFusedRegister (acc coefficient column : GoldWord) : GoldWord :=
  let parts := reduceWideRegisterParts (openingWideRegister coefficient column)
  let result := accumulateRegisterParts ⟨acc⟩ parts.1 parts.2 (BitVec.ofNat 64 epsilon)
  ⟨result.toNat, result.isLt⟩

theorem openingFusedRegister_eq (acc coefficient column : GoldWord) :
    openingFusedRegister acc coefficient column =
      openingRegisterAdd acc (openingRegisterProduct coefficient column) := by
  exact accumulateRegisterParts_word acc (reduceWideRegisterParts (openingWideRegister coefficient column))

/-- Fold the addressed coefficient and payload words with the arithmetic
modeled from the compiled single-opening worker. -/
def openingDot (rows block : ℕ) (weights values : List GoldWord) (lane component : ℕ) : GoldWord :=
  (List.ofFn (fun row : Fin rows =>
    (weights[lane*rows+row.val]?.getD 0, values[row.val*block+component]?.getD 0))).foldl
    (fun acc pair => openingFusedRegister acc pair.1 pair.2) 0

theorem openingDot_eq (rows block : ℕ) (weights values : List GoldWord) (lane component : ℕ) :
    openingDot rows block weights values lane component = dot rows block weights values lane component := by
  simp only [openingDot, dot, NativeGoldArithmetic.sum, openingFusedRegister_eq,
    openingRegisterAdd_eq, openingRegisterProduct_eq]
  rw [← List.foldl_map, List.map_ofFn]
  rfl

private theorem conditionalCorrection_toNat {w : ℕ} (x threshold correction : BitVec w)
    (complement : threshold.toNat + correction.toNat + 1 = 2 ^ w) :
    (if x ≤ threshold then x else x + correction).toNat =
      if x.toNat ≤ threshold.toNat then x.toNat else x.toNat - (threshold.toNat + 1) := by
  by_cases small : x ≤ threshold
  · simp only [ite_eq_left small, ite_eq_left (BitVec.le_def.mp small)]
  · have above : ¬ x.toNat ≤ threshold.toNat := fun h => small (BitVec.le_def.mpr h)
    have carry : 2 ^ w ≤ x.toNat + correction.toNat := by omega
    have bound := x.isLt
    have correctionBound := correction.isLt
    simp only [ite_eq_right small, ite_eq_right above, BitVec.toNat_add]
    rw [Nat.mod_eq_sub_mod carry, Nat.mod_eq_of_lt (by omega)]
    omega

/-- Unsigned compare and conditional wrapping add in the response check.
The threshold and correction are the instruction immediates. -/
def compareRegister (x : BitVec 64) : BitVec 64 :=
  if x ≤ BitVec.ofNat 64 (NativeFields.goldilocksModulus - 1) then x
  else x + BitVec.ofNat 64 NativeGoldArithmetic.epsilon

theorem compareRegister_toNat (x : BitVec 64) :
    (compareRegister x).toNat = goldCanonical ⟨x.toNat, x.isLt⟩ := by
  have p : goldilocksModulus - 1 < 2 ^ 64 := by decide
  have e : epsilon < 2 ^ 64 := by decide
  have complement : goldilocksModulus - 1 + epsilon + 1 = 2 ^ 64 := by decide
  have cutoff : goldilocksModulus - 1 + 1 = goldilocksModulus := by decide
  unfold compareRegister
  rw [conditionalCorrection_toNat]
  · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt p, cutoff, goldCanonical]
    split_ifs <;> omega
  · simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt p, Nat.mod_eq_of_lt e] using complement

theorem compareRegister_eq_iff (x y : GoldWord) :
    compareRegister ⟨x⟩ = compareRegister ⟨y⟩ ↔ goldCanonical x = goldCanonical y := by
  simpa only [compareRegister_toNat, BitVec.toNat_ofFin] using
    (BitVec.toNat_inj (x := compareRegister ⟨x⟩) (y := compareRegister ⟨y⟩)).symm

/-- Compare both compiled dot products at their shared encoded address, in
the worker's random-then-structured order. -/
def openingCoordinate (geometry : Geometry) (random structured test evaluation values : List GoldWord)
    (index lane component : ℕ) : Bool :=
  let address := lane*geometry.stride+index*geometry.blockWidth+component
  let compare := fun weights response =>
    decide (compareRegister ⟨openingDot geometry.rows geometry.blockWidth weights values lane component⟩ =
      compareRegister ⟨response[address]?.getD 0⟩)
  compare random test && compare structured evaluation

theorem openingCoordinate_eq (geometry : Geometry) (random structured test evaluation values : List GoldWord)
    (index lane component : ℕ) :
    openingCoordinate geometry random structured test evaluation values index lane component =
      coordinate geometry random structured test evaluation values index lane component := by
  simp only [openingCoordinate, openingDot_eq, compareRegister_eq_iff, coordinate, equal]

def openingCheck (geometry : Geometry) (width : ℕ) (random structured test evaluation values : List GoldWord)
    (index : ℕ) : Bool :=
  (List.range width).all (fun lane => (List.range geometry.blockWidth).all
    (fun component => openingCoordinate geometry random structured test evaluation values index lane component))

theorem openingCheck_eq (geometry : Geometry) (width : ℕ) (random structured test evaluation values : List GoldWord)
    (index : ℕ) :
    openingCheck geometry width random structured test evaluation values index =
      check geometry width random structured test evaluation values index := by
  simp only [openingCheck, check, openingCoordinate_eq]

/-- These are the existing checked prefix's array preconditions, not additional
verifier inputs or code/response correctness certificates. -/
def Shape (geometry : Geometry) (width index : ℕ) (random structured test evaluation values : List GoldWord) : Prop :=
  geometry.stride = geometry.blocks*geometry.blockWidth ∧ index < geometry.blocks ∧
    random.length = width*geometry.rows ∧ structured.length = width*geometry.rows ∧
    test.length = width*geometry.stride ∧ evaluation.length = width*geometry.stride ∧
    values.length = geometry.rows*geometry.blockWidth

theorem equal_iff (left right : GoldWord) : equal left right = true ↔ goldValue left = goldValue right := by
  rw [equal,decide_eq_true_eq,← NativeFieldRepresentation.goldValue_eq_iff]

/-- Successful native preconditions put all weight/payload/response accesses
in bounds; the totalization cannot alter an actual checked coordinate. -/
theorem addresses (geometry : Geometry) (width index : ℕ) (random structured test evaluation values : List GoldWord)
    (shape : Shape geometry width index random structured test evaluation values)
    (lane : Fin width) (component : Fin geometry.blockWidth) (row : Fin geometry.rows) :
    lane.val*geometry.rows+row.val < random.length ∧
      lane.val*geometry.rows+row.val < structured.length ∧
      row.val*geometry.blockWidth+component.val < values.length ∧
      lane.val*geometry.stride+index*geometry.blockWidth+component.val < test.length ∧
      lane.val*geometry.stride+index*geometry.blockWidth+component.val < evaluation.length := by
  obtain ⟨stride,bound,rSize,sSize,tSize,eSize,vSize⟩ := shape
  have l := lane.isLt
  have c := component.isLt
  have r := row.isLt
  have weight : lane.val*geometry.rows+row.val < width*geometry.rows := by nlinarith
  have payload : row.val*geometry.blockWidth+component.val < geometry.rows*geometry.blockWidth := by nlinarith
  have response : lane.val*geometry.stride+index*geometry.blockWidth+component.val < width*geometry.stride := by
    have within : index*geometry.blockWidth+component.val < geometry.stride := by rw [stride]; nlinarith
    nlinarith
  exact ⟨by rw [rSize]; exact weight,by rw [sSize]; exact weight,by rw [vSize]; exact payload,
    by rw [tSize]; exact response,by rw [eSize]; exact response⟩

/-- The index computation emitted as a word multiplication and addition. -/
def offsetRegister (index stride : ℕ) (offset : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 index * BitVec.ofNat 64 stride + offset

theorem offsetRegister_toNat (index stride : ℕ) (offset : BitVec 64)
    (fits : index*stride+offset.toNat < 2^64) :
    (offsetRegister index stride offset).toNat = index*stride+offset.toNat := by
  simp only [offsetRegister, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [← Nat.mul_mod, Nat.mod_eq_of_lt (by omega : index*stride < 2^64)]
  exact Nat.mod_eq_of_lt fits

/-- The three effective word offsets used by the two dot products and the
encoded response comparisons. -/
def openingOffsets (geometry : Geometry) (index lane component row : ℕ) :
    BitVec 64 × BitVec 64 × BitVec 64 :=
  (offsetRegister lane geometry.rows (BitVec.ofNat 64 row),
   offsetRegister row geometry.blockWidth (BitVec.ofNat 64 component),
   offsetRegister lane geometry.stride (offsetRegister index geometry.blockWidth (BitVec.ofNat 64 component)))

/-- A live coordinate in a shaped opening uses the modeled word offsets.
The length bounds are those of the allocated buffers. -/
theorem openingOffsets_exact (geometry : Geometry) (width index : ℕ)
    (random structured test evaluation values : List GoldWord)
    (shape : Shape geometry width index random structured test evaluation values)
    (randomFits : random.length ≤ 2^64) (valueFits : values.length ≤ 2^64) (testFits : test.length ≤ 2^64)
    (lane : Fin width) (component : Fin geometry.blockWidth) (row : Fin geometry.rows) :
    let offsets := openingOffsets geometry index lane.val component.val row.val
    offsets.1.toNat = lane.val*geometry.rows+row.val ∧
      offsets.2.1.toNat = row.val*geometry.blockWidth+component.val ∧
      offsets.2.2.toNat = lane.val*geometry.stride+index*geometry.blockWidth+component.val := by
  obtain ⟨weight, _, payload, response, _⟩ :=
    addresses geometry width index random structured test evaluation values shape lane component row
  have weightFits := weight.trans_le randomFits
  have payloadFits := payload.trans_le valueFits
  have responseFits := response.trans_le testFits
  have rowFits : row.val < 2^64 := by omega
  have componentFits : component.val < 2^64 := by omega
  have rowWord : (BitVec.ofNat 64 row.val).toNat = row.val := Nat.mod_eq_of_lt rowFits
  have componentWord : (BitVec.ofNat 64 component.val).toNat = component.val := Nat.mod_eq_of_lt componentFits
  have withinBlock : (offsetRegister index geometry.blockWidth (BitVec.ofNat 64 component.val)).toNat =
      index*geometry.blockWidth+component.val := by
    have fits : index*geometry.blockWidth+(BitVec.ofNat 64 component.val).toNat < 2^64 := by
      rw [componentWord]
      omega
    exact (offsetRegister_toNat _ _ _ fits).trans (congrArg (fun x => index*geometry.blockWidth+x) componentWord)
  simp only [openingOffsets]
  refine ⟨?_, ?_, ?_⟩
  · have fits : lane.val*geometry.rows+(BitVec.ofNat 64 row.val).toNat < 2^64 := rowWord.symm ▸ weightFits
    exact (offsetRegister_toNat _ _ _ fits).trans (congrArg (fun x => lane.val*geometry.rows+x) rowWord)
  · have fits : row.val*geometry.blockWidth+(BitVec.ofNat 64 component.val).toNat < 2^64 :=
      componentWord.symm ▸ payloadFits
    exact (offsetRegister_toNat _ _ _ fits).trans (congrArg (fun x => row.val*geometry.blockWidth+x) componentWord)
  · have fits : lane.val*geometry.stride+
        (offsetRegister index geometry.blockWidth (BitVec.ofNat 64 component.val)).toNat < 2^64 := by
      rw [withinBlock, ← Nat.add_assoc]
      exact responseFits
    exact (offsetRegister_toNat _ _ _ fits).trans
      ((congrArg (fun x => lane.val*geometry.stride+x) withinBlock).trans (Nat.add_assoc _ _ _).symm)

/-- Load a coordinate's operands using the compiled word-index arithmetic. -/
def openingRegisterDot (geometry : Geometry) (weights values : List GoldWord)
    (index lane component : ℕ) : GoldWord :=
  (List.ofFn (fun row : Fin geometry.rows =>
    let offsets := openingOffsets geometry index lane component row.val
    (weights[offsets.1.toNat]?.getD 0, values[offsets.2.1.toNat]?.getD 0))).foldl
    (fun acc pair => openingFusedRegister acc pair.1 pair.2) 0

/-- Both operand loads select the same words as the verifier's dot
product, independently of which response's coefficient array is used. -/
theorem openingRegisterDot_eq (geometry : Geometry) (width index : ℕ)
    (random structured test evaluation values weights : List GoldWord)
    (shape : Shape geometry width index random structured test evaluation values)
    (randomFits : random.length ≤ 2^64) (valueFits : values.length ≤ 2^64) (testFits : test.length ≤ 2^64)
    (lane : Fin width) (component : Fin geometry.blockWidth) :
    openingRegisterDot geometry weights values index lane.val component.val =
      openingDot geometry.rows geometry.blockWidth weights values lane.val component.val := by
  have loads :
      (fun row : Fin geometry.rows =>
        let offsets := openingOffsets geometry index lane.val component.val row.val
        (weights[offsets.1.toNat]?.getD 0, values[offsets.2.1.toNat]?.getD 0)) =
      (fun row : Fin geometry.rows =>
        (weights[lane.val*geometry.rows+row.val]?.getD 0,
         values[row.val*geometry.blockWidth+component.val]?.getD 0)) := by
    funext row
    obtain ⟨weight, payload, _⟩ := openingOffsets_exact geometry width index random structured test evaluation
      values shape randomFits valueFits testFits lane component row
    dsimp only
    rw [weight, payload]
  simp only [openingRegisterDot, openingDot, loads]

/-- The response comparison uses the register-computed address and performs
the random comparison before the structured comparison. -/
def openingRegisterCoordinate (geometry : Geometry) (random structured test evaluation values : List GoldWord)
    (index lane component : ℕ) : Bool :=
  let address := (openingOffsets geometry index lane component 0).2.2.toNat
  let compare := fun weights response =>
    decide (compareRegister ⟨openingRegisterDot geometry weights values index lane component⟩ =
      compareRegister ⟨response[address]?.getD 0⟩)
  compare random test && compare structured evaluation

theorem openingRegisterCoordinate_eq (geometry : Geometry) (width index : ℕ)
    (random structured test evaluation values : List GoldWord)
    (shape : Shape geometry width index random structured test evaluation values)
    (rowsPositive : 0 < geometry.rows)
    (randomFits : random.length ≤ 2^64) (valueFits : values.length ≤ 2^64) (testFits : test.length ≤ 2^64)
    (lane : Fin width) (component : Fin geometry.blockWidth) :
    openingRegisterCoordinate geometry random structured test evaluation values index lane.val component.val =
      coordinate geometry random structured test evaluation values index lane.val component.val := by
  have address := (openingOffsets_exact geometry width index random structured test evaluation values
    shape randomFits valueFits testFits lane component ⟨0, rowsPositive⟩).2.2
  calc
    openingRegisterCoordinate geometry random structured test evaluation values index lane.val component.val =
        openingCoordinate geometry random structured test evaluation values index lane.val component.val := by
      simp only [openingRegisterCoordinate, openingCoordinate, address, openingRegisterDot_eq geometry width index
        random structured test evaluation values _ shape randomFits valueFits testFits lane component]
    _ = _ := openingCoordinate_eq geometry random structured test evaluation values index lane.val component.val

def openingRegisterCheck (geometry : Geometry) (width : ℕ)
    (random structured test evaluation values : List GoldWord) (index : ℕ) : Bool :=
  (List.range width).all (fun lane => (List.range geometry.blockWidth).all
    (fun component => openingRegisterCoordinate geometry random structured test evaluation values index lane component))

theorem openingRegisterCheck_eq (geometry : Geometry) (width index : ℕ)
    (random structured test evaluation values : List GoldWord)
    (shape : Shape geometry width index random structured test evaluation values)
    (rowsPositive : 0 < geometry.rows)
    (randomFits : random.length ≤ 2^64) (valueFits : values.length ≤ 2^64) (testFits : test.length ≤ 2^64) :
    openingRegisterCheck geometry width random structured test evaluation values index =
      check geometry width random structured test evaluation values index := by
  apply Bool.eq_iff_iff.mpr
  simp only [openingRegisterCheck, check, List.all_eq_true, List.mem_range]
  have same (lane component : ℕ) (l : lane < width) (c : component < geometry.blockWidth) :=
    openingRegisterCoordinate_eq geometry width index random structured test evaluation values shape
      rowsPositive randomFits valueFits testFits ⟨lane, l⟩ ⟨component, c⟩
  exact ⟨fun h l hl c hc => (same l c hl hc).symm.trans (h l hl c hc),
    fun h l hl c hc => (same l c hl hc).trans (h l hl c hc)⟩

noncomputable section
open scoped BigOperators

def view (words : List GoldWord) (index : ℕ) : Goldilocks := goldValue (words[index]?.getD 0)

theorem dot_value (rows block : ℕ) (weights values : List GoldWord) (lane coordinate : ℕ) :
    goldValue (dot rows block weights values lane coordinate) =
      ∑ row : Fin rows, view weights (lane*rows+row.val)*view values (row.val*block+coordinate) := by
  simp only [dot,NativeGoldArithmetic.sum_value,List.map_ofFn,Function.comp_def,NativeGoldArithmetic.mul_value,List.sum_ofFn,view]

theorem check_iff (geometry : Geometry) (width : ℕ) (random structured test evaluation values : List GoldWord)
    (index : ℕ) : check geometry width random structured test evaluation values index = true ↔
    ∀ lane < width, ∀ component < geometry.blockWidth,
      (∑ row : Fin geometry.rows, view random (lane*geometry.rows+row.val)*view values (row.val*geometry.blockWidth+component)) =
        view test (lane*geometry.stride+index*geometry.blockWidth+component) ∧
      (∑ row : Fin geometry.rows, view structured (lane*geometry.rows+row.val)*view values (row.val*geometry.blockWidth+component)) =
        view evaluation (lane*geometry.stride+index*geometry.blockWidth+component) := by
  simp only [check,List.all_eq_true,List.mem_range,coordinate,Bool.and_eq_true,equal_iff,dot_value,view]

/-- The raw arithmetic gives exactly the existing semantic native-layout dot. -/
theorem dot_layout (width rows block : ℕ) (weights values : List GoldWord)
    (lane : Fin width) (component : Fin block) :
    goldValue (dot rows block weights values lane.val component.val) = NativeColumnLayout.dot
      (fun address : Fin (width*rows) => view weights address.val)
      (fun address : Fin (rows*block) => view values address.val) lane component := by
  rw [dot_value,NativeColumnLayout.dot_eq_sum]
  simp only [NativeColumnLayout.weight_address,NativeColumnLayout.payload_address]

end
end FormalProof4FHE.HasteBoots.NativeGoldColumnChecks
