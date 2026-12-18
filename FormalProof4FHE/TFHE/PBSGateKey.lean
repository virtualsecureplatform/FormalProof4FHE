module

public import FormalProof4FHE.TFHE.PBSStockGates
public import FormalProof4FHE.TFHE.PBSCipher

@[expose] public section

/-! Evaluation with precomputed stock TFHEpp tables. The low key bits
enter the TRGSW diagonal before taking the FFT. Gate evaluation has no
secret, randomness, plaintext, or separate diagonal among its inputs. -/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates

open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected

noncomputable section

abbrev SwitchRows :=
  Fin stock.ksRows → Fin (halfStep stock.ksBits) → LowVector stock

abbrev Spectra := Fin 6 → Bool → Packed

/-- The switch and TRGSW rows are stored most significant digit first.
The proof indexes the least significant digit by zero. -/
def rowIndex (z : Row stock) : Fin 6 :=
  ⟨(if z.1 then 3 else 0) + z.2.rev.val, by
    have hz : z.2.rev.val < 3 := z.2.rev.isLt
    split <;> omega⟩

def rowAt (j : Fin 6) : Row stock :=
  (decide (3 ≤ j.val), (⟨j.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin stock.levels).rev)

theorem rowAt_index : ∀ z, rowAt (rowIndex z) = z := by decide +kernel
theorem rowIndex_at : ∀ i, rowIndex (rowAt i) = i := by decide +kernel

/-- The dot product begins at the end of its list. The six physical
rows are visited in order, from mask digit zero to body digit two. -/
theorem row_order :
    (Engine.reversedRows stock).reverse.map rowIndex = List.finRange 6 := by decide +kernel

/-- The subset switching key has 394 × 7 × 2 low ciphertexts.
The bootstrapping key has 630 blocks of six rows and two columns,
each a transform with 512 complex lanes. -/
structure EvalKey where
  switching : Suffix → SwitchRows
  rotation : RoundIdx → Spectra

def packRows (rows : SwitchTable stock) : SwitchRows :=
  fun r m k => BitVec.ofInt 16 (rows r.rev m.val k)

def keyErrors (x : RowWords) : Errors stock
  | none => 0
  | some k => (x k).val

variable (t : Twiddles) (s : Setup stock) (r : RowWords)

/-- The same two tables serve every gate on a sampled pair. -/
def prepare : EvalKey where
  switching i := packRows (s.rows (keyErrors r) i)
  rotation i j b := t.machine.encode (bitColumn (selector (s.key i))
    (makeKey (t.library stock) s (keyErrors r) i) b (rowAt j))

def updateLow (a : High) (tab : SwitchRows) (k : Option RoundIdx)
    (prev : LowWord) (j : Fin stock.ksRows) : LowWord :=
  addRow prev (getDigit stock.ksBits a j) fun m =>
    if h : m < halfStep stock.ksBits then tab j ⟨m,h⟩ k else 0

/-- For a selected row, both signs index the two stored magnitudes.
The zero digit never reads a row. -/
theorem updateLow_eq (a : High) (rows : SwitchTable stock) (k : Option RoundIdx)
    (prev : LowWord) (j : Fin stock.ksRows) :
    updateLow a (packRows rows) k prev j = updateOne a rows k prev j := by
  have hd : |getDigit stock.ksBits a j| ≤ (halfStep stock.ksBits:ℤ) := by
    rw [← toInt_word a, getDigit_eq _ (by decide +kernel) (by decide +kernel)]
    exact_mod_cast signedDigit_le _ _ _ _
  rw [abs_le] at hd
  have hh : 0 < halfStep stock.ksBits := by decide +kernel
  have hp : (getDigit stock.ksBits a j).toNat - 1 < halfStep stock.ksBits := by omega
  have hn : (-(getDigit stock.ksBits a j)).toNat - 1 < halfStep stock.ksBits := by omega
  simp only [updateLow, updateOne, addRow, dite_eq_left hp, dite_eq_left hn, packRows]

def switchLow (prev : LowVector stock) (a : High) (tab : SwitchRows) : LowVector stock :=
  fun k => (List.finRange stock.ksRows).foldl (updateLow a tab k) (prev k)

theorem switchLow_eq (prev : LowVector stock) (a : High) (rows : SwitchTable stock) :
    switchLow prev a (packRows rows) = switchOne prev a rows := by
  have hu (k : Option RoundIdx) : updateLow a (packRows rows) k = updateOne a rows k :=
    funext fun v => funext fun j => updateLow_eq a rows k v j
  funext k
  rw [switchLow, switchOne, hu k]

/-- Transform only the digits during a call. The right operand of the
six-term dot product is already in packed frequency order. -/
def rotate (idx : LowWord) (old : Stored) (tab : Spectra) : Stored :=
  if idx.toNat = 0 then fun b j => ((BitVec.ofInt 32 (old b j)).toNat:ℤ) else
    let digits := fun z => t.machine.encode (Native.fields (p := stock) idx old z)
    let spectrum : Bool → Packed := fun b k => t.machine.dot
      (fun z => digits z k) (fun z => tab (rowIndex z) b k) (Engine.reversedRows stock)
    fun b j =>
      let prod := rawConvert (t.machine.decode (spectrum b) j)
      ((BitVec.ofInt 32 (old b j) + BitVec.ofInt 32 prod).toNat:ℤ)

theorem rotate_eq (idx : LowWord) (old : Stored) (i : RoundIdx) :
    rotate t idx old ((prepare t s r).rotation i) =
      Native.step (t.library stock) (s.key i) idx old
        (makeKey (t.library stock) s (keyErrors r) i) := by
  simp only [rotate, prepare, rowAt_index]
  rfl

/-- The evaluator takes one prepared key and two 1025-word ciphertexts. -/
def evaluate (g : Gate) (ek : EvalKey) (x y : Cipher) : Cipher :=
  let ct := Native.combine g x y
  let v := states (initialCipher admissible ct) (fun (i : Suffix) old =>
    switchLow old (ct (some (rear i))) (ek.switching i)) (switched stock)
  extractCipher (states (start v positive) (fun i old =>
    rotate t (maskIndex (v (some i))) old (ek.rotation i)) stock.n)

theorem evaluate_eq (g : Gate) (x y : Cipher) :
    evaluate t g (prepare t s r) x y =
      process (t.library stock) s admissible (Native.combine g x y) (keyErrors r) positive := by
  have hs (i : Suffix) (prev : LowVector stock) (a : High) :
      switchLow prev a ((prepare t s r).switching i) =
        switchOne prev a (s.rows (keyErrors r) i) := switchLow_eq _ _ _
  simp only [evaluate, process, hs, rotate_eq]

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates
