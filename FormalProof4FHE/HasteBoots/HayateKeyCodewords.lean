module
public import FormalProof4FHE.HasteBoots.HayateTreePage

@[expose] public section
/-!
# Base-field columns of public-key groups

Evaluate the Boolean rows over Goldilocks at the bit-reversed
domain points. The raw word is the canonical representative of
the result. The extension-field equality in the public-row check
then follows from preservation of the fold by the algebra map.
-/
namespace FormalProof4FHE.HasteBoots.HayateKeyCodewords

open NativeFields (Goldilocks goldilocksModulus)
open WhirMultiProof (Raw baseValue)
open WhirCosetEvaluation (value split_value)
open HayateBase (up)
open HayateProfiles (generator root)
open HayateCandidates (polynomial)
open HayateBundles (Code)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

def raw (x : Goldilocks) : Raw :=
  ⟨x.val,(ZMod.val_lt x).trans (by decide +kernel : goldilocksModulus < 2^64)⟩

theorem exact_word (x : Goldilocks) : baseValue (raw x) = x := ZMod.natCast_zmod_val x

abbrev Values := ℕ → Goldilocks
abbrev Rows (n : ℕ) := Fin n → Values

theorem scalar (d : ℕ) (a : Values) (x : Goldilocks) :
    up (value d a x) = value d (up ∘ a) (up x) := by
  induction d generalizing a x with
  | zero =>
    simp [value,WhirSharedSumcheck.dot,WhirBooleanRows.table]
  | succ d ih =>
    rw [split_value,split_value,ih,map_mul]
    have eq : up ∘ WhirSharedSumcheck.fold a x =
        WhirSharedSumcheck.fold (up ∘ a) (up x) := by
      funext i
      simp only [Function.comp_apply,WhirSharedSumcheck.fold,map_add,map_mul,map_sub]
    rw [eq]

def point (b i : ℕ) := generator b ^ ConcreteNTTBitReverse.word b i

def column {n : ℕ} (b d : ℕ) (rows : Rows n) (i : ℕ) : Fin n → Raw :=
  fun j => raw (value d (rows j) (point b i))

variable {b d n : ℕ} {agr : ℚ} (p : HayateFold.Params b 0 d agr) (rows : Rows n)

theorem evaluated (i : Fin (2^b)) (j : Fin n) :
    (polynomial d (up ∘ rows j)).eval ((Code.fromParams p).xs i) =
      up (baseValue (column b d rows i.val j)) := by
  rw [column,exact_word,scalar,HayateCandidates.encoded,point,map_pow]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateKeyCodewords
