module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRows
public import FormalProof4FHE.HasteBoots.WhirHonestNativeTables

@[expose] public section
/-! Produce every base-field table entry and every quartic mask entry before folding. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeSymbols
open InputIndexedOracle
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirPulled (lift)
open WhirHonestNativeRows (Polys Stored point)
open WhirHonestNativeTables (Shape make)
open WhirHonestNativeFold (symbol)
open WhirHonestCompleteTables (src)
open WhirTableWire (layout)
open WhirTableRows (globalRow)
open WhirMultiProof (baseValue extValue)
open WhirClaimWords (encode decoded word)
open WhirAuxLinear (combine)
open WhirCosetEvaluation (value)
open WhirBooleanRows (table join)
open WhirLiftCache (Block)
noncomputable section

theorem weights (z : Goldilocks) (n i : ℕ) : lift (table z n i) = table (lift z) n i := by
  induction n generalizing i with
  | zero => simp [table]
  | succ n ih =>
    rw [table,table,join,join]
    split <;> simp only [map_mul,map_sub,map_pow,map_one,ih]

def atPoint (b : Fin (2^19)) (j : Fin 2) :=
  WhirDomain.shrink NativeNTTRoots.goldilocksTop 12 ^
    ConcreteNTTBitReverse.word 20 (WhirFoldTransfer.layout 19 1 (b,j)).val

def elem (p : ℕ → Goldilocks) (u : Fin 228 → Goldilocks) (z : Goldilocks) :=
  value 18 p z + z^(2^18) * combine u z

theorem mapped (p : ℕ → Goldilocks) (u : Fin 228 → Goldilocks) (z : Goldilocks) :
    lift (elem p u z) = symbol (lift ∘ p) (combine (lift ∘ u)) (lift z) := by
  simp only [elem,symbol,value,WhirSharedSumcheck.dot,combine,map_add,map_mul,map_pow,
    map_sum,weights,Function.comp_apply]

structure Source (r : ℕ) where
  rows : Fin r → ℕ → Goldilocks
  tails : Fin r → Fin 228 → Goldilocks
  mask : ℕ → K
  tail : Fin 228 → K
  pad : K
  pads : Fin r → K

variable {m r : ℕ} (a : Source r)

def polys : Polys r := ⟨a.mask,fun i => lift ∘ a.rows i,a.tail,fun i => lift ∘ a.tails i,
  a.pad,a.pads⟩

def block (b : ℕ) : Fin (2^19) := Fin.ofNat _ b
def mask (b : ℕ) : Block 4 1 := fun k j =>
  encode (symbol a.mask (combine a.tail) (point (block b) j)) (fun _ => false) k

theorem index (b : Fin (2^19)) : block b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)

theorem maskValue (b : Fin (2^19)) (j : Fin 2) :
    extValue (fun k => mask a b.val k j) = symbol a.mask (combine a.tail) (point b j) := by
  unfold mask
  rw [index]
  exact decoded ..

variable (s : Shape m r)
def pos (i : Fin m) (j : Fin (s.rows i)) : Fin r :=
  (finSigmaFinEquiv (n := s.rows) ⟨i,j⟩).cast s.total

def opened (i : Fin m) (b : ℕ) : Block (s.rows i) 1 := fun j k =>
  word (elem (a.rows (pos s i j)) (a.tails (pos s i j)) (atPoint (block b) k)) false

theorem read (i : Fin m) (j : Fin (s.rows i)) (b : Fin (2^19)) (k : Fin 2) :
    lift (baseValue (opened a s i b.val j k)) =
    symbol ((polys a).rows (pos s i j)) (combine ((polys a).tails (pos s i j))) (point b k) := by
  rw [opened,index,WhirClaimWords.value,mapped]
  rfl

theorem all (i : Fin r) : ∃ j k, pos s j k = i := by
  obtain ⟨⟨j,k⟩,h⟩ := (finSigmaFinEquiv (n := s.rows)).surjective (i.cast s.total.symm)
  refine ⟨j,k,?_⟩
  rw [pos,h]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeSymbols
