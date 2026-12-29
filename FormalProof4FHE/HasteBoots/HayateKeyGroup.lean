module
public import FormalProof4FHE.HasteBoots.HayateKeyCodewords
public import FormalProof4FHE.HasteBoots.HayateHashList

@[expose] public section
/-!
# Grouped key preprocessing

Compute one tree from all rows of the group. The commitment for
each table is the digest of its descriptor with the same tree,
context and group size, and that table's own slot.
-/
namespace FormalProof4FHE.HasteBoots.HayateKeyGroup

open InputIndexedOracle (World Input)
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirMultiProof (Cache Descriptor)
open HayateHashProgram (value trace Fits Loaded bind_value bind_trace bind_fit bind_loaded)
open HayateHashList (many)
open HayateKeyCodewords (Rows column)
open HayateTreePage (tree)
open HayateDigestLog (logged)
open HayateRoots (header)
open HayateSetupBytes (Roots)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

variable {n r : ℕ} (lift : Bool) (ctx : Digest) (size : r < 2^32)
    (b d : ℕ) (rows : Rows n)

def desc (t : Digest) (i : Fin r) : Descriptor :=
  ⟨t,⟨i.val,i.isLt.trans size⟩,⟨r,size⟩⟩

def names (t : Digest) := fun i => header lift ctx (desc size t i)

def root := tree lift ctx (column b d rows) b

def program : Program (Roots r) :=
  OracleProgram.bind (root lift ctx b d rows) (fun t => many (names lift ctx size t))

def cost (b r : ℕ) := (2^(b+1)-1)+r

theorem length (p : Descriptor) : (header lift ctx p).length ≤ 183 := by
  cases lift
  · change (WhirMultiProof.bound ctx p).length ≤ _
    rw [WhirMultiProof.bound_length]
    decide +kernel
  change (WhirLiftCache.bound ctx p).length ≤ _
  rw [WhirLiftCache.bound]
  have first : WhirLiftCache.singleTag.length = 33 := by decide +kernel
  have other : WhirLiftCache.groupTag.length = 39 := by decide +kernel
  split <;> simp only [WhirLiftCache.single,WhirLiftCache.group,WhirLiftCache.prefixBytes,
    List.length_append,List.length_ofFn,TranscriptFrame.littleEndian_length,first,other] <;> decide

theorem separate (p : Descriptor) : ¬ HayateDomains.challenge (header lift ctx p) := by
  cases lift
  · exact HayateHashInputs.switchingGroup ctx p
  exact HayateHashInputs.binding ctx p

variable (w : World)

def digest := value w (root lift ctx b d rows)
def commits := value w (program lift ctx size b d rows)

theorem computed :
    digest lift ctx b d rows w =
      WhirHonestTree.root w (HayateBlocks.base lift ctx n).encode (column b d rows) b :=
  (WhirHonestRootProgram.computed w _ _ _).1

theorem count : (trace w (program lift ctx size b d rows)).length = cost b r := by
  rw [program,bind_trace,List.length_append,HayateHashList.length]
  exact congrArg (· + r) (WhirHonestRootProgram.computed w
    (HayateBlocks.base lift ctx n).encode (column b d rows) b).2

theorem fits {m : ℕ} (small : 183 ≤ m) (len : 88+n*8 ≤ m) :
    Fits w (program lift ctx size b d rows) m := by
  rw [program,bind_fit]
  exact ⟨HayateTreePage.fitsBase w m _ _ _ (by omega) len _,
    HayateHashList.fits _ _ _ (fun i => ⟨(length ..).trans small,separate _ _ _⟩)⟩

variable (db : Cache) (ok : Loaded w (program lift ctx size b d rows) (logged db))
include ok

theorem receipt (i : Fin r) :
    db (header lift ctx (desc size (digest lift ctx b d rows w) i)) =
      some (commits lift ctx size b d rows w i) := by
  rw [program,bind_loaded] at ok
  rw [commits,program,bind_value]
  exact HayateHashList.seen w _ _ ok.2 i

theorem loaded : Loaded w (root lift ctx b d rows) (logged db) :=
  ((bind_loaded ..).mp ok).1

end
end FormalProof4FHE.HasteBoots.HayateKeyGroup
