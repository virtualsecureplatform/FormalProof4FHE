module
public import FormalProof4FHE.HasteBoots.WhirHonestStaticWriter

@[expose] public section
/-! The stage header selects source rows and a bounded mask before
the challenge suffix. The same polynomials supply all main-domain
symbols and both DEEP evaluations, including at zero and repeated points. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestEncodedReader
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirJointSource (Values)
open WhirJointList (Bundle)
open WhirHonestCodeword (Bounded Word word Slots tails)
open WhirHonestDeep (deep)
open WhirHonestDeepFields (Fits)
open WhirStageWire (Batch)
open WhirStageReader (Spec resize read)
open WhirHonestWorldReader (reader)
noncomputable section

structure Data (r : ℕ) where
  rows : Values r
  mask : Bundle r
  bound : Bounded mask

abbrev Bank (r : ℕ) := Input → Data r

variable {p r t : ℕ} (d : Data r) (b : Batch r t)

def write : Batch r t :=
  {b with word := word d.rows d.mask
          deep := deep 18 b.alpha d.rows d.mask}

def Encoded := b.word = word d.rows d.mask ∧ b.deep = deep 18 b.alpha d.rows d.mask

theorem written : Encoded d (write d b) := ⟨rfl,rfl⟩

theorem fits (ok : Encoded d b) : Fits d.rows b :=
  WhirHonestDeepFields.necessary d.rows b d.mask ok.2

theorem recovered (slots : Slots) (ok : Encoded d b) : tails slots d.rows b.word = d.mask :=
  WhirHonestCodeword.recover slots d.rows b.word d.mask d.bound (by rw [ok.1]; intros; rfl)

theorem from_symbols (slots : Slots) (ok : Encoded d b) :
    WhirHonestSampledDeep.compute slots d.rows b.word b.alpha = b.deep := by
  rw [WhirHonestSampledDeep.computed,recovered d b slots ok,ok.2]

variable (cfg : Spec p r) (bank : Bank r)

def spec : Spec p r :=
  {cfg with base := fun xs => write (bank (xs.take cfg.headBytes)) (cfg.base xs)}

def Uses := ∀ xs, Encoded (bank (xs.take cfg.headBytes)) (cfg.base xs)

theorem uses : Uses (spec cfg bank) bank := fun _ => written _ _

theorem resized {q : ℕ} (h : p = q) (ok : Uses cfg bank) : Uses (resize cfg h) bank := by
  subst q
  exact ok

theorem retained (pr : Digest) (fuel : ℕ) (w : World) (ok : Uses cfg bank) :
    Uses (reader cfg pr fuel w) bank := fun xs => ok xs

theorem at_prefix (pr : Digest) (xs : Input) (ok : Uses cfg bank) :
    Encoded (bank (xs.take cfg.headBytes)) (read cfg pr xs) := ok xs

theorem challenges (xs : Input) :
    ((spec cfg bank).base xs).alpha = (cfg.base xs).alpha ∧
    ((spec cfg bank).base xs).beta = (cfg.base xs).beta ∧
    (spec cfg bank).gamma xs = cfg.gamma xs := ⟨rfl,rfl,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestEncodedReader
