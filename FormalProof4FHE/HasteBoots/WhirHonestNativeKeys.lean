module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeRegistry

@[expose] public section
/-! Width-four plain WHIR at 11 variables, with four symbols per leaf.
The public key group is independent of the private coefficient and borrow groups. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeKeys
open InputIndexedOracle NativeTranscript
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativePhysical (ntt)
open WhirHonestNativeSources (mask nonce)
open WhirHonestNativeRegistry (smallRows keyRoots)
open WhirHonestTree (root digest)
open WhirMultiProof (Descriptor plain bound)
open WhirJointSource (Values)
open WhirPbsRows (Ciphertext Acc)
open WhirCosetEvaluation (value)
open WhirClaimWords (word)
noncomputable section

def atPoint (b : Fin (2^11)) (j : Fin 4) :=
  WhirDomain.shrink NativeNTTRoots.goldilocksTop 19 ^
    ConcreteNTTBitReverse.word 13 (WhirFoldTransfer.layout 11 2 (b,j)).val

def blocks {m : ℕ} (v : Values m) (i : ℕ) (j : Fin m) (k : Fin 4) :=
  word (value 11 (v j) (atPoint (Fin.ofNat _ i) k)) false

def tree (w : World) (rc : Digest) {m : ℕ} (v : Values m) :=
  root w (fun i => plain rc i) (blocks v) 11

def halves (v : Acc 1024) (k : ℕ) : Goldilocks :=
  v (decide (1024 ≤ k)) ⟨k%1024,by omega⟩

variable (t : Trusted) (x y : Ciphertext 728) (w : World) (lc rc : Digest)

def evaluationKey : Values 13 := fun i => halves (fun h => ntt (t.key.switching i h))

def coefficients : Values 15 := fun i k =>
  if h : i.val < 13 then smallRows t x y ⟨i.val,by omega⟩ k
  else if i.val = 13 then
    halves (CanonicalKeySwitch.increment 5 t.key.switching (mask t x y)) k
  else nonce t x y k

def borrows : Values 12 := fun i => smallRows t x y ⟨13+i.val,by omega⟩

def desc (i : Fin 25) : Descriptor :=
  if h : i.val < 13 then ⟨tree w rc (coefficients t x y),⟨i.val,by omega⟩,15⟩
  else ⟨tree w rc (borrows t x y),⟨i.val-13,by omega⟩,12⟩

def commitments (i : Fin 25) := digest w (bound rc (desc t x y w rc i))

def switching (i : Fin 13) := digest w (bound rc
  ⟨tree w rc (evaluationKey t),⟨i.val,by omega⟩,13⟩)

/-- Keep the typed key, descriptor and contexts from the template.
Both arrays of key digests are recomputed on the given world. -/
def install : Trusted := { t with br := keyRoots t w lc, ks := switching t w rc }

theorem installed :
    let u := install t w lc rc
    u.key = t.key ∧ u.br = keyRoots u w lc ∧ u.ks = switching u w rc :=
  ⟨rfl,rfl,rfl⟩

theorem source (i : Fin 25) (k : ℕ) :
    (if h : i.val < 13 then coefficients t x y ⟨i.val,by omega⟩ k
      else borrows t x y ⟨i.val-13,by omega⟩ k) = smallRows t x y i k := by
  split
  · rename_i h
    unfold coefficients
    dsimp only
    rw [dite_eq_left h]
  · rename_i h
    unfold borrows
    have eq : (⟨13+(i.val-13),by omega⟩ : Fin 25) = i := Fin.ext (by dsimp; omega)
    exact congrArg (fun j => smallRows t x y j k) eq

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeKeys
