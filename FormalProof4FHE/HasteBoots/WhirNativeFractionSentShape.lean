module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionSentReady

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSentShape

open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open WhirGroupSlots (Row Blocks Table Accepted)
open WhirCacheAgreement (Commitments)
open WhirNativeFractionInstanceGroups (groups)
open WhirNativeFractionPathGroups (four pathOf)
open WhirNativeFractionPath (plan pathBound sizes bytes)
open WhirProofRounds (Opening)
open WhirProofProgram (Base)
open WhirHonestSiblings (Shape)
open WhirHonestTree (proof)
open WhirOpeningRows (Flat)
open WhirMultiProof (Quartic)
noncomputable section

def copies (h : ℕ) (xs : List ℕ) := (plan h xs).flatten.length

structure BaseCount (b : Base) (xs : List ℕ) : Prop where
  rows : ∀ i, (b.rows i).length = xs.length
  masks : b.masks.length = xs.length
  paths : b.paths.length = 4
  concat : b.paths.flatten.length = 4 * copies 15 xs
  single : b.maskPath.length = copies 15 xs

structure ExtCount {k : ℕ} (b : Opening k) (h : ℕ) (xs : List ℕ) : Prop where
  blocks : b.blocks.length = xs.length
  path : b.path.length = copies h xs

theorem base (w : World) (ctx : Digest) (c : Commitments) (t : Table)
    (a : Blocks) (m : Flat) (js : List ℕ) (ok : Accepted (groups c) t) :
    BaseCount (WhirHonestBase.opening w ctx t a m js) js := by
  refine ⟨fun i => List.length_map ..,List.length_map ..,?_,?_,?_⟩
  · rw [four w ctx c t a js ok,List.length_ofFn]
  · rw [four w ctx c t a js ok]
    have exact4 : List.ofFn (pathOf w ctx a js) = [pathOf w ctx a js 0,pathOf w ctx a js 1,
        pathOf w ctx a js 2,pathOf w ctx a js 3] := rfl
    rw [exact4]
    simp only [List.flatten_cons,List.flatten_nil,List.length_append,List.length_nil,
      pathOf,proof,bytes,copies]
    omega
  · exact bytes w 15 0 _ js

theorem ext {k : ℕ} (w : World) (ctx : Digest) (r h : ℕ)
    (data : ℕ → Fin (2^k) → Quartic) (js : List ℕ) :
    ExtCount (WhirHonestQueries.opening w ctx r h data js) h js :=
  ⟨List.length_map ..,bytes w h 0 _ js⟩


def payload (a b c d : List ℕ) :=
  256*a.length + 32 +
    64*(5*copies 15 a + copies 13 b + copies 12 c + copies 13 d) +
    256*(b.length+c.length) + 64*d.length

def Usable (h t : ℕ) (xs : List ℕ) := Shape h xs ∧ xs.length ≤ t

theorem room {a b c d : List ℕ} (ha : Usable 15 106 a) (hb : Usable 13 78 b)
    (hc : Usable 12 47 c) (hd : Usable 13 34 d) : payload a b c d ≤ 409184 := by
  have i : copies 15 a ≤ 870 := (pathBound (h := 14) ha.1 106 ha.2).trans_eq sizes.1.2
  have j : copies 13 b ≤ 518 := (pathBound (h := 12) hb.1 78 hb.2).trans_eq sizes.2.1.2
  have k : copies 12 c ≤ 299 := (pathBound (h := 11) hc.1 47 hc.2).trans_eq sizes.2.2.1.2
  have l : copies 13 d ≤ 268 := (pathBound (h := 12) hd.1 34 hd.2).trans_eq sizes.2.2.2.2
  have u := ha.2
  have v := hb.2
  have r := hc.2
  have s := hd.2
  unfold payload
  omega

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSentShape
