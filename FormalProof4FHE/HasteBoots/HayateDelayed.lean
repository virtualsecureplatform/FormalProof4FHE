module
public import FormalProof4FHE.HasteBoots.HayateReadout
public import FormalProof4FHE.HasteBoots.HayatePins

@[expose] public section
/-!
# Reading tables before the borrow digests appear

The direct transcript interposes setup keys between the first witness
tables and the borrow tables. One joint tree stores the witness tables
in order, omitting the keys. The first coefficient digest supplies the
tree and group size for every delayed slot. This construction watches
only already announced digests and their trees.
-/
namespace FormalProof4FHE.HasteBoots.HayateDelayed

open HayateTables (Layout)
open HayateInitial (Source)
open HayateDatabase (Probe)
open HayateBlocks (base matrix)
open HayateBase (up)
open HayateBundles (Matrix)
open WhirMultiProof (Descriptor Cache Collision baseValue)
open WhirTableRows (group localRow)
open WhirCacheAgreement (Extends)
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

structure Plan where
  early : ℕ
  keys : ℕ

def rotation : Plan := ⟨18,16⟩
def switching : Plan := ⟨14,13⟩

namespace Plan
variable {n b r : ℕ} {lift : Bool} (p : Plan) (a : Layout n)

def anchor (i : Fin n) : Fin n :=
  if i.val < p.early + p.keys then i else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

def replace (i : Fin n) (d : Descriptor) : Descriptor :=
  if i.val < p.early + p.keys then d else
    { d with slot := Fin.ofNat _ (i.val - p.keys) }

theorem tree (i : Fin n) (d : Descriptor) : (p.replace i d).tree = d.tree := by
  unfold replace
  split <;> rfl

def joined (d : Fin n → Descriptor) := ∀ i, p.replace i (d (p.anchor i)) = d i

def cover : Layout n := { a with commit := a.commit ∘ p.anchor }

def predict (db : Cache) (i : Fin n) :=
  p.replace i (a.tags (fun _ => db) i)

def rebuild (db : Cache) (d : Fin n → Descriptor) (b : ℕ) : Matrix (2^b) a.size :=
  if h : a.Good d then
    matrix a.lift a.ctx (a.flatten _ h 0 (fun _ => []) (fun _ => db)) b
  else 0

theorem covered (db : Cache) (d : Fin n → Descriptor) (b : ℕ) :
    rebuild (p.cover a) db d b = rebuild a db d b := by
  have iff : (p.cover a).Good d ↔ a.Good d := by
    constructor <;> intro h <;>
      exact ⟨h.nonempty,h.sizes,h.range,h.agree,h.distinct,h.full⟩
  unfold rebuild
  by_cases ok : a.Good d
  · rw [dite_eq_left (iff.mpr ok),dite_eq_left ok]
    rfl
  rw [dite_eq_right (mt iff.mp ok),dite_eq_right ok]
  rfl

theorem restore {s : Source lift b r} (q : s.Proof) (joint : p.joined q.desc)
    {old final : Cache} (le : Extends old final) (free : ¬ Collision final)
    {ix : List ℕ} (ok : q.check old ix) :
    rebuild (p.cover s.layout) final (p.predict (p.cover s.layout) final) b =
      s.layout.frozen (fun _ => final) b := by
  have eq := HayatePins.fixed q le free ok
  have tags : p.predict (p.cover s.layout) final = s.layout.tags (fun _ => final) := by
    funext i
    change p.replace i (s.layout.tags (fun _ => final) (p.anchor i)) = _
    rw [eq]
    exact joint i
  rw [tags,p.covered]
  rfl


theorem unchanged (old final : Cache) (safe : ¬ a.loss (fun _ => old) b final)
    (le : Extends old final) :
    rebuild a old (p.predict a old) b = rebuild a final (p.predict a final) b := by
  have eq : p.predict a old = p.predict a final := by
    funext i
    exact congrArg (p.replace i) (HayateRoots.unchanged _ _ _ _ _ _
      (fun e => safe ⟨i,e⟩) le)
  unfold rebuild
  rw [← eq]
  split
  · next h =>
      funext row j
      let i := (a.unpackRow row).1
      let e := base a.lift a.ctx (group (a.bind (p.predict a old)) h i).rows
      have hs := HayateRoots.stable a.lift a.ctx old (a.commit i) b final
        (fun z => safe ⟨i,z⟩) le e j
      have same : (p.predict a old i).tree = (a.tags (fun _ => old) i).tree :=
        p.tree i _
      have also : (p.predict a old i).tree = (a.tags (fun _ => final) i).tree := by
        rw [eq]
        exact p.tree i _
      simp only [Layout.tags] at same also
      rw [← same,← also] at hs
      exact congrArg (fun xs => up (baseValue (xs (localRow (a.bind (p.predict a old)) h i
        (a.unpackRow row).2)))) hs
  · rfl

def rows (sz : a.size = r) (b : ℕ) (small : b ≤ 21) :
    Probe (Matrix (2^b) r) (n * 2^22) where
  read old i := rebuild a old (p.predict a old) b (i.cast sz.symm)
  watch := (HayateReadout.rows a sz b small).watch
  bound := (HayateReadout.rows a sz b small).bound
  stable old final le free safe := by
    have good : ¬ a.loss (fun _ => old) b final := by
      rintro ⟨i,c|⟨x,y,mem,hf,ho⟩⟩
      · exact free c
      exact safe ⟨x,y,mem_biUnion.mpr ⟨i,mem_univ _,mem⟩,hf,ho⟩
    funext i
    exact congrFun (p.unchanged _ _ _ good le) _

end Plan
end
end FormalProof4FHE.HasteBoots.HayateDelayed
