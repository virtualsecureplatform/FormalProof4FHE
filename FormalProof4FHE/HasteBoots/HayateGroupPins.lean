module
public import FormalProof4FHE.HasteBoots.HayateKeyShape

@[expose] public section
/-!
# Public-row checks from computed grouped commitments

A block of consecutive public rows may lie between two witness
blocks. Its table ordering and height identify its position inside
the preprocessed group, independently of the rest of the layout.
-/
namespace FormalProof4FHE.HasteBoots.HayateGroupPins

open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open WhirMultiProof (Cache Raw Collision baseValue)
open WhirTableRows (group globalRow localRow offset)
open HayateLeaves (Reply)
open HayateBlocks (Row base)
open HayateBase (up)
open HayateCandidates (polynomial)
open HayateBundles (Code)
open HayateKeyCodewords (Rows Values column evaluated)
open HayateKeyGroup (desc commits digest)
open HayatePackedPublic (Region)
open HayateInitial (Source)
open HayateHashProgram (Loaded)
open HayateDigestLog (logged)
open HayatePins (Confirmed row)
open HayateSetupBytes (Roots)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 23000

variable {b d n r g h : ℕ} {agr : ℚ} {lift : Bool} {s : Source lift b r}
    (p : s.Proof) (code : HayateFold.Params b 0 d agr) (w : World) (db : Cache)

def Pinned (lift : Bool) (ctx : Digest) (a : Row) (v : Values) :=
  ∃ z : Reply (Fin a.arity → Raw),
    a.tree.checked (base lift ctx a.arity) b db (List.range (2^b)) z ∧
    ∀ j, (polynomial d (up ∘ v)).eval ((Code.fromParams code).xs j) =
      up (baseValue (z.values j.val a.slot))

theorem pin (lift : Bool) (ctx : Digest) (a : Row) (rows : Rows n)
    (depth : b ≤ 32) (ok : Loaded w (HayateKeyGroup.root lift ctx b d rows) (logged db))
    (arity : a.arity = n) (root : a.tree.root = digest lift ctx b d rows w)
    (i : Fin n) (index : a.slot.val = i.val) :
    Pinned code db lift ctx a (rows i) := by
  subst n
  obtain rfl : a.slot = i := Fin.ext index
  refine ⟨⟨column b d rows,[]⟩,?_,fun j => evaluated code rows j a.slot⟩
  have yes := HayateTreePage.checked w db lift ctx (column b d rows) a.tree.old b depth ok
  rw [← show a.tree.root = HayateHashProgram.value w
    (HayateTreePage.tree lift ctx (column b d rows) b) from root] at yes
  exact yes

structure Section (s : Source lift b r) (area : Region r (g*h)) (roots : Roots g)
    (idx : Fin g → Fin s.count) : Prop where
  commit : ∀ i, s.layout.commit (idx i) = roots i
  rows : ∀ i, s.layout.rows (idx i) = h
  place : ∀ i, offset s.layout.rows (idx i) = area.start+i.val*h

variable (size : g < 2^32) (large : 1 < g) (rows : Rows (g*h)) (area : Region r (g*h))
    (idx : Fin g → Fin s.count)
    (map : Section s area (commits lift s.layout.ctx size b d rows w) idx)
    (load : Loaded w (HayateKeyGroup.program lift s.layout.ctx size b d rows) (logged db))
    (free : ¬ Collision db) {ix : List ℕ} (valid : p.check db ix)

include map load free valid
theorem descriptors (i : Fin g) :
    p.desc (idx i) = desc size (digest lift s.layout.ctx b d rows w) i := by
  apply HayateKeyShape.identified p free valid
  rw [s.mode,map.commit]
  exact HayateKeyGroup.receipt _ _ _ _ _ _ _ _ load i

include large
theorem one (depth : b ≤ 32) (i : Fin g) (j : Fin (s.layout.rows (idx i)))
    (v : Fin (g*h)) (hv : v.val = i.val*h+j.val) :
    Pinned code db s.layout.lift s.layout.ctx (row p (area.slot v)) (rows v) := by
  let a := s.layout.bind p.desc
  have eq : (area.slot v).cast s.size.symm = globalRow a (idx i) j := by
    apply Fin.ext
    rw [WhirTableRows.global_offset]
    change area.start+v.val = offset s.layout.rows (idx i)+j.val
    rw [map.place,hv,Nat.add_assoc]
  have metaEq := descriptors p w db size rows area idx map load free valid
  have metaBind : ∀ u, a.desc (idx u) = desc size (digest lift s.layout.ctx b d rows w) u := metaEq
  have shape : ∀ u, a.rows (idx u) = h := map.rows
  rw [row,eq,s.layout.address,s.mode]
  refine pin code w db _ _ _ rows depth
    (HayateKeyGroup.loaded _ _ _ _ _ _ _ _ load) ?_ ?_ v ?_
  · exact HayateKeyShape.width a p.valid size large _ idx metaBind shape i
  · exact congrArg WhirMultiProof.Descriptor.tree (metaEq i)
  exact (HayateKeyShape.localIndex a p.valid size large _ idx metaBind shape i j).trans hv.symm

theorem confirmed (depth : b ≤ 32) (positive : 0 < h) :
    Confirmed p (Code.fromParams code) (area.assign rows) db := by
  intro u v hv
  unfold Region.assign at hv
  split at hv
  next bounds =>
    let l : Fin (g*h) := ⟨u.val-area.start,by omega⟩
    have eq : area.slot l = u := Fin.ext (by simp only [Region.slot,l]; omega)
    have he : rows l = v := Option.some.inj hv
    let i : Fin g := ⟨l.val/h,(Nat.div_lt_iff_lt_mul positive).mpr l.isLt⟩
    let j : Fin (s.layout.rows (idx i)) := ⟨l.val%h,by rw [map.rows]; exact Nat.mod_lt _ positive⟩
    rw [← eq,← he]
    apply one p code w db size large rows area idx map load free valid depth i j l
    exact (Nat.div_add_mod' l.val h).symm
  contradiction

end
end FormalProof4FHE.HasteBoots.HayateGroupPins
