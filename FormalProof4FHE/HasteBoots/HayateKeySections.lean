module
public import FormalProof4FHE.HasteBoots.HayateGroupPins

@[expose] public section
/-!
# The two public-key sections of an opening

The direct fused layout places the rotation key after 18 tables
and the switching key after 14. On the other paths each key follows
all gate-dependent tables. These offsets identify whole groups of
16 tables of six rows and 13 tables of one row respectively.
-/
namespace FormalProof4FHE.HasteBoots.HayateKeySections

open NativeRootMessage (Digest)
open HayateInitial (Source)
open HayateLocations (Version count keyCount)
open HayateRootEvidence (mainOffset keyOffset)
open HayateGeometry (height start tables)
open HayatePackedPublic (main key)
open HayateSetupBytes (Roots)
open HayateGroupPins (Section)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

variable {r n b k : ℕ} (v : Version)

theorem slice {all : Roots r} {off : ℕ} {expected : Roots n}
    (eq : ((List.ofFn all).drop off).take n = List.ofFn expected) :
    ∃ idx : Fin n → Fin r, (∀ i, (idx i).val = off+i.val) ∧
      ∀ i, all (idx i) = expected i := by
  have len := congrArg List.length eq
  simp only [List.length_take,List.length_drop,List.length_ofFn] at len
  have fits (i : Fin n) : off+i.val < r := by omega
  refine ⟨fun i => ⟨_,fits i⟩,fun _ => rfl,fun i => ?_⟩
  have e := congrArg (fun xs => xs[i.val]?) eq
  simp only [List.getElem?_take_of_lt i.isLt,List.getElem?_drop,List.getElem?_ofFn,
    fits i,i.isLt,↓reduceDIte,Fin.eta,Option.some.injEq] at e
  exact e

theorem mainPosition (i : Fin 16) :
    height v k (mainOffset v k+i.val) = 6 ∧
    start v k (mainOffset v k+i.val) = (main v k).start+i.val*6 := by
  by_cases direct : v = .fused ∧ k = 1
  · obtain ⟨rfl,rfl⟩ := direct
    simp only [height,HayateGeometry.duplicated,start,mainOffset,HayateParentBytes.direct,
      main,↓reduceIte,and_self]
    split_ifs <;> omega
  simp only [height,HayateGeometry.duplicated,start,mainOffset,HayateParentBytes.direct,
    main,ite_eq_right direct]
  split_ifs <;> omega

theorem heights (s : Source true b (count v k))
    (eq : List.ofFn s.layout.rows =
      List.ofFn (fun i : Fin (tables v k) => height v k i.val)) (i : Fin s.count) :
    s.layout.rows i = height v k i.val := by
  have len := congrArg List.length eq
  simp only [List.length_ofFn] at len
  have bound := i.isLt.trans_eq len
  have e := congrArg (fun xs => xs[i.val]?) eq
  simpa only [List.getElem?_ofFn,bound,i.isLt,↓reduceDIte,Fin.eta,Option.some.injEq] using e

theorem rotation (s : Source true b (count v k)) (roots : Roots 16)
    (shape : List.ofFn s.layout.rows =
      List.ofFn (fun i : Fin (tables v k) => height v k i.val))
    (eq : ((List.ofFn s.layout.commit).drop (mainOffset v k)).take 16 = List.ofFn roots) :
    ∃ idx, Section (h := 6) s (main v k) roots idx := by
  obtain ⟨idx,pos,h⟩ := slice eq
  refine ⟨idx,h,?_,?_⟩
  · intro i
    rw [heights v s shape,pos]
    exact (mainPosition (k := k) v i).1
  intro i
  simp only [WhirTableRows.offset,heights v s shape,Fin.val_castLE,
    HayateGeometry.sum_start,pos]
  exact (mainPosition (k := k) v i).2

theorem switching (s : Source false b (keyCount k)) (roots : Roots 13)
    (eq : ((List.ofFn s.layout.commit).drop (keyOffset v k)).take 13 = List.ofFn roots) :
    ∃ idx, Section (h := 1) s (key v k) roots idx := by
  obtain ⟨idx,pos,h⟩ := slice eq
  refine ⟨idx,h,fun i => s.layout.single s.mode (idx i),?_⟩
  intro i
  simp [WhirTableRows.offset,s.layout.single s.mode,pos,keyOffset,HayateParentBytes.direct,key]
  split <;> simp_all

end
end FormalProof4FHE.HasteBoots.HayateKeySections
