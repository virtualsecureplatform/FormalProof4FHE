module
public import FormalProof4FHE.HasteBoots.HayateSourceGeometry

@[expose] public section
/-!
# Selected columns in the actual declaration

A lookup column has a recorded table number at its computed
position. Recover its header and height for use with the alias
theorem. In particular a direct digit can share a representative
with a borrow only when both are three-row tables.
-/
namespace FormalProof4FHE.HasteBoots.HayateSourceSelection

open HayateReadRows (Plan)
open HayateLocations (Version)
open HayateDeferredLayout (Source readSource)
open HayateDeferredStages (Slot Pos Good Valid tables queries ntt column)
open HayateStageView (Ordered equal equal_iff)
open HayateSourceOrder (actual retained requests lookup)
open HayateGateProjection (whereAt Query)
open HayateTerminalMessages (start)
open HayateFirstSource (count)
open HayateGeometry (Rotation Switching height)
open HayateHistory (Page)
open NativeRootMessage (Digest)
open HayateProfiles (Tape)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {v : Version} {r k g j : ℕ} {p : Plan r} {lift : Bool} {u : Source p}
    {s : Slot u} {ctx : Digest} {z : Page} {i : Fin p.count}

def Listed (u : Source p) (s : Slot u) (v : Version) (lift : Bool) (k : ℕ) :=
  (tables u s).map (·.val) = retained p v lift k

theorem parsed (ord : Ordered p ctx lift z (requests v lift k (equal p)))
    (src : readSource p ctx lift z = some u) (hs : s.val = start lift k + 2) :
    Listed u s v lift k := by
  have item := HayateStageView.item ord src s
  rw [hs,lookup] at item
  exact (congrArg HayateStageOrder.Request.tables (Option.some.inj item)).symm

theorem pick (h : Good u s) (ord : Listed u s v lift k) (hg : g < k) (hj : j < count lift)
    (hi : i.val = actual v lift k g j) :
    ∃ a : Pos u s, a.val = whereAt p v lift k g j ∧
      let t := (column u s h a).table
      p.layout.commit t = p.layout.commit i ∧ t.val ∈ HayateSourceOrder.all v lift k ∧
        (t = i ∨ HayateStageOrder.direct v k = true) := by
  have lt : actual v lift k g j < p.count := hi ▸ i.isLt
  obtain ⟨n,sent,mem,one,same⟩ := HayateSourceOrder.located p hg hj lt
  rw [← hi] at one same
  rw [← show (tables u s).map (·.val) = _ from ord] at sent
  obtain ⟨bound,e⟩ := List.getElem?_eq_some_iff.mp sent
  let a : Pos u s := ⟨whereAt p v lift k g j,by simpa using bound⟩
  have num : (column u s h a).table.val = n := by
    rw [List.getElem_map] at e
    exact e
  refine ⟨a,rfl,(equal_iff _ _).mp ?_,num.symm ▸ mem,?_⟩
  · rw [num]; exact same
  exact one.imp_left fun e => Fin.ext (num.trans e)

def Found (h : Good u s) (idx : ℕ) (i : Fin p.count) :=
  ∃ a : Pos u s, a.val = idx ∧
    let t := (column u s h a).table
    p.layout.commit t = p.layout.commit i ∧ p.layout.rows t = p.layout.rows i

theorem rotation (shape : Rotation v k p) (h : Good u s) (ord : Listed u s v true k)
    (hg : g < k) (hj : j < count true) (hi : i.val = actual v true k g j) :
    Found h (whereAt p v true k g j) i := by
  obtain ⟨a,num,eq,mem,one⟩ := pick h ord hg hj hi
  refine ⟨a,num,eq,?_⟩
  rcases one with same | solo
  · rw [same]
  obtain ⟨rfl,rfl⟩ := HayateSourceOrder.direct_iff.mp solo
  have mi : i.val ∈ HayateStageOrder.parts .fused 1 := by
    rw [hi]
    exact List.mem_of_getElem? (HayateSourceOrder.source .fused hg hj)
  rw [shape.rows,shape.rows,HayateOpeningCosts.direct_source _ mem,
    HayateOpeningCosts.direct_source _ mi]

theorem switching (shape : Switching k p) (h : Good u s) (ord : Listed u s v false k)
    (hg : g < k) (hj : j < count false) (hi : i.val = actual v false k g j) :
    Found h (whereAt p v false k g j) i := by
  obtain ⟨a,num,eq,_⟩ := pick h ord hg hj hi
  exact ⟨a,num,eq,(p.layout.single shape.mode _).trans (p.layout.single shape.mode _).symm⟩

end
end FormalProof4FHE.HasteBoots.HayateSourceSelection
