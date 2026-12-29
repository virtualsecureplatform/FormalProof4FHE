module
public import FormalProof4FHE.HasteBoots.HayateStageView

@[expose] public section
/-!
# Dimensions and transform messages of a decoded opening
-/
namespace FormalProof4FHE.HasteBoots.HayateStageReceipt

open HayateLocations (Version)
open HayateReadRows (Plan)
open HayateDeferredLayout (Source readSource)
open HayateDeferredStages (Valid stages Slot ntt count)
open HayateDeferredBytes (Transforms virtual transforms)
open HayateDeferredParser (readEntry decoded)
open HayateReadOpening (Entry)
open HayateStageOrder (Request rotation switching)
open HayateStageView (view raw equal Ordered observed total maximum)
open HayateStageCost (bill)
open HayateStageQueries (peak)
open HayatePayload (fields child)
open HayateHistory (Page)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

variable {r k : ℕ} {p : Plan r} {lift : Bool} {v : Version} {z : Page}
    {ctx : Digest} {u : Source p} {l : List Request} {e : Entry r}

def Transformed (l : List Request) := ∃ s ∈ l, s.transform = true

theorem main_used : Transformed (rotation v k (equal p)) :=
  ⟨_,List.mem_cons_self,rfl⟩

theorem key_used : Transformed (switching v k (equal p)) := by
  refine ⟨_,List.mem_append.mpr (.inl (List.mem_append.mpr (.inr List.mem_cons_self))),rfl⟩

theorem virtual_read (sent : readSource p ctx lift z = some u) :
    virtual z = some u.transforms := by
  cases lift <;> simp only [readSource,ite_true,Bool.false_eq_true,ite_false,
    HayateMessageRead.both,Option.bind_eq_some_iff,Option.map_eq_some_iff,Option.some.injEq] at sent
  · obtain ⟨_,_,_,h,rfl⟩ := sent
    exact h
  obtain ⟨_,_,_,h,_,_,_,_,rfl⟩ := sent
  exact h

def TransformFrame (z : Page) (n : ℕ) :=
  ∃ t : Transforms, fields "WHIR deferred stage virtual NTT v1" (child z) =
    [HayateDeferredBytes.ntt.encode t] ∧ t.val.length = n ∧
      ∃ i < n, ∃ b, HayateDeferredLayout.item t i none = some b ∧ b.val = 1024

theorem transformed (ok : Ordered p ctx lift z l) (used : Transformed l)
    (sent : readSource p ctx lift z = some u) (valid : Valid u lift) :
    TransformFrame z l.length := by
  have ve := virtual_read sent
  rw [← ok u sent] at used ⊢
  obtain ⟨s,mem,yes⟩ := used
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
  change (ntt u j).isSome = true at yes
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp yes
  have block := (valid.stage j).blocks b hb
  unfold ntt at hb
  obtain ⟨t,ht,hb⟩ := Option.bind_eq_some_iff.mp hb
  rw [ht] at ve
  have len : (raw u).length = count u := List.length_ofFn
  rw [len]
  exact ⟨t,(transforms _ _).mp ve,valid.ntt t ht,j.val,j.isLt,b,hb,block⟩

theorem dimensions (order : Ordered p ctx lift z l) (used : Transformed l)
    (h : ℕ → ℕ) (rows : ∀ i, p.layout.rows i = h i.val)
    (sent : readEntry p ctx lift k z = some e) :
    e.1.stages = l.length ∧ e.1.terms = bill h l ∧ e.1.queries = peak l ∧
      e.1.width = 8 ∧ TransformFrame z l.length := by
  obtain ⟨u,hread,valid,_,rfl⟩ := (decoded _ _ _ _ _ _).mp sent
  have seen := observed order hread valid
  refine ⟨?_,(total _ _ rows).trans (congrArg (bill h) seen),
    (maximum _).trans (congrArg peak seen),rfl,transformed order used hread valid⟩
  rw [← seen,view,List.length_map]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateStageReceipt
