module
public import FormalProof4FHE.HasteBoots.HayateDrawPlan

@[expose] public section
/-!
# Charges of the ordered requests in each phase

Every entry after erasure contributes exactly one tape. A true
charge marks a heavy test in the two role scripts.
-/
namespace FormalProof4FHE.HasteBoots.HayateDrawCharges

open HayateDrawPlan
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateNative (Batch)
open HayateStage (mainBill keyBill)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

def charges (xs : List Entry) := (xs.filterMap Entry.effective).map Draw.heavy

theorem draws (xs : List Draw) :
    (xs.map Entry.draw).filterMap Entry.effective = xs := by
  rw [List.filterMap_map]
  exact List.filterMap_some

theorem eraseChild (xs : List Draw) :
    (child xs).filterMap Entry.effective = xs := by
  simp only [child,List.filterMap_cons,List.filterMap_append,draws]
  simp [Entry.effective]

theorem effective (p : Plan) :
    p.entries.filterMap Entry.effective = p.effective := by
  simp only [Plan.entries,Plan.effective,List.filterMap_append,eraseChild,draws]

theorem overhead (p : Plan) : p.entries.length = p.effective.length + 6 := by
  simp only [Plan.entries,Plan.effective,child,List.length_append,List.length_cons,
    List.length_nil,List.length_map]
  omega

theorem repeated (ds : List Draw) (n : ℕ) :
    (copies ds n).map Draw.heavy = HayateCollect.calls (ds.map Draw.heavy) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies,HayateCollect.calls,List.map_append,ih]

theorem packed (n : ℕ) :
    (HayateDrawPlan.packed n).map Draw.heavy = List.replicate (n+2) false := by
  simp only [HayateDrawPlan.packed,List.map_cons,List.map_replicate,List.replicate_succ,base]

theorem shared (name : String) (n : ℕ) :
    (HayateDrawPlan.shared name n true).map Draw.heavy = HayateProducts.calls n := by
  rw [HayateDrawPlan.shared,ite_eq_left rfl,List.map_cons,repeated,packed]
  rfl

theorem tree (n : ℕ) :
    (HayateDrawPlan.tree n).map Draw.heavy = HayateProductTree.calls n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [HayateDrawPlan.tree,HayateProductTree.calls,List.map_append,ih,
      List.map_append,List.map_append,List.map_replicate]
    rfl

theorem pairs (n : ℕ) :
    HayateCollect.calls [false,false] n = List.replicate (2*n) false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [HayateCollect.calls,ih,Nat.mul_succ,Nat.add_comm,List.replicate_add]
    rfl

theorem lookup (j n : ℕ) :
    (HayateDrawPlan.lookup (j+1) n).map Draw.heavy = HayateGkr.calls j n := by
  rw [HayateDrawPlan.lookup,List.map_append,tree,repeated,HayateGkr.calls,← pairs]
  rfl

theorem batchFold (rho : String) (d : ℕ) :
    (HayateDrawPlan.batchFold rho d).map Draw.heavy = HayateBatchScript.bill d := by
  simp only [HayateDrawPlan.batchFold,List.map_cons,List.map_replicate,HayateBatchScript.bill,
    List.replicate_succ,scalar]

theorem round (k t : ℕ) (rest : List Draw) :
    (HayateDrawPlan.round k t rest).map Draw.heavy =
      HayateWhirScript.bill k (rest.map Draw.heavy) := by
  simp only [HayateDrawPlan.round,alphas,List.map_append,List.map_cons,List.map_replicate,
    HayateWhirScript.bill,scalar,index]

theorem last (k t : ℕ) :
    (HayateDrawPlan.last k t).map Draw.heavy = HayateWhirScript.finalBill k := by
  rw [HayateDrawPlan.last,alphas,List.map_append,List.map_replicate]
  rfl

theorem lifted (r : ℕ) (q : Queries) :
    (HayateDrawPlan.lifted r q).map Draw.heavy = HayateStage.calls 18 (mainBill r) := by
  simp only [HayateDrawPlan.lifted,List.map_append,List.map_cons,List.map_replicate,
    batchFold,round,last]
  rfl

theorem plain (q : Queries) :
    (HayateDrawPlan.plain q).map Draw.heavy = HayateStage.calls 11 keyBill := by
  simp only [HayateDrawPlan.plain,List.map_append,List.map_cons,batchFold,round,last]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateDrawCharges
