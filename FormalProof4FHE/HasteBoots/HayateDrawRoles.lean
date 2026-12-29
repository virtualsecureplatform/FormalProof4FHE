module
public import FormalProof4FHE.HasteBoots.HayateDrawCharges

@[expose] public section
/-!
# The exported plan has the charges of the two security proofs

The gate padding chosen by the executable plan is unique under
the size constraints. Each valid profile uses the exact query
counts of the WHIR rounds. There is no shared-key draw on a
singleton.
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

open HayateSchedule (mainEarly keyEarly keyLate prefixLate fusedLate)
open HayateDrawPlan (Plan)

variable (p : Protocol16BlowupProfile) (q : Queries) (b : Batch)

theorem queryCounts :
    let x := queries p
    let s := p.pq128Schedules
    s.1.queries = [x.first,x.first,x.third,x.fourth] ∧
    s.2.queries = [x.first,x.first,x.third] := by
  cases p <;> exact ⟨rfl,rfl⟩

theorem depth : Nat.clog 2 b.gates = b.bits := by
  apply le_antisymm (Nat.clog_le_of_le_pow b.fits)
  by_contra! h
  have low := Nat.le_pow_clog (by decide : 1 < 2) b.gates
  have e := low.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Nat.clog 2 b.gates ≤ b.bits-1 from Nat.le_sub_of_add_le h))
  exact (not_lt_of_ge e) b.minimal

theorem role (p : Plan) :
    charges p.entries = p.early.map Draw.heavy ++ (p.gkr.map Draw.heavy ++
      (p.late.map Draw.heavy ++ p.pcs.map Draw.heavy)) := by
  rw [charges,effective,Plan.effective,List.map_append,List.map_append,List.map_append]

theorem f16 (k e r : ℕ) (h : 1 < k) :
    charges ((HayateDrawPlan.main false k e r q).entries) = HayateSchedule.fused k e r := by
  rw [role]
  simp only [HayateDrawPlan.main,decide_eq_true h,shared,lookup 17 _,ite_eq_right (by decide : ¬ false = true),fused,
    repeated,List.map_append,List.map_replicate,packed,lifted]
  rfl

theorem f17 (k e r : ℕ) (h : 1 < k) :
    charges ((HayateDrawPlan.main true k e r q).entries) = HayateSchedule.prefixed e r := by
  rw [role]
  simp only [HayateDrawPlan.main,decide_eq_true h,shared,lookup 17 _,↓reduceIte,prefixed,
    List.map_append,List.map_replicate,packed,lifted]
  rfl

theorem ks (k e : ℕ) (h : 1 < k) :
    charges ((key k e q).entries) = HayateSchedule.switching k e := by
  rw [role]
  simp only [key,decide_eq_true h,shared,lookup 12 _,repeated,List.map_append,List.map_replicate,
    packed,plain]
  rfl

theorem one :
    charges (HayateDrawPlan.main false 1 0 162 q).entries = HayateSingle.f16 ∧
    charges (HayateDrawPlan.main true 1 0 156 q).entries = HayateSingle.f17 ∧
    charges (key 1 0 q).entries = HayateSingle.ks := by
  simp only [role,HayateDrawPlan.main,key,lifted,plain,lookup 17 _,lookup 12 _]
  exact ⟨rfl,rfl,rfl⟩

theorem join (xs ys : List Entry) : charges (xs ++ ys) = charges xs ++ charges ys := by
  rw [charges,List.filterMap_append,List.map_append]
  rfl

theorem one16 : charges (requests false 1 p) = HayateSingle.f16 ++ HayateSingle.ks := by
  rw [requests, join]
  exact congrArg₂ List.append (one (queries p)).1 (one (queries p)).2.2

theorem one17 : charges (requests true 1 p) = HayateSingle.f17 ++ HayateSingle.ks := by
  rw [requests, join]
  exact congrArg₂ List.append (one (queries p)).2.1 (one (queries p)).2.2

theorem protocol16 : charges (requests false b.gates p) =
    HayateSchedule.fused b.gates b.bits b.rows16 ++ HayateSchedule.switching b.gates b.bits := by
  have h : 1 < b.gates := Nat.succ_lt_succ b.multiple
  simp only [requests,depth,join,f16 _ _ _ _ h,ks _ _ _ h]
  rfl

theorem protocol17 : charges (requests true b.gates p) =
    HayateSchedule.prefixed b.bits b.rows17 ++ HayateSchedule.switching b.gates b.bits := by
  have h : 1 < b.gates := Nat.succ_lt_succ b.multiple
  simp only [requests,depth,join,f17 _ _ _ _ h,ks _ _ _ h]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateDrawCharges
