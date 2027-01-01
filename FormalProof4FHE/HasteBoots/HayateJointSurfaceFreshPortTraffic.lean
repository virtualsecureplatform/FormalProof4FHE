module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortSchedule

@[expose] public section
/-! Compose the checked call counts against the query log and the token tape. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model Guard Expr)
open HayateRustMir (Method Tick Register SiteRef events Walk)
open HayateRustOperands (Journal Ready evaluate)
open HayateRustAvailable (Timely Timeline Available Needed)
open HayateRustDataFlow (Stable Mode)
open HayateRustSimulation (Permitted accepting)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n fuel depth : Nat} {a c : Call α} {m : Model α}
    {reg : Journal α} {ref : SiteRef} {r : Register} {code : Method}
    {ticks before rest more : StepsOf α S} {g : Guard} {mode : Mode}
    {span : HayateRustRun.Span α S} {es : List Expr}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {pre ps tail : List (Passage S)}
open HayateRustFlow (Follows Event Plan)
open HayateRustRun (Line Across Effects)
open HayateRustCalls (Target)
open HayateRustSimulation (events_append events_test)
variable {D : Type} {mark : D} {ts : List (Tick D)} {pc : Option Nat}
    {es₀ : List (Line α S)} {e : Line α S}
open Erasure (Base State watch written)
open Logged (Router)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop : State α T}
    {point : Decode α (State α T)} {fx : Effects α S} {target : Target}
open HayateRustAccepted (Surface)
open HayateRustFlow (Stage)
variable {plan : HayateRustFlow.Plan} {st : Stage} {name : String}
    {em : Emission α (Base T)} {ts : List (Line α (State α T))}

variable {u v z : Traffic} {middle : State α T}

structure Traffic.Sync (u : Traffic) (start stop : State α T) : Prop where
  logged : (watch stop).openings.length = (watch start).openings.length + u.ports
  closed : (written stop).closed.length = (written start).closed.length + u.ports
  same : u.silent = true → watch stop = watch start ∧ written stop = written start
  clear : 0 < u.ports → (watch stop).pending = [] ∧ (written stop).pending = []

theorem Traffic.Sync.then_sync (first : u.Sync start middle) (next : v.Sync middle stop)
    (ok : u.composes v z = true) : z.Sync start stop := by
  obtain ⟨sum,quiet,end'⟩ := of_decide_eq_true ok
  constructor
  · rw [next.logged,first.logged,Nat.add_assoc,sum]
  · rw [next.closed,first.closed,Nat.add_assoc,sum]
  · intro silent
    obtain ⟨p,q⟩ := quiet silent
    exact ⟨(next.same q).1.trans (first.same p).1,(next.same q).2.trans (first.same p).2⟩
  · intro positive
    rcases Nat.eq_zero_or_pos v.ports with zero | more
    · obtain ⟨q,p⟩ := end' positive zero
      rw [(next.same q).1,(next.same q).2]
      exact first.clear p
    · exact next.clear more

theorem traffic_leaf (step : (Logged.effects obj setup w em).leaf name c start stop) :
    (traffic (.foreign name)).Sync start stop := by
  by_cases pcs : name = verifyProjected
  · simp only [Logged.effects,pcs,ite_true] at step
    simp only [traffic,pcs,ite_true]
    obtain ⟨_,seen,issued⟩ := step
    constructor <;> simp [seen,issued,CallLog.enter,Erasure.Tape.enter]
  · simp only [Logged.effects,ite_eq_right pcs] at step
    simp only [traffic,ite_eq_right pcs]
    obtain ⟨⟨_,_,_,_,seen,issued⟩,silent⟩ := step
    constructor
    · simp [seen,CallLog.issue]
    · simp [issued,Erasure.Tape.issue]
    · exact fun h => silent (beq_iff_eq.mp h)
    · intro h
      exact False.elim (Nat.lt_irrefl 0 h)

theorem traffic_plan (order : Follows plan ts) (seq : Across start ts stop)
    (checked : checkedTraffic i plan = true)
    (steps : ∀ e ∈ ts, (childTraffic i e.letter).Sync e.data.start e.data.stop) :
    (summary i plan).Sync start stop := by
  induction order generalizing start with
  | nil =>
    cases seq
    exact ⟨rfl,rfl,fun _ => ⟨rfl,rfl⟩,fun h => False.elim (Nat.lt_irrefl 0 h)⟩
  | @repeatCall p ps l t x here tail ih =>
    cases seq
    have parts := Bool.and_eq_true_iff.mp checked
    exact (steps _ List.mem_cons_self).then_sync
      (ih (by assumption) checked (fun e h => steps e (List.mem_cons_of_mem _ h)))
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp parts.1).1 _ here)
  | @advance p ps l t x here tail ih =>
    cases seq
    have parts := Bool.and_eq_true_iff.mp checked
    exact (steps _ List.mem_cons_self).then_sync
      (ih (by assumption) parts.2 (fun e h => steps e (List.mem_cons_of_mem _ h)))
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp parts.1).2 _ here)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
