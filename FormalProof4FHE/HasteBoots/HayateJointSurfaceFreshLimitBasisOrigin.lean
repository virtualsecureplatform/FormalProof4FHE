module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitBasisRetain

@[expose] public section
/-! Recover a concrete parent call and release configuration for every reachable stacked wrapper. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace away root_eq)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 44000
namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps Sends Nested Before)
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (Walk Transition)
variable {α S : Type} {i j k n d r size tx ℓ : Nat}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {origin mem post after taken middle : Heap} {xs rows slots : List Datum}
    {a₀ : Addr} {cell : Datum}
variable {src dst fn u v h t off : Nat}
open Parents (apart reborrow)
open HayateRustUllbcEffects (follow base)
open Parents (mutableAt)
variable {keep pcs : List Nat} {b : Bool} {back : Incoming} {F : Heap → Prop}
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
open Loop.Wiring.Prelude (Radix Other mainConfig keyConfig okValue decomp readReceiver)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring (Wired)
variable {packet : Datum} {api : Surface} {radix : Radix} {other : Other} {pay : Datum}
    {a : Call α} {x y : S} {ans : Reply}

theorem AtEntry.nonRoot (entered : AtEntry lib pick entry d after)
    (neq : entry.api.id ≠ d)
    (allowed : Nat → Nat → Prop)
    (ok : ∀ {i j dst u : Nat} {bb : HayateRustUllbc.BasicBlock} {inv : HayateRustUllbc.Invocation},
      i < count → source i j = some bb → bb.exit = .call inv dst u →
      route i j inv.func = some d → allowed i j) :
    ∃ i j m, AtEntry lib pick entry i m ∧ allowed i j ∧ Nested lib i j d m after := by
  obtain ⟨_,_,_,_,_,_,live,rfl⟩ := entered
  cases live with
  | first => contradiction
  | @child fuel depth i k x y mem post xs ans a ps p ref ev parent frame pass path member
      called link event =>
    have occurrence : Occurs ps p.number p := ⟨member,rfl⟩
    have valid := occurrence.valid path
    obtain ⟨ev',hit,recorded,_⟩ := valid.real frame.top link called
    cases Option.some.inj (hit.symm.trans event)
    have got := valid.called
    rw [hit] at got
    obtain ⟨⟨dest,unwind,term⟩,call⟩ := got.visible
    have coded := coherent frame.top valid.hit term
    obtain ⟨result,_,_,arity⟩ := private_call coded call.prepared (reports coded recorded) link
    have target := (resolved i p.number call.prepared).symm.trans result
    exact ⟨_,_,_,⟨_,_,_,_,_,_,parent,rfl⟩,ok frame.top valid.hit term target,
      _,occurrence.prefix_run path,_,_,_,_,_,_,_,valid.hit,term,valid.localRun,call.prepared,
        arity,rfl⟩

set_option maxRecDepth 110000 in
theorem AtEntry.basis (entered : AtEntry lib pick entry (stackFrame b) after)
    (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (plan : BasisPlan radix other)
    (safe : BasisStorage lib) : BasisAt b after := by
  obtain ⟨i,j,m,seen,allowed,pre,prior,sent⟩ := entered.nonRoot
    (by cases b <;> cases entry.api <;> decide)
    (fun i j => rowAllowed i j (stackFrame b) = true) (fun top hit term target =>
      row_allowed top hit term target)
  obtain ⟨_,_,_,_,_,_,parent,rfl⟩ := seen
  cases b with
  | true =>
    have front := Parents.front_of_reach init.seed init.host.foreign init.fixed parent
    simp only [stackFrame,ite_true,rowAllowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at allowed
    rcases allowed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact basis_sent (d := 328) (off := 17) sent
        (safe.fused init.host init.storage (front.fused rfl).2.1 std plan prior)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ => rfl)
    exact basis_sent (d := 348) (off := 17) sent
      (safe.prefix init.host init.storage (front.prefixed rfl).2 std plan prior)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ => rfl)
  | false =>
    change (i == 20 && j == 278) = true at allowed
    simp only [Bool.and_eq_true,beq_iff_eq] at allowed
    obtain ⟨rfl,rfl⟩ := allowed
    obtain ⟨start,_⟩ := init.frame (solo := false) parent (by simp)
    exact basis_sent (d := 416) (off := 15) sent (safe.key init.storage start std plan prior)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ => rfl)


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
