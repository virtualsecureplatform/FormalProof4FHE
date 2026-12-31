module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceLocalWrites

@[expose] public section
/-! Simulate the complete local instruction sequence of a normal block. A synthetic comparison records the actual final mismatch bit. All other local instructions are silent. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model)
open HayateRustRun (Run Effects)
open HayateRustAccepted (Surface)
open HayateRustUllbc
open HayateRustUllbcProjection (Code Hook compile statements terminator)
open HayateRustUllbcValidation (blockOK table hookOK endOK)
open HayateRustMir (Block Register SiteRef)
open HayateRustOperands (Normal)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 42000
set_option exponentiation.threshold 1024

namespace MachineCode
variable {α S : Type} {i j : Nat} {raw : BasicBlock} {b : Block} {m : Model α} {fx : Effects α S}
    {a : Call α} {s : Surface} {x y : S}
open HayateRustUllbcHeap (Datum Heap Address Root operand read)
open HayateRustUllbcCall (Function Request Reply prepare resolve)
open HayateRustUllbcEffects (effects Change)
open HayateRustUllbcStore (write replace store root_eq)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcEval (tagOrBits unsigned)
open HayateRustUllbcExit (Dispose)
variable {k d n u fuel depth : Nat} {inv : Invocation} {req : Request} {ref : SiteRef}
    {mem tail post after : Heap} {v val : Datum} {xs : List Datum} {ans : Reply}
    {cleanup : Dispose} {pc : Option Nat} {op : ResultOp}
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcStore (rebuild away)
variable {slot : Root} {r : Register} {ptr : HayateRustUllbcHeap.Address} {src : Place} {arg : HayateRustUllbc.Operand}
    {args : List HayateRustUllbc.Operand} {tag : Nat} {rhs : HayateRustUllbc.Value} {st : HayateRustUllbc.Step} {ss : List HayateRustUllbc.Step}
open HayateRustUllbcRvalue (borrow aggregate)
open HayateRustUllbcHeap (address)
variable {x₀ x₁ : HayateRustUllbc.Operand} {expr : BinOp} {form : Aggregate} {cv : Cast}
open HayateRustMir (Statement Instruction Tick Steps Workers)
open HayateRustUllbcProjection (assignment lower)
variable {D : Type} {mark : D} {hook : Hook} {last : Bool} {stmt : Statement}

/-- The only nonlocal destinations in the projected release are field
writes. The outer discriminant is preserved even through an alias. -/
def localTarget : HayateRustUllbc.Step → Bool
  | .assign (.slot ..) _ | .assign (.field ..) _ => true
  | .assign .. => false
  | _ => true

set_option maxHeartbeats 97000000 in
set_option maxRecDepth 70000 in
theorem destinations :
    (List.range count).all (fun i =>
      (sourceBody i).blocks.all fun bb => bb.body.all localTarget) = true := by
  decide +kernel

theorem local_targets (top : i < count) (hit : source i j = some raw) :
    raw.body.all localTarget = true :=
  List.all_eq_true.mp (List.all_eq_true.mp destinations i (List.mem_range.mpr top)) raw
    (List.mem_of_find?_eq_some hit)

theorem field_preserves {p : Place} {t : Nat} {form : HayateRustUllbc.Field}
    (ok : write mem (.field p form k t) v = some after) : Stable mem after := by
  rw [write] at ok
  obtain ⟨ptr,addr,changed⟩ := Option.bind_eq_some_iff.mp ok
  rw [address] at addr
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp addr
  cases eq
  exact stable_store changed (by intros;contradiction)

theorem direct_write (dst : src.direct = some d)
    (ok : write mem src v = some after) : after = replace mem (.localSlot d) v := by
  cases src <;> try contradiction
  cases dst
  cases ok
  rfl

theorem assigned (valid : localTarget (.assign src rhs) = true)
    (tr : Tracks mem r) (ok : step mem (.assign src rhs) = some after)
    (mark : D) (hook : Hook) (last : Bool) :
    let stmt := assignment releaseLayout hook last src rhs
    ∃ t, HayateRustMir.Step stmt.interpret r (comparison mark after stmt) t ∧ Tracks after t := by
  rw [step] at ok
  obtain ⟨⟨v,mid⟩,eval,write⟩ := Option.bind_eq_some_iff.mp ok
  have stable := evaluated eval
  dsimp only at write
  cases src with
  | slot d ty =>
    rw [direct_write (d := d) rfl write]
    exact reflects_step (tr.keep stable) (calculated tr eval d ty _ _) mark
  | field p form k ty =>
    let d := p.base.getD 0
    exact ⟨_,.put _ d _ .any trivial,tr.reset (stable.trans (field_preserves write)) d⟩
  | _ => contradiction

def localReports (mark : D) (hook : Hook) (after : Heap) (ss : List HayateRustUllbc.Step) :=
  match ss.getLast?.bind (lower releaseLayout hook true) with
  | none => []
  | some stmt => comparison mark after stmt

theorem silent (eq : lower releaseLayout hook false st = some stmt)
    (mark : D) (after : Heap) : comparison mark after stmt = [] := by
  cases st <;> try contradiction
  · cases eq; rfl
  rename_i dst rhs
  rw [lower] at eq
  cases eq
  unfold assignment
  split
  · rfl
  rename_i d _
  cases rhs with
  | use arg _ => cases e : arg.direct <;> simp only [e,comparison]
  | discriminant src => cases e : src.direct <;> simp only [e,comparison]
  | aggregate form args =>
    cases form with
    | data decl variant =>
      cases variant <;> try rfl
      cases e : releaseLayout.resultDecl decl <;> simp [e,comparison]
    | _ => rfl
  | binary op x y =>
    cases op <;> try rfl
    cases hook <;> rfl
  | _ => rfl

theorem single_step (valid : localTarget st = true)
    (tr : Tracks mem r) (ok : step mem st = some after)
    (mark : D) (hook : Hook) (last : Bool) :
    match lower releaseLayout hook last st with
    | none => Tracks after r
    | some stmt =>
      ∃ t, HayateRustMir.Step stmt.interpret r (comparison mark after stmt) t ∧ Tracks after t := by
  cases st with
  | assign => exact assigned valid tr ok _ _ _
  | live d =>
    cases ok
    exact ⟨_,.put _ _ _ .any trivial,tr.reset (clear _ d) _⟩
  | dead d =>
    cases ok
    exact tr.keep (clear _ d)
  | mention =>
    cases ok
    exact tr

theorem locals (valid : ss.all localTarget = true) (tr : Tracks mem r)
    (run : localSteps ss mem = some after) (mark : D) (hook : Hook) :
    ∃ t, HayateRustMir.Steps ((statements releaseLayout hook ss).map Statement.interpret) r
      (localReports mark hook after ss) t ∧ Tracks after t := by
  induction ss generalizing mem r with
  | nil =>
    cases run
    exact ⟨_,.nil _,tr⟩
  | cons st ss ih =>
    obtain ⟨mid,ok,rest⟩ := local_steps run
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp valid
    have first := single_step head tr ok mark hook ss.isEmpty
    rw [statements]
    cases ss with
    | nil =>
      cases rest
      simp only [List.isEmpty_nil,localReports,List.getLast?_singleton,Option.bind_some] at first ⊢
      cases eq : lower releaseLayout hook true st <;> rw [eq] at first
      · exact ⟨_,.nil _,first⟩
      obtain ⟨t,step,h⟩ := first
      refine ⟨t,?_,h⟩
      simpa only [List.append_nil,statements,List.map_cons,List.map_nil] using HayateRustMir.Steps.cons step (.nil _)
    | cons next tail' =>
      have stay : localReports mark hook after (st :: next :: tail') =
          localReports mark hook after (next :: tail') := by rfl
      rw [stay]
      simp only [List.isEmpty_cons] at first ⊢
      cases eq : lower releaseLayout hook false st <;> rw [eq] at first
      · exact ih tail first rest
      obtain ⟨_,step,h⟩ := first
      rw [silent eq] at step
      obtain ⟨t,next,h'⟩ := ih tail h rest
      exact ⟨t,.cons step next,h'⟩

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
