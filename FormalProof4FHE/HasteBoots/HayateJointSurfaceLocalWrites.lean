module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceRvalues

@[expose] public section
/-! Prove that copies, discriminants and Result construction put the actual Rust values into the control registers. Other writes can only forget information. -/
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

def Reflects (r : Register) (d : Nat) (v : Datum) : Statement → Prop
  | .other x | .live x | .ne x _ => d = x
  | .use x src | .discriminant x src =>
    d = x ∧ ∀ n, tagOrBits v = some n → r src = n
  | .result x k => d = x ∧ ∀ n, tagOrBits v = some n → k = n

theorem Tracks.stored (h : Tracks mem r) (d n : Nat)
    (good : ∀ k, tagOrBits v = some k → n = k) :
    Tracks (replace mem (.localSlot d) v) (HayateRustMir.set r d n) := by
  apply h.update
  · intro j ne k tag
    rwa [away (by simpa only [ne_eq,Root.localSlot.injEq])] at tag
  intro k tag
  rw [root_eq] at tag
  exact good k tag

theorem read_direct (direct : src.direct = some d)
    (got : HayateRustUllbcHeap.read mem src = some v) : mem (.localSlot d) = v := by
  cases src <;> try contradiction
  cases direct
  exact present got

theorem operand_direct (direct : arg.direct = some d) (got : operand mem arg = some v) :
    mem (.localSlot d) = v := by
  cases arg with
  | copy src | move src => exact read_direct direct got
  | lit => contradiction

theorem Tracks.direct (h : Tracks mem r) (direct : arg.direct = some d)
    (got : operand mem arg = some v) (tag : tagOrBits v = some n) : r d = n :=
  h _ _ (by rw [operand_direct direct got,tag])

theorem copied (tr : Tracks mem r) (ok : take mem arg = some (v,after)) (d : Nat) :
    Reflects r d v (match arg.direct with
      | some i => .use d i
      | none => .other d) := by
  split
  · rename_i src eq
    exact ⟨rfl,fun _ tag => tr.direct eq (HayateRustUllbcMove.original ok) tag⟩
  rfl

theorem discriminant (tr : Tracks mem r)
    (ok : evaluate mem (.discriminant src) = some (v,after)) (d : Nat) :
    Reflects r d v (match src.direct with
      | some i => .discriminant d i
      | none => .other d) := by
  split
  · rename_i i eq
    rw [evaluate] at ok
    obtain ⟨obj,got,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨n,disc,out⟩ := Option.bind_eq_some_iff.mp ok
    cases out
    refine ⟨rfl,?_⟩
    intro k bits
    apply tr
    rw [read_direct eq got]
    cases bits
    cases obj <;> try contradiction
    rename_i decl variant fields
    cases variant <;> exact disc
  rfl

theorem aggregated {decl : Nat}
    (ok : evaluate mem (.aggregate (.data decl (some k)) args) = some (v,after)) (d : Nat) :
    Reflects r d v (.result d k) := by
  rw [evaluate] at ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,got,out⟩ := Option.bind_eq_some_iff.mp ok
  cases out
  cases got
  exact ⟨rfl,fun _ h => Option.some.inj h⟩

theorem calculated (tr : Tracks mem r)
    (ok : evaluate mem rhs = some (v,after)) (d t : Nat) (hook : Hook) (last : Bool) :
    Reflects r d v (assignment releaseLayout hook last (.slot d t) rhs) := by
  cases rhs with
  | use arg _ => exact copied tr ok d
  | discriminant src => exact discriminant tr ok d
  | aggregate form args =>
    cases form with
    | data decl variant =>
      cases variant with
      | none => rfl
      | some k =>
        simp only [assignment,Place.direct]
        split
        · exact aggregated ok d
        rfl
    | _ => rfl
  | binary op _ _ =>
    cases op <;> try rfl
    cases hook <;> try rfl
    cases last <;> rfl
  | _ => rfl

def comparison (mark : D) (mem : Heap) : Statement → List (Tick D)
  | .ne d ref => [.call ref (observe mem d == 0) mark]
  | _ => []

theorem reflects_step (tr : Tracks mem r) (seen : Reflects r d v stmt) (mark : D) :
    let after := replace mem (.localSlot d) v
    ∃ t, HayateRustMir.Step stmt.interpret r (comparison mark after stmt) t ∧
      Tracks after t := by
  dsimp only
  have plain : Tracks (replace mem (.localSlot d) v)
      (HayateRustMir.set r d (observe (replace mem (.localSlot d) v) d)) := by
    apply tr.stored
    intro n h
    rw [observe,root_eq,h]
    rfl
  cases stmt with
  | live _ | other _ =>
    change d = _ at seen
    subst_vars
    exact ⟨_,.put _ _ _ .any trivial,plain⟩
  | ne _ ref =>
    change d = _ at seen
    subst_vars
    exact ⟨_,.invoke _ _ _ _ _ _ .none,plain⟩
  | use _ src | discriminant _ src =>
    obtain ⟨rfl,valid⟩ := seen
    exact ⟨_,.put _ _ _ (.read src) rfl,tr.stored _ _ valid⟩
  | result _ tag =>
    obtain ⟨rfl,valid⟩ := seen
    exact ⟨_,.put _ _ _ (.tag tag) rfl,tr.stored _ _ valid⟩

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
