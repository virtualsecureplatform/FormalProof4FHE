module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceTargets

@[expose] public section
/-! Check the call targets, form lengths and private arities against every normal invocation. An erased call can never select a private body. -/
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

/-- Only real call terminators go through function dispatch. Boolean
comparisons and return markers are handled at the enclosing block. -/
def reference : Hook → Option SiteRef
  | .visit ref | .call ref | .predicate ref => some ref
  | _ => none

def body : HayateRustCalls.Target → Option Nat
  | .body k => some k
  | .foreign _ => none

def site (i : Nat) (ref : SiteRef) := (methods i).sites ref.letter

def supported (inv : Invocation) : Bool :=
  match inv.func with
  | .indirect _ => false
  | _ => inv.dest.direct.isSome

def external (i j : Nat) (inv : Invocation) (ref : SiteRef) (name : String) : Bool :=
  match External.atBlock i j with
  | none => false
  | some link =>
    declaration i j inv.func == some link.functionId &&
    link.letter == ref.letter && link.decl.symbol == name &&
    link.decl.inputs.length == inv.args.length

def callShape (i j : Nat) (inv : Invocation) (ref : SiteRef) : Bool :=
  let actual := site i ref
  ((actual.operands[ref.form]?).map List.length == some inv.args.length) &&
    match actual.target with
    | .body k => decide (k < count) && (sourceBody k).arity == inv.args.length
    | .foreign name => external i j inv ref name

def coding (i j : Nat) (inv : Invocation) : Bool :=
  supported inv && match siteHooks i j with
    | .off => (route i j inv.func).isNone
    | .call ref | .visit ref | .predicate ref =>
      route i j inv.func == body (site i ref).target && callShape i j inv ref
    | _ => false

def linked (i : Nat) (raw : BasicBlock) :=
  match raw.exit with
  | .call inv .. => coding i raw.number inv
  | _ => true

def calls (i : Nat) :=
  (sourceBody i).blocks.filterMap fun b =>
    match b.exit with
    | .call inv .. => some (b.number,inv)
    | _ => none

def internal (i j : Nat) (inv : Invocation) : Bool :=
  (route i j inv.func).isSome

def tableSize (check : Nat → Nat → Invocation → Bool) : Nat :=
  (List.range count).foldl (fun z i => z + (calls i).countP fun c => check i c.1 c.2) 0

set_option maxHeartbeats 135000000 in
set_option maxRecDepth 72000 in
theorem links :
    (List.range count).all (fun i => (sourceBody i).blocks.all (linked i)) = true := by
  decide +kernel

set_option maxHeartbeats 95000000 in
set_option maxRecDepth 70000 in
theorem census :
    tableSize (fun _ _ _ => true) = 2302 ∧
      tableSize internal = 153 ∧
      tableSize (fun i j _ => (External.atBlock i j).isSome) = 315 := by
  decide +kernel

theorem coherent (top : i < count) (hit : source i j = some raw)
    (last : raw.exit = .call inv k u) : coding i j inv = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp links i (List.mem_range.mpr top))
    raw (List.mem_of_find?_eq_some hit)
  rwa [linked,last,number hit] at h

theorem addressable (ok : coding i j inv = true) : ∃ d, inv.dest.direct = some d := by
  have h := (Bool.and_eq_true_iff.mp ok).1
  cases e : inv.func <;> rw [supported,e] at h <;> try contradiction
  all_goals exact Option.isSome_iff_exists.mp h

theorem resolve_call (ok : coding i j inv = true) (got : prepare mem inv = some (req,after)) :
    implementation i j req.func = (reference (siteHooks i j)).bind
        (fun ref => body (site i ref).target) ∧
      ∀ ref, reference (siteHooks i j) = some ref → callShape i j inv ref = true := by
  rw [resolved i j got]
  have h := (Bool.and_eq_true_iff.mp ok).2
  cases e : siteHooks i j <;> rw [e] at h <;> try contradiction
  · exact ⟨Option.isNone_iff_eq_none.mp h,by intro r eq; contradiction⟩
  all_goals
    obtain ⟨eq,pass⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨beq_iff_eq.mp eq,by intro r same; cases same;exact pass⟩

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
