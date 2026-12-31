module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceRoutes

@[expose] public section
/-! Read back the selected declaration, form, and physical arity from each Rust operand list. Private calls have no foreign alternative. -/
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

theorem arguments (got : prepare mem inv = some (req,after)) :
    req.values.length = inv.args.length := (HayateRustUllbcCall.prepared got).2.1

theorem unlabelled (ok : coding i j inv = true) (got : prepare mem inv = some (req,after))
    (quiet : reference (siteHooks i j) = none) :
    implementation i j req.func = none := by
  rw [(resolve_call ok got).1,quiet]
  rfl

theorem labelled (ok : coding i j inv = true) (got : prepare mem inv = some (req,after))
    (label : reference (siteHooks i j) = some ref) :
    implementation i j req.func = body (site i ref).target ∧
    ∃ es, (site i ref).operands[ref.form]? = some es ∧ es.length = req.values.length := by
  obtain ⟨target,shape⟩ := resolve_call ok got
  rw [label,Option.bind_some] at target
  have size := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (shape ref label)).1
  obtain ⟨es,h,eq⟩ := Option.map_eq_some_iff.mp size
  exact ⟨target,es,h,eq.trans (arguments got).symm⟩

theorem private_call (ok : coding i j inv = true) (got : prepare mem inv = some (req,after))
    (label : reference (siteHooks i j) = some ref) (dest : (site i ref).target = .body k) :
    implementation i j req.func = some k ∧ k < count ∧
      declaration i j inv.func = some (sourceBody k).decl ∧
      req.values.length = (sourceBody k).arity := by
  have target := (labelled ok got label).1
  rw [dest,body] at target
  obtain ⟨hit,decl⟩ := route_iff.mp ((resolved i j got).symm.trans target)
  have size := (Bool.and_eq_true_iff.mp ((resolve_call ok got).2 ref label)).2
  rw [dest] at size
  exact ⟨target,hit,decl,(arguments got).trans
    (beq_iff_eq.mp (Bool.and_eq_true_iff.mp size).2).symm⟩

theorem imported_call (ok : coding i j inv = true) (got : prepare mem inv = some (req,after))
    (label : reference (siteHooks i j) = some ref) {name : String}
    (dest : (site i ref).target = .foreign name) :
    implementation i j req.func = none ∧ ∃ ext, External.atBlock i j = some ext ∧
      declaration i j inv.func = some ext.functionId ∧ ext.letter = ref.letter ∧
      ext.decl.symbol = name ∧ ext.decl.inputs.length = req.values.length := by
  have target := (labelled ok got label).1
  rw [dest,body] at target
  have size := (Bool.and_eq_true_iff.mp ((resolve_call ok got).2 ref label)).2
  rw [dest] at size
  change external i j inv ref name = true at size
  unfold external at size
  split at size
  · contradiction
  rename_i ext hit
  simp only [Bool.and_eq_true,beq_iff_eq] at size
  exact ⟨target,ext,hit,size.1.1.1,size.1.1.2,size.1.2,size.2.trans (arguments got).symm⟩

theorem no_fallback (ok : coding i j inv = true) (got : prepare mem inv = some (req,after))
    (code : implementation i j req.func = some k) :
    ∃ ref, reference (siteHooks i j) = some ref ∧ (site i ref).target = .body k := by
  rw [(resolve_call ok got).1] at code
  obtain ⟨r,label,id⟩ := Option.bind_eq_some_iff.mp code
  refine ⟨r,label,?_⟩
  cases h : (site i r).target <;> rw [h,body] at id <;> cases id
  rfl

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
