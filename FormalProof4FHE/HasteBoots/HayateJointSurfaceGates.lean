module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceCounts

@[expose] public section
/-! Recover the number of switching gates from the successful length test on the rotation accumulators. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls HayateRustFlow HayateRustRun HayateRustChain
open HayateRustEntry HayateRustAccepted
open HayateRustDeferred (path)
open HayateRustRoles (singleGate handoffId keyId keySlot mainSlot)
open HayateRustVerifiers (role params setup packet gates opening comparisons head beforeOpening
  finish offset configId countId compareId checkId openId program Present from_path)

set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

variable {α S : Type} {m : Model α} {fx : Effects α S} {a : Call α} {r : Local α}
    {t : List (Event (Call α))} {b : Bool} {k : Entry} {s : Surface} {x y z : S}

variable {e : Trace α S} {f : Span α S}

theorem Span.Valid.accumulators (ok : f.Valid m fx true k) (multi : singleGate k = false) :
    ((f.call.arg 3).get 3).len = (f.call.arg 2).len := by
  have h := ok.caller
  by_contra ne
  cases k
  · contradiction
  · have tests := fused.tests (f := fun g => g.admits (eval m f.call f.values g.expr).tag) h.control
    have pass := tests 7 (by decide)
      ⟨23,25,.unequal (.length (.field 3 (.arg 3))) (.length (.arg 2)),false,[1]⟩ rfl
    simp [Guard.admits,eval,Value.num,Value.tag,ne] at pass
  · have tests := prefixed.tests (f := fun g => g.admits (eval m f.call f.values g.expr).tag) h.control
    have pass := tests 7 (by decide)
      ⟨83,86,.unequal (.length (.field 3 (.arg 3))) (.length (.arg 2)),false,[1]⟩ rfl
    simp [Guard.admits,eval,Value.num,Value.tag,ne] at pass

theorem Trace.Accepted.gates_match (ok : e.Accepted m fx s a x y) :
    gates false s.kind e.right.call = gates true s.kind e.left.call := by
  simp only [gates,Bool.false_eq_true,ite_false,ite_true,ok.handoff.input]
  cases h : singleGate s.kind
  · exact ok.rotation.accumulators h
  rfl

theorem Trace.Accepted.same_count (ok : e.Accepted m fx s a x y) :
    e.right.checked.arg 4 = e.left.checked.arg 4 := by
  rw [ok.switching.fields.count,ok.rotation.fields.count,ok.gates_match]

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
