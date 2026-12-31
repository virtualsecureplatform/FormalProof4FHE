module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceTyped

@[expose] public section
/-! Recover the selected version, profile and vector counts from the pre-opening caller branches. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls HayateRustFlow HayateRustRun HayateRustChain
open HayateRustEntry HayateRustAccepted
open HayateRustDeferred (path)
open HayateRustRoles (singleGate version)
open HayateRustVerifiers (gates head from_path Present)
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {α S : Type} {m : Model α} {fx : Effects α S} {a : Call α} {r : Local α}
    {t : List (Event (Call α))} {b : Bool} {k : Entry} {s : Surface} {x y z : S}
    {e : Trace α S} {f : Span α S}

theorem tested (pre : Chain (At m fx true k a r t) (head true k) x y) :
    (a.arg 3).get 0 = m.named (version k) := by
  have found : Present 1 (head true k) := by cases k <;> simp [Present,head,path]
  obtain ⟨_,_,_,_,⟨_,eq,args⟩,_⟩ := from_path pre found
  cases k <;> exact args.1.symm.trans (Eq.trans eq args.2.1)

theorem Trace.Accepted.versions (ok : e.Accepted m fx s a x y) :
    (submitted s (a.arg 3)).get 0 = (a.arg 1).get 0 ∧
      ((submitted s (a.arg 3)).get 1).get 0 = m.named (version s.kind) := by
  rw [←ok.arguments.payloadArg]
  exact ⟨ok.arguments.profile.proofId,tested ok.rotation.first⟩

theorem Span.Valid.positive (ok : f.Valid m fx true k) :
    1 ≤ gates true k f.call := by
  have h := ok.caller
  cases k
  · exact le_rfl
  · have tests := fused.tests (f := fun g => g.admits (eval m f.call f.values g.expr).tag) h.control
    have pass := tests 1 (by decide) ⟨6,11,.length (.arg 2),false,[0]⟩ rfl
    simp [Guard.admits,eval,Value.tag] at pass
    change 1 ≤ (f.call.arg 2).len
    omega
  have tests := prefixed.tests (f := fun g => g.admits (eval m f.call f.values g.expr).tag) h.control
  have pass := tests 1 (by decide) ⟨6,11,.length (.arg 2),false,[0]⟩ rfl
  simp [Guard.admits,eval,Value.tag] at pass
  change 1 ≤ (f.call.arg 2).len
  omega

theorem Span.Valid.prefixSize (ok : f.Valid m fx true .general17) :
    ((f.call.arg 3).get 1).num = (f.call.arg 2).len := by
  have tests := prefixed.tests (f := fun g => g.admits (eval m f.call f.values g.expr).tag) ok.caller.control
  have pass := tests 3 (by decide)
    ⟨11,16,.unequal (.field 1 (.arg 3)) (.length (.arg 2)),false,[1]⟩ rfl
  simpa [Guard.admits,eval,Value.num,Value.tag] using pass

theorem Span.Valid.batchSize (ok : f.Valid m fx true .batch) :
    ∀ i ∈ [1,2,3,6,7], ((f.call.arg 3).get i).len = (f.call.arg 2).len := by
  have tests := fused.tests (f := fun g => g.admits (eval m f.call f.values g.expr).tag) ok.caller.control
  intro i mem
  simp at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · have pass := tests 3 (by decide)
      ⟨15,18,.unequal (.length (.field 1 (.arg 3))) (.length (.arg 2)),false,[1]⟩ rfl
    simpa [Guard.admits,eval,Value.num,Value.tag] using pass
  · have pass := tests 5 (by decide)
      ⟨20,22,.unequal (.length (.field 2 (.arg 3))) (.length (.arg 2)),false,[1]⟩ rfl
    simpa [Guard.admits,eval,Value.num,Value.tag] using pass
  · exact ok.accumulators rfl
  · have pass := tests 9 (by decide)
      ⟨26,28,.unequal (.length (.field 6 (.arg 3))) (.length (.arg 2)),false,[1]⟩ rfl
    simpa [Guard.admits,eval,Value.num,Value.tag] using pass
  have pass := tests 11 (by decide)
    ⟨29,31,.unequal (.length (.field 7 (.arg 3))) (.length (.arg 2)),false,[1]⟩ rfl
  simpa [Guard.admits,eval,Value.num,Value.tag] using pass

theorem Span.Valid.commitments (ok : f.Valid m fx true k) (many : singleGate k = false) :
    ((f.call.arg 3).get (if prefixed k then 2 else 1)).len = (f.call.arg 2).len ∧
      (((f.call.arg 3).get 5).get 0).len = (f.call.arg 2).len := by
  cases k
  · contradiction
  · have tests := fused.tests (f := fun g => g.admits (eval m f.call f.values g.expr).tag) ok.caller.control
    have pass := tests 13 (by decide)
      ⟨32,34,.unequal (.length (.field 0 (.field 5 (.arg 3)))) (.length (.arg 2)),false,[1]⟩ rfl
    refine ⟨ok.batchSize 1 (by simp),?_⟩
    simpa [Guard.admits,eval,Value.num,Value.tag] using pass
  have tests := prefixed.tests (f := fun g => g.admits (eval m f.call f.values g.expr).tag) ok.caller.control
  constructor
  · have pass := tests 5 (by decide)
      ⟨79,81,.unequal (.length (.field 2 (.arg 3))) (.length (.arg 2)),false,[1]⟩ rfl
    simpa [Guard.admits,eval,Value.num,Value.tag,prefixed] using pass
  have pass := tests 9 (by decide)
    ⟨88,90,.unequal (.length (.field 0 (.field 5 (.arg 3)))) (.length (.arg 2)),false,[1]⟩ rfl
  simpa [Guard.admits,eval,Value.num,Value.tag] using pass

namespace Trace.Accepted
variable (ok : e.Accepted m fx s a x y) (adapt : Adaptation m)
    (width : (((a.arg 1).get 2).get 0).get 1 = .word 728)
include ok adapt width

theorem positive : 1 ≤ size s (a.arg 2) := by
  rw [←adapt.count width ok.input]
  exact ok.rotation.positive

theorem many (batch : singleGate s.kind = false) :
    let d := (submitted s (a.arg 3)).get 1
    let n := size s (a.arg 2)
    (d.get 3).len = n ∧ (d.get (if prefixed s.kind then 2 else 1)).len = n ∧
      ((d.get 5).get 0).len = n := by
  dsimp only
  rw [←ok.arguments.payloadArg,←adapt.count width ok.input,gates,batch]
  exact ⟨ok.rotation.accumulators batch,ok.rotation.commitments batch⟩

theorem declared (v : s.kind = .general17) :
    (((submitted s (a.arg 3)).get 1).get 1).num = size s (a.arg 2) := by
  have h := ok.rotation
  rw [←ok.arguments.payloadArg,←adapt.count width ok.input,v]
  rw [v] at h
  exact h.prefixSize

end Trace.Accepted

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
