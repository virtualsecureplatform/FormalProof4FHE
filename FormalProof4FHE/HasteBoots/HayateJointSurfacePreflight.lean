module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceUniform

@[expose] public section
/-! Read the scalar rotation sizes, scalar key evaluations and both gate counts from mandatory Rust branches. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls HayateRustFlow HayateRustRun HayateRustChain
open HayateRustAccepted (Surface)
set_option maxHeartbeats 3600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

variable {α S : Type} {m : Model α} {fx : Effects α S} {k : HayateRustEntry.Entry}

open HayateRustEntry (Entry)
open HayateRustRoles (singleGate)
open HayateRustVerifiers (packet setup gates)
variable {f : Span α S}
namespace Span.Valid

theorem direct_sizes (ok : f.Valid m fx true .direct16) (methods : Columns.Methods m)
    (pub : Columns.Public true (setup true f.call)) :
    ((packet true f.call).get 1).len = 17 ∧ ((packet true f.call).get 3).len = 2048 := by
  have tests := direct.tests (f := fun g => g.admits (eval m f.call f.values g.expr).tag)
    ok.caller.control
  have digits : f.values 6 = .word 8 := Columns.count_result methods pub ok.count
  have ring : ((f.call.arg 1).get 0).get 0 = .word 1024 := pub.ring
  constructor
  · have pass := tests 1 (by decide)
      ⟨68,71,.unequal (.length (.field 1 (.arg 3)))
        (.add (.mul (.size 2) (.ret 6)) (.size 1)),false,[1]⟩ rfl
    simpa [Guard.admits,eval,Value.num,Value.tag,digits,packet] using pass
  have pass := tests 3 (by decide)
    ⟨73,76,.unequal (.length (.field 3 (.arg 3)))
      (.mul (.size 2) (.field 0 (.field 0 (.arg 1)))),false,[1]⟩ rfl
  simpa [Guard.admits,eval,Value.num,Value.tag,ring,packet] using pass

theorem key_digits (ok : f.Valid m fx false .direct16) (methods : Columns.Methods m)
    (pub : Columns.Public false (setup false f.call)) :
    ((packet false f.call).get 1).len = 13 := by
  have tests := key.tests (f := fun g => g.admits (eval m f.call f.values g.expr).tag)
    ok.caller.control
  have digits : f.values 3 = .word 13 := Columns.count_result methods pub ok.count
  have pass := tests 1 (by decide)
    ⟨52,55,.unequal (.length (.field 1 (.arg 6))) (.ret 3),false,[1]⟩ rfl
  simpa [Guard.admits,eval,Value.num,Value.tag,digits,packet] using pass

theorem key_outer (ok : f.Valid m fx false k) (multi : singleGate k = false) :
    ((packet false f.call).get 0).len = gates false k f.call ∧
      (((packet false f.call).get 3).get 0).len = gates false k f.call := by
  have run : Record library m keyBatch.id f.call f.values f.events := by
    cases k <;> first | contradiction | exact ok.caller
  have tests := keyBatch.tests (f := fun g => g.admits (eval m f.call f.values g.expr).tag)
    run.control
  constructor
  · have pass := tests 7 (by decide)
      ⟨19,21,.unequal (.length (.field 0 (.arg 6))) (.length (.arg 3)),false,[1]⟩ rfl
    simpa [Guard.admits,eval,Value.num,Value.tag,packet,gates,multi] using pass
  have pass := tests 13 (by decide)
    ⟨31,33,.unequal (.length (.field 0 (.field 3 (.arg 6)))) (.length (.arg 3)),false,[1]⟩ rfl
  simpa [Guard.admits,eval,Value.num,Value.tag,packet,gates,multi] using pass

end Span.Valid

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
