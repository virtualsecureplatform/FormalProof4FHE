module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceAccepted

@[expose] public section
/-! The live role-specific digit count comes from the public setup supplied at the caller. -/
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

open HayateRustDirect (decomp keyDigits)
open HayateRustChecks (digits)
open HayateRustSchedule (Digits)

theorem configured (h : Chain (At m fx b k a r t) (head b k) x y) :
    ∃ c u v, c.arg 0 = (setup b a).get 0 ∧ r (configId b k) = c.out ∧
      Run library m fx (.foreign (decomp b)) c u v := by
  have seen : Present (configId b k) (head b k) := by
    cases b <;> cases k <;> simp [Present,head,path,configId,offset,singleGate]
  obtain ⟨u,v,c,_,⟨out,_,args⟩,run⟩ := from_path h seen
  cases b <;> cases k <;> exact ⟨c,u,v,args.1,out,run⟩

theorem counted (h : Chain (At m fx b k a r t) (head b k) x y) :
    ∃ c u v, c.arg 0 = (if b then r (configId b k) else (setup b a).get 0) ∧
      r (countId b k) = c.out ∧
      Run library m fx (.foreign (if b then digits else keyDigits)) c u v := by
  have seen : Present (countId b k) (head b k) := by
    cases b <;> cases k <;> simp [Present,head,path,countId,offset,singleGate]
  obtain ⟨u,v,c,_,⟨out,_,args⟩,run⟩ := from_path h seen
  cases b <;> cases k <;> exact ⟨c,u,v,args.1,out,run⟩

namespace Span.Valid
variable {f : Span α S} (ok : f.Valid m fx b k)
include ok

theorem count : Digits m b ((setup b f.call).get 0) (f.values (countId b k)) := by
  obtain ⟨c,_,_,arg,out,run⟩ := counted ok.first
  cases b
  · exact ⟨c,run.returns.primitive_call,arg,out.symm⟩
  obtain ⟨d,_,_,cfg,res,call⟩ := configured ok.first
  exact ⟨_,⟨d,call.returns.primitive_call,cfg,res.symm⟩,
    c,run.returns.primitive_call,arg,out.symm⟩

theorem digits_checked : Digits m b ((setup b f.call).get 0) (f.checked.arg 2) := by
  rw [ok.fields.digits]
  exact ok.count

end Span.Valid

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
