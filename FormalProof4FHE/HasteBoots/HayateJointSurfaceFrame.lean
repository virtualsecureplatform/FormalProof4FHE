module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceSchedule
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceHandoff

@[expose] public section
/-! Record one role through the PCS call. The schedule check ends exactly where the opening starts, and the proof argument is the original role payload. -/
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

open HayateRustSchedule (checker)

structure Span (α S : Type) where
  call : Call α
  values : Local α
  events : List (Event (Call α))
  start : S
  beforeCompare : S
  afterCompare : S
  beforeCheck : S
  beforePCS : S
  stop : S
  checked : Call α
  pcs : Call α

namespace Span
variable (f : Span α S)

abbrev atCall (m : Model α) (fx : Effects α S) (b : Bool) (k : Entry) :=
  At m fx b k f.call f.values f.events

structure Valid (m : Model α) (fx : Effects α S) (b : Bool) (k : Entry) : Prop where
  caller : Record library m (role b k) f.call f.values f.events
  first : Chain (f.atCall m fx b k) (head b k) f.start f.beforeCompare
  compare : f.atCall m fx b k (compareId b k) f.beforeCompare f.afterCompare
  stages : Chain (f.atCall m fx b k) (preparation b k) f.afterCompare f.beforeCheck
  fields : Fields m b k f.call f.checked f.values
  check : Run library m fx (.foreign checker) f.checked f.beforeCheck f.beforePCS
  paramsArg : f.pcs.arg 0 = (params b f.call).get 0
  proofArg : f.pcs.arg 5 = opening b k f.call
  roots : f.pcs.arg 2 = f.checked.out.get 0
  claims : f.pcs.arg 3 =
    (if singleGate k then f.checked.arg 10 else f.checked.out.get 1)
  layouts : f.pcs.arg 4 =
    (if b then .variant 1 [f.checked.out.get 2] else .variant 0 [])
  verify : Run library m fx (.foreign verifyProjected) f.pcs f.beforePCS f.stop

end Span

theorem role_run (cfg : b = true → lifted ((params b a).get 0))
    (h : Run library m fx (.body (role b k)) a x y) :
    ∃ f : Span α S, f.call = a ∧ f.start = x ∧ f.Valid m fx b k ∧
      Chain (f.atCall m fx b k) (finish b k) f.stop y := by
  obtain ⟨r,t,record',u,v,w,z,first,compare,body,openAt,last⟩ := route cfg h
  rw [last_check] at body
  obtain ⟨q,prep,check⟩ := body.split
  obtain ⟨stop,slot,rest⟩ := check.next
  rw [rest.done] at slot
  obtain ⟨c,inputs,accepted,d,ps,proof,rs,claims,maps,verify⟩ := scheduled slot openAt
  exact ⟨⟨a,r,t,x,u,v,q,w,z,c,d⟩,rfl,rfl,
    ⟨record',first,compare,prep,inputs,accepted,ps,proof,rs,claims,maps,verify⟩,last⟩

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
