module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceShortCircuit
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceRadix

@[expose] public section
/-! Accepted direct calls consume the actual numbers of coefficient, public and borrow columns. Both computed borrow lengths are positive. -/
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

open HayateRustDirect (early Loaded)
open Columns (Methods plan Public number later)

theorem early_count (b : Bool) : early b (number b) = (plan b).early := by
  cases b <;> rfl

theorem later_ne_zero (b : Bool) : later b ≠ 0 := by
  cases b <;> decide

variable {f : Span α S} (src : Methods m) (cfg : Public b (setup b f.call))
include src cfg

theorem Span.Valid.digit_count (ok : f.Valid m fx b k) :
    f.checked.arg 2 = .word (number b) :=
  Columns.count_result src cfg ok.digits_checked

theorem Span.Valid.loaded_count (ok : f.Valid m fx b .direct16) :
    (f.values (keyOracles b)).len = (plan b).keys := by
  obtain ⟨c,call,_,key,arg⟩ := ok.column_call
  rw [arg,src.keys c call,key]
  exact cfg.roots

theorem Span.Valid.late_count (ok : f.Valid m fx b .direct16) :
    ((comparisons b f.call).get 0).len = later b :=
  Columns.borrow_length src cfg ok.borrowed.1 ok.borrowed.2.1

theorem Span.Valid.group (ok : f.Valid m fx b .direct16) :
    Group m (f.pcs.arg 0) (f.pcs.arg 5) (plan b).early (plan b).keys (later b) := by
  have late := ok.late_count src cfg
  have h := group_called ok.caller (late ▸ later_ne_zero b)
  rw [Columns.count_result src cfg ok.count,Value.num,early_count,ok.loaded_count src cfg,late] at h
  rwa [ok.paramsArg,ok.proofArg]

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
