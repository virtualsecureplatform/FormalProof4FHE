module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePhysicalDimensions

@[expose] public section
/-! Compute the ordinary oracle charge separately from the two opening calls. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

open InputIndexedOracle (World)
open Wire (Bytes)
open HayateRustTokens (Token Event)
open HayateFlow (Cursor)
namespace Caller
variable {α : Type} {w : World} {x y u z : Cursor} {t : Token} {ts us : List Token}
    {xs ys : List Bytes} {log : CallLog α} {first second : ArgumentsAt α}


namespace Accounting

def queries : Token → ℕ
  | .append .. => 0
  | .field .. => 2
  | _ => 1

def spent (ts : List Token) := (ts.map queries).sum

theorem count_event (sent : Event w x t y xs) : xs.length = queries t := by
  cases sent <;> rfl

theorem count_trace (sent : HayateRustTokens.Trace w x ts y xs) : xs.length = spent ts := by
  induction sent with
  | nil => rfl
  | cons first _ ih =>
    rw [List.length_append,count_event first,ih]
    rfl

theorem spent_append (ts us : List Token) : spent (ts ++ us) = spent ts + spent us := by
  rw [spent,List.map_append,List.sum_append]
  rfl

theorem spent_bound (ts : List Token) : spent ts ≤ 2*ts.length := by
  induction ts with
  | nil => simp [spent]
  | cons t ts ih =>
    have le : queries t ≤ 2 := by cases t <;> simp [queries]
    change queries t + spent ts ≤ _
    rw [List.length_cons]
    omega

end Accounting

open Accounting (spent)

/-- The branch that flags a sampling exception is charged too. The input
lengths are recovered from the primitive calls, even on that branch. -/
theorem CallLog.within_of_spent (recorded : log = pair first second xs ys)
    (left : HayateRustTokens.Trace w x ts y xs) (right : HayateRustTokens.Trace w u us z ys)
    (budget : spent ts + spent us ≤ 2^38) : log.within := by
  rw [within,recorded,pair_charge,Accounting.count_trace left,Accounting.count_trace right]
  omega

theorem CallLog.within_of_tokens (recorded : log = pair first second xs ys)
    (left : HayateRustTokens.Trace w x ts y xs) (right : HayateRustTokens.Trace w u us z ys)
    (budget : ts.length + us.length ≤ 2^37) : log.within := by
  apply within_of_spent recorded left right
  have a := Accounting.spent_bound ts
  have b := Accounting.spent_bound us
  omega

end Caller

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
