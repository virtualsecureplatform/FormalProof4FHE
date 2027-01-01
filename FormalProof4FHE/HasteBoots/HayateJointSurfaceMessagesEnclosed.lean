module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePrefixAcross

@[expose] public section
/-! Obtain lookup coverage from feedback for the first candidate challenge pairs only. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
set_option exponentiation.threshold 1024

open Wire (Bytes)
open NativeTranscript (utf8)
open HayateRustTokens (Token)
open HayatePayload (Stream fields)
open HayatePackedMessages (Offset)
open HayateRustPrime (firstTag roundTag)
open HayateRustGkr (multiplicities)
namespace Caller.Messages
open Accounting (spent spent_append queries)
variable {key : String} {ts us vs pre post body : List Token} {t : Token}
    {d m r e n s slot h : ℕ} {root page : Stream} {a b data : Bytes}
    {state : Buffer} {o : Offset}
open HayateRustGkr (sourceName expanded)
variable {flat sources : Bytes} {inner : Stream}
open HayateReadProducts renaming start → zeroOffset
variable {rest tail : List Token} {x y : ℕ} {idx : Offset}
open HayateLocations (Version)
open HayateParentBytes (name secondary)
open NativeBatch (parentLabel)
variable {v : Version} {k : ℕ} {op : Opening n}
open Circuit.Replay (Spec)
variable {i : Fin 6} {goal : Circuit.Statement k → Prop} {task : Spec i k goal}
    {l : Circuit.Replay.Rotation k} {q : Circuit.Replay.Key k}
open HayateRustSeries (flatten)
variable {chunks lead turn : Fin k → List Token} {j : Fin k} {p : ℕ}
open Caller.Capped (Known quota)
open InputIndexedOracle (World)
open HayateReadProducts (afterMain)
open HayateNative (Batch)
variable {w : World} {paid : ℕ}
    {shared mid extra late : List Token} {batch : Batch} {g bits : ℕ}
/-- A translated lookup with enough room for the initial challenge pair
of each request. No bound on its full input list is assumed. -/
def Counted (w : World) (task : Spec i k goal) (body : List Token) :=
  ∀ base, Known w base body → base + 4*(task.j+1) ≤ quota →
    Draws.count body = (HayateGkr.calls task.j task.n).length ∧
      ∀ t ∈ body, interior t

theorem known_child (known : Known w paid (linked data flat body sources ++ rest)) :
    Known w (paid+4) body := by
  rw [linked,List.append_assoc] at known
  exact known.front.after

theorem Position.lookup
    (pos : Position key state ts (linked data flat body sources ++ rest)
      task.xs.length o slot h 3) (tag : KeyTag key) (prior : slot ≤ 1)
    (known : Known w paid ts) (small : paid ≤ 2^20)
    (check : Counted w task body) :
    AtLookup state ts body task.xs.length slot data ∧
    Position key state ts rest (lateStart task) o (slot+1) h 3 := by
  have ready : Draws.count body = (HayateGkr.calls task.j task.n).length ∧
      ∀ t ∈ body, interior t := by
    obtain ⟨pre,root,eq,_,_,_,_,_,cost⟩ := pos
    rw [eq] at known
    refine check _ (known_child known.after) ?_
    have width := task.width
    have length := total_limit task
    unfold quota
    unfold total lateStart at length
    omega
  obtain ⟨found,after⟩ := pos.link tag ready.2
  rw [ready.1] at after
  exact ⟨found,after⟩
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
