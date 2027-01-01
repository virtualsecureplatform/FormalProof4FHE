module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesKeyOrder

@[expose] public section
/-! The operation counts agree with every single and batched role. -/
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
variable {header : Bytes} {last product finals : List Token}

open HayateSchedule (mainEarly fusedLate prefixLate keyEarly keyLate)

theorem batch_trials (b : Batch) : trials b.gates = 6 := by
  have gt := b.multiple
  exact ite_eq_right (show b.pred+1 ≠ 1 by omega)

theorem batch_front (b : Batch) (n : ℕ) :
    frontDraws b.gates n = (HayateProducts.calls n).length := by
  have gt := b.multiple
  rw [frontDraws,ite_eq_right (show b.pred+1 ≠ 1 by omega),(HayateProducts.count n).1]

theorem fused_lengths (b : Batch) (g : ℕ) :
    frontDraws b.gates 17 = (Spec.fused b g).xs.length ∧
    b.gates*37 = (Spec.fused b g).ys.length := by
  refine ⟨batch_front b 17,?_⟩
  change _ = (fusedLate b.gates).length
  rw [fusedLate,(HayateCollect.counts ..).1,List.length_append,
    List.length_replicate,List.length_replicate]

theorem prefix_lengths (b : Batch) (g : ℕ) :
    frontDraws b.gates 17 = (Spec.prefixed b g).xs.length ∧
    17+b.bits+2+8 = (Spec.prefixed b g).ys.length := by
  refine ⟨batch_front b 17,?_⟩
  change _ = (prefixLate b.bits).length
  rw [prefixLate,List.length_append,List.length_replicate,List.length_replicate]

theorem key_lengths (b : Batch) (g : ℕ) (v : Version) :
    digitDraws b.gates + frontDraws b.gates 7 = (Spec.switching b g v).xs.length ∧
    b.gates*9 = (Spec.switching b g v).ys.length := by
  constructor
  · change _ = (keyEarly b.gates).length
    rw [keyEarly,List.length_append,batch_front]
    rfl
  change _ = (keyLate b.gates).length
  rw [keyLate,(HayateCollect.counts ..).1,List.length_replicate]

theorem one_fused_lengths (g : ℕ) :
    frontDraws 1 17 = (Spec.single16 g).xs.length ∧
    1*37 = (Spec.single16 g).ys.length := ⟨rfl,rfl⟩

theorem one_prefix_lengths (g : ℕ) :
    frontDraws 1 17 = (Spec.single17 g).xs.length ∧
    17+0+2+8 = (Spec.single17 g).ys.length := ⟨rfl,rfl⟩

theorem one_key_lengths (g : ℕ) (v : Version) :
    digitDraws 1 + frontDraws 1 7 = (Spec.singleSwitch g v).xs.length ∧
    1*9 = (Spec.singleSwitch g v).ys.length := ⟨rfl,rfl⟩
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
