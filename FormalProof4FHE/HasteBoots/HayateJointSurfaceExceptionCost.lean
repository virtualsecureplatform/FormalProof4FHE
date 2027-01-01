module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceExceptionFlag

@[expose] public section
/-! Pay for the finite-tape test inside the existing two-role verifier budget. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateDesign (Setup)
open InputIndexedOracle (World law)
open HayateAverage (mean)
open HayateWave (mass cut)
open MeasureTheory
open HayateRustCalls (Value)
open TranscriptFrame (lengthLimit)
open ByteOracle.Xof (Long Output risk oracle)
open ByteOracle.Xof.Deferred.Packed (Suite wrong)
open ByteOracle.Xof.Deferred.Packed.Adaptive
open scoped Classical
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

variable {L n k : ℕ} {α S D E R : Type} {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k}
    {cfg : Suite l r} {key : Setup → HayateStatementWords.Key} {obj : Setup → Bool → Value α}
    {program : Setup → Output L R → Drivers L α D E}
open ByteOracle.Xof.Deferred.Packed
open Submission (full full_limit)
open ByteOracle.Xof (Event table)
open Inventory (Labels derive load)
open Wire.Replay.Single.Xof (hash)
open Filter
variable {event : Event full R} {a : Setup} {w : World} {pk : HayateStatementWords.Key}

open Wire (Bytes)
open ByteOracle (Outer on_outer)
open ByteOracle renaming outer → outerKey
open ByteOracle.Xof (response)
open HayateCallList (effective)
open HayateFramed (adjacent)
open HayateProfiles renaming Tape → DrawTape
open HayateQuantumFold (scalar)
open HayateRustAccess (page)
open HayateWide (Reads)
variable {xs ys : List Bytes} {x y : Bytes} {log : CallLog α}


namespace Audit

/-- A challenge is excluded from the digest receipt. The old allowance for
the receipt can therefore pay for reading the challenge instead. -/
theorem disjoint (xs : List Bytes) :
    (xs.filter fun x => decide (CircuitFlow.retained x)).length +
      (effective xs).length ≤ xs.length := by
  unfold effective
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    by_cases h : HayateDomains.challenge x
    · have off : ¬CircuitFlow.retained x := fun r => r.2 h
      simp only [List.filter_cons,decide_eq_true_eq,h,off,ite_false,ite_true,List.length_cons]
      omega
    by_cases ok : CircuitFlow.retained x
    · simp only [List.filter_cons,decide_eq_true_eq,h,ok,ite_false,ite_true,List.length_cons]
      omega
    simp only [List.filter_cons,decide_eq_true_eq,h,ok,ite_false,List.length_cons]
    omega

end Audit

namespace CallLog
open Audit (indices)

def checkedDraws (log : CallLog α) : List (Outer full) :=
  log.openings.flatMap (fun leg => indices leg.2)

theorem pair_draws (p q : ArgumentsAt α) :
    (pair p q xs ys).checkedDraws = indices xs ++ indices ys := by
  simp only [checkedDraws,pair,List.flatMap_cons,List.flatMap_nil,List.append_nil]

variable {call : Pair cfg a w} {bs cs : Bytes} {claim : Circuit.Statement k}
    {stream : HayatePayload.Stream} {p : Game.ReaderPair α}

theorem Indexed.scan_length (idx : log.Indexed obj call bs cs) :
    log.checkedDraws.length = (indices call.left.calls).length +
      (indices call.right.calls).length := by
  obtain ⟨_,_,eq,_⟩ := idx
  rw [eq,pair_draws,List.length_append]

theorem Indexed.audit_cost (idx : log.Indexed obj call bs cs)
    (ok : call.Checked pk (shown full call []) claim stream bs cs) :
    Submission.price call pk + log.checkedDraws.length ≤
      3 * (call.left.calls.length + call.right.calls.length) + 19304748 := by
  rw [Submission.price_eq,Pair.inputs,List.length_append,List.length_append,
    Pair.prepare,PublicRows.count_both,idx.scan_length]
  have left := (call.left.price
    (Notice.RoleReader.shape cfg.small ok.rotation.shape ok.rotation.cap).1 ok.rotation.opening).1
  have right := (call.right.price
    (Notice.RoleReader.shape cfg.small ok.switching.shape ok.switching.cap).1 ok.switching.opening).1
  change _ ≤ (call.left.calls.filter fun x => decide (CircuitFlow.retained x)).length + 4524251 at left
  change _ ≤ (call.right.calls.filter fun x => decide (CircuitFlow.retained x)).length + 3014493 at right
  have a := Audit.disjoint call.left.calls
  have b := Audit.disjoint call.right.calls
  have c := Audit.length (xs := call.left.calls)
  have d := Audit.length (xs := call.right.calls)
  omega

theorem Indexed.total (idx : log.Indexed obj call bs cs) (bound : log.within)
    (ok : call.Checked pk (shown full call []) claim stream bs cs) :
    7 + 2113565 + log.charge + (log.checkedDraws.length + reviewCost call pk) ≤ 2^40 := by
  rw [within,idx.charge_eq,Nat.add_sub_cancel] at bound
  have eq := idx.cost (pk := pk)
  have le := idx.audit_cost ok
  omega

end CallLog

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
