module
public import FormalProof4FHE.HasteBoots.HayateJointNoticeCall
public import FormalProof4FHE.HasteBoots.HayateJointPriceVectors

@[expose] public section
/-! Price the verifier's digest list, including both fork addresses.
Only the earlier circuit calls vary beyond the role's opening allowance. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open HayateProfiles (Tape)
open HayateCubic (Pool)
open HayateBundles (Tuple)
open HayateGkr (Output)
open HayateHistory (Page)
open HayateBranches (announced)
open NativeBatch.Engine.Context (before circuit ReaderConfig)
open Joint.Early (Header Display)
open Circuit Circuit.Replay
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 1024

namespace Notice
variable {i : Fin 6} {k : ℕ} {goal : Circuit.Statement k → Prop} {task : Spec i k goal}
    {a : Setup}

open HayatePayload (Stream parent child)
open HayateReadPhases (Registry mid middle)
open HayateMultiplicity (Provided)
open HayateGkrMessages (Sent)
variable {f : Fields task}
open HayatePayload (atSlot)
open HayateRepresentable (serial mapped taken)
open HayateReadProducts (start afterMain one common readGate readPrefix readProduct readKeys readGates)
open HayatePackedMessages (Offset Posted)
open HayateLookupSources (rotationPlan switchingPlan)
open HayateMessageRead (both pair_eq)
open HayateLocations (Version)

open NativeBatch.Engine (Context)
open Joint.ByteOracle (Outer outer Hash enc)
open Joint.ByteOracle.Xof (receipt response)
open InputIndexedOracle (World)
open Joint.ByteOracle.Xof.Deferred (Request load messages)
open WhirTableSlots (Tables)
variable {L : ℕ} {off : ℕ} {cfg : NativeBatch.Manifest.Config}
    {source : Parser.Source k} {previous : Fin task.schedule.length →
      (Outer L → HayateProfiles.Tape) → Outer L → K}
    {body : task.P} {draw : Fin task.schedule.length → Outer L}
    {claim : Statement k} {xs : Stream}

open Joint.ByteOracle.Xof.Deferred (CircuitSide slot suffixNames transition frontRun resume reported)
open Joint.ByteOracle.Xof.Submitted (hits)
open HayateLocations (Version)
open HayateStatementWords (Key)
open HayatePublicClaim (normal)
open Headers (Session sourceFor)
open Headers.Session (labeling geometry)
open CircuitFlow (Ready)
open NativeBatch
open HayateRustTokens (Trace Token)
open Wire (Bytes)
open NativeTranscript (Transcript)
variable {v : Version} {rotate : Bool} {s : Spec (Vectors.index rotate) k goal}
    {pk : HayateStatementWords.Key} {small : k ≤ 1024}
    {h : Session v k} {request : Request s.r} {w : World}
    {doc : s.P} {pf : Vectors.Proof} {keys : List (Hash L)}
    {x y dest : HayateFlow.Cursor} {ts : List Token} {calls : List Bytes}
    {addr : Fin s.schedule.length → Outer L}

variable (p : RoleReader v rotate s)
    {cursor : Wire.Replay.Cursor} {parentOut childOut : Transcript}
    {names : Wire.Replay.Names} {bs : Bytes}

open Wire.Replay (Cursor)
open Joint.ByteOracle.Xof.Deferred (early)
open NativeBatch.Engine.Context (depth_of_mode)
open HayateRustFrames (misses)
open HayatePublicClaim (normal)

namespace Execution
variable (e : Execution s a w)

theorem few (ok : e.ctx.Dimensions) : e.request.plan.count ≤ 1024 := by
  let d := e.ctx.original
  have le := sum_le_sum (s := univ) (f := fun _ => 1) (g := d.counts)
    (fun j _ => (ok.valid.sizes j).1)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one,d.total] at le
  exact le.trans e.request.width.isLt

theorem dir_cost (d : e.ctx.Dimensions) : (e.directory d).length ≤ 2048 :=
  (Directory.query_count _ d.valid e.request.fit _).trans (Nat.mul_le_mul_left 2 (e.few d))

def allowance (rotate : Bool) := (if rotate then 4522201 else 3012443) + 2050

theorem price (mode : e.request.plan.layout.lift = rotate)
    (ok : e.accepts bs) :
    e.inputs.length ≤ e.sideCalls.length + allowance rotate ∧
      e.result.draws.length = if rotate then 23 else 9 := by
  have valid := e.passed ok
  obtain ⟨d,_⟩ := valid.1.1.2
  have cost := Vectors.cost valid.2.2
  rw [mode] at cost
  refine ⟨?_,cost.2⟩
  rw [inputs,dite_eq_left d]
  simp only [List.length_append,List.length_singleton,allowance]
  have := e.dir_cost d
  omega

theorem side_bound {w : World} {x y : HayateFlow.Cursor}
    (run : Trace w x ts y calls) : calls.length ≤ ts.length * 2 := by
  induction run with
  | nil => simp
  | @cons x y z t ts xs ys call _ ih =>
    have h : xs.length ≤ 2 := by cases call <;> simp
    rw [List.length_append,List.length_cons]
    omega

theorem token_cost (mode : e.request.plan.layout.lift = rotate)
    (ok : e.accepts bs) (run : Trace w x e.tokens e.stop e.calls) :
    e.inputs.length ≤ e.tokens.length * 2 + allowance rotate :=
  (e.price mode ok).1.trans (Nat.add_le_add_right ((List.length_filter_le _ _).trans
    (side_bound run)) _)

end Execution

end Notice

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
