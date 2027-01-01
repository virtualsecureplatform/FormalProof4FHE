module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceWidths

@[expose] public section
/-! Recover the individual borrow widths from successful projected verification and uniform per-role lists. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls
open HayateRustRun (Run Effects)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface submitted)
open HayateRustRoles (singleGate keySlot mainSlot)
open HayateRustVerifiers (packet setup comparisons gates)
open HayateDesign (Setup)
open HayateLocations (Version)
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open Values (item elements)
open Notice.Headers (Session)
open HayateParentBytes (initialCount carryCount)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

variable {α S : Type} {v : Version} {k : ℕ} {i : Entry} {s : Surface} {b : Bool}
    {m : Model α} {fx : Effects α S} {c : Call α} {e : Trace α S} {u z : S}
    {h : Session v k} {a : Setup} {w : World} {pk : HayateStatementWords.Key}
open Wire (Bytes)
open HayatePayload (Stream)
open HayateRustTokens (Token)
open TranscriptFrame (lengthLimit)
open ByteOracle.Xof.Deferred.Packed (Suite Pair)
open ByteOracle.Xof.Deferred.Packed.Adaptive
variable {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k} {cfg : Suite l r}
    {L : ℕ} {D E : Type} {ctx : Contexts} {claim : Circuit.Statement k}
    {obj : Setup → Bool → Value α} {out : Emission α S} {view : S → HayateFlow.Cursor}
    {rot : Opening l.r} {sw : Opening r.r} {ts us : List Token} {xs ys : List Bytes}
    {header : Session cfg.version k} {doc : l.P} {doc' : r.P} {page : Stream}
variable {p : Drivers L α D E} {app : Bytes} {profile : Digest}
open HayateRustCausal (Language Causal)
open Observations (Action Answer Captured closing)
open HayateFlow (Cursor)
variable {q : Application α k} {vm : Machine α S} {y : Cursor} {log : Observations.Record α}
open Submission (full full_limit)
open Notice (RoleReader)
variable {n : ℕ} {f : Span α S} {o : Opening n}
    {goal : Circuit.Statement k → Prop} {task : Circuit.Replay.Spec (Vectors.index b) k goal}
variable {env : Interface α S} {vms : World → Machine α S}
open Roster (shape readAccumulator coeff br keyList gate acc input unwrap)
open HayateRustSchedule (branch)
open Values (roots)
open HayateGeometry (tables stride)
open HayateLocations (keyCount)

namespace Manifest
variable {q' : Arrays} {d j : ℕ}

/-- What the Rust row comparisons check. The two common borrow
lengths are unconstrained and can differ between the roles. -/
structure Uniform (q : Arrays) (v : Version) (k : ℕ) : Prop where
  main : Rectangle k 17 q.main
  key : Rectangle k 14 q.key
  initial : q.initial.length = initialCount v k
  mainBorrow : ∃ d, Rectangle k d q.mainBorrow
  keyBorrow : ∃ j, Rectangle k j q.keyBorrow

theorem initial_length (run : e.Accepted m fx s c u z)
    (prof : Profiled s.kind v k) (proj : Projection q' s (c.arg 3))
    (len : q'.initial.length = initialCount v k) (j : Fin k) :
    (readAccumulator true s.kind e.left.call j.val).length =
      (if v = .fused then 1 else 0) := by
  have flag := prof.prefixFlag
  cases v
  · change prefixed s.kind = false at flag
    have start := proj.initial flag
    rw [readAccumulator,acc,flag,run.packets.1,start,shape]
    split
    · rfl
    have lt : j.val < q'.initial.length := by rw [len]; exact j.isLt
    simp [Value.get,elements,Values.roots,lt]
  change prefixed s.kind = true at flag
  simp [readAccumulator,acc,flag,unwrap,Value.get,elements]

theorem count_main (ok : Both cfg obj a w view m fx s c u z e rot sw)
    (methods : Roster.Methods m) (prof : Profiled s.kind cfg.version k)
    (num : gates true s.kind e.left.call = k)
    (trust : KeyFields.Trusted (c.arg 1) ctx a w pk)
    (proj : Projection q' s (c.arg 3)) (cols : Rectangle k 17 q'.main)
    (starts : q'.initial.length = initialCount cfg.version k)
    (borrows : Rectangle k d q'.mainBorrow) :
    tables cfg.version k = k * (17 + (if cfg.version = .fused then 1 else 0) + d) + 16 := by
  have rotShape : HayateGeometry.Rotation cfg.version k rot.request.plan := ok.first.profile.shape
  rw [←rotShape.count]
  refine opening_width ok.run.rotation methods prof num ok.first ?_ cols ?_ borrows
    (initial_length ok.run prof proj starts) ?_
  · rw [coeff,ok.run.packets.1]
    exact proj.main
  · rw [br,comparisons,ok.run.packets.1]
    exact proj.mainBorrow
  change (elements (((e.left.call.arg 1).get 1).get 0)).length = _
  rw [ok.run.common_setup.1,trust.main]
  simp [Values.roots,elements]

theorem count_key (ok : Both cfg obj a w view m fx s c u z e rot sw)
    (methods : Roster.Methods m) (prof : Profiled s.kind cfg.version k)
    (num : gates false s.kind e.right.call = k)
    (trust : KeyFields.Trusted (c.arg 1) ctx a w pk)
    (proj : Projection q' s (c.arg 3)) (cols : Rectangle k 14 q'.key)
    (borrows : Rectangle k j q'.keyBorrow) :
    keyCount k = k * (14 + 0 + j) + 13 := by
  have swShape : HayateGeometry.Switching k sw.request.plan := ok.second.profile.shape
  rw [←swShape.count]
  refine opening_width ok.run.switching methods prof num ok.second ?_ cols ?_ borrows ?_ ?_
  · rw [coeff,ok.run.packets.2]
    exact proj.key
  · rw [br,comparisons,ok.run.packets.2]
    exact proj.keyBorrow
  · intro i
    simp [readAccumulator,acc,unwrap,Value.get,elements]
  change (elements ((e.right.call.arg 2).get 2)).length = _
  rw [ok.run.common_setup.2,trust.switch.roots]
  simp [Values.roots,elements]

theorem sized (ok : Both cfg obj a w view m fx s c u z e rot sw)
    (methods : Roster.Methods m) (pub : Public m (c.arg 0) (c.arg 1))
    (inputs : Adaptation m) (reg : Registered s cfg.version k (c.arg 2))
    (trust : KeyFields.Trusted (c.arg 1) ctx a w pk)
    (proj : Projection q' s (c.arg 3)) (rows : Uniform q' cfg.version k) :
    Sized q' cfg.version k := by
  obtain ⟨n,g⟩ := ok.run.counts pub inputs reg
  obtain ⟨d,main⟩ := rows.mainBorrow
  obtain ⟨j,key⟩ := rows.keyBorrow
  have first := count_main ok methods reg.profile n trust proj rows.main rows.initial main
  have last := count_key ok methods reg.profile g trust proj rows.key key
  rw [tables,Nat.mul_comm _ k] at first
  rw [keyCount,Nat.mul_comm _ k] at last
  have lhs := Nat.eq_of_mul_eq_mul_left reg.positive (Nat.add_right_cancel first)
  have rhs := Nat.eq_of_mul_eq_mul_left reg.positive (Nat.add_right_cancel last)
  have m2 : d = 2 := by cases mode : cfg.version <;> simp [mode,stride] at lhs <;> omega
  have k12 : j = 12 := by omega
  exact ⟨rows.main,rows.key,rows.initial,m2 ▸ main,k12 ▸ key⟩

end Manifest

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
