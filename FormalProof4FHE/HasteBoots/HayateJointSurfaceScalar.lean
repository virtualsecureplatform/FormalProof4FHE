module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePreflight

@[expose] public section
/-! The direct API fixes every commitment dimension and the accumulator width without vector assumptions. -/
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
variable {q' : Arrays} {xs' : List (List Digest)}

/-- The encoders use one row for each scalar source, and no start
commitments for either form of the prefixed proof. -/
structure Format (q : Arrays) (s : Surface) : Prop where
  single : s = .direct16 → q.main.length = 1 ∧ q.key.length = 1 ∧ q.initial.length = 1 ∧
    q.mainBorrow.length = 1 ∧ q.keyBorrow.length = 1
  noStarts : prefixed s.kind = true → q.initial = []

theorem scalar_length (one : xs'.length = 1) (width : ((pack (α := α) xs').get 0).len = n) :
    Rectangle 1 n xs' := by
  obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp one
  simp [pack,Value.get,Value.len,Values.roots] at width
  exact ⟨rfl,by simpa using width⟩

/-- The direct key check routes its borrow count through the scalar
radix helper. Subtract that count and the public bank from the verified
schedule to determine the remaining coefficient length. -/
theorem direct_key (ok : Both cfg obj a w view m fx .direct16 c u z e rot sw)
    (methods : Columns.Methods m) (roots : Roster.Methods m)
    (pub : Public m (c.arg 0) (c.arg 1)) (inputs : Adaptation m)
    (reg : Registered .direct16 cfg.version k (c.arg 2))
    (trust : KeyFields.Trusted (c.arg 1) ctx a w pk)
    (proj : Projection q' .direct16 (c.arg 3))
    (single : Format q' .direct16) : Rectangle k 14 q'.key := by
  obtain ⟨_,ck,_,_,bk⟩ := single.single rfl
  have one : k = 1 := ((Roster.direct_iff reg.profile).mp rfl).2
  have col : coeff false Surface.direct16.kind e.right.call =
      shape Surface.direct16.kind (pack q'.key) := by
    rw [coeff,ok.run.packets.2]
    exact proj.key
  have carry : br false e.right.call = shape Surface.direct16.kind (pack q'.keyBorrow) := by
    rw [br,comparisons,ok.run.packets.2]
    exact proj.keyBorrow
  have late : (br false e.right.call).len = 12 :=
    ok.run.switching.late_count methods (ok.run.keys pub).2
  rw [carry] at late
  let d := ((pack (α := α) q'.key).get 0).len
  have cm : Rectangle k d q'.key := one.symm ▸ scalar_length (α := α) ck (n := d) rfl
  have bm : Rectangle k 12 q'.keyBorrow := one.symm ▸ scalar_length bk late
  have starts (j : Fin k) : (readAccumulator false Surface.direct16.kind
      e.right.call j.val).length = 0 := rfl
  have bank : (elements (keyList false e.right.call)).length = 13 := by
    change (elements ((e.right.call.arg 2).get 2)).length = _
    rw [ok.run.common_setup.2,trust.switch.roots]
    simp [Values.roots,elements]
  have result := opening_width ok.run.switching roots reg.profile
    (ok.run.counts pub inputs reg).2 ok.second col cm carry bm starts bank
  have schedule : HayateGeometry.Switching k sw.request.plan := ok.second.profile.shape
  rw [schedule.count,keyCount,one,Nat.one_mul] at result
  have fixed : d = 14 := by omega
  exact fixed ▸ cm

theorem direct_rows (ok : Both cfg obj a w view m fx .direct16 c u z e rot sw)
    (methods : Columns.Methods m) (roots : Roster.Methods m)
    (pub : Public m (c.arg 0) (c.arg 1)) (inputs : Adaptation m)
    (reg : Registered .direct16 cfg.version k (c.arg 2))
    (trust : KeyFields.Trusted (c.arg 1) ctx a w pk)
    (proj : Projection q' .direct16 (c.arg 3)) (single : Format q' .direct16) :
    Sized q' cfg.version k ∧ (((submitted .direct16 (c.arg 3)).get 1).get 3).len = 2048 := by
  obtain ⟨main,_,start,mb,kb⟩ := single.single rfl
  obtain ⟨version,one⟩ := (Roster.direct_iff reg.profile).mp rfl
  obtain ⟨cols,accum⟩ := ok.run.rotation.direct_sizes methods (ok.run.keys pub).1
  rw [ok.run.packets.1] at cols accum
  change ((((submitted .direct16 (c.arg 3)).get 1).get
    (if prefixed Surface.direct16.kind then 2 else 1))).len = 17 at cols
  rw [proj.main] at cols
  refine ⟨sized ok roots pub inputs reg trust proj ?_,accum⟩
  refine ⟨?_,direct_key ok methods roots pub inputs reg trust proj single,?_,?_,?_⟩
  · rw [one]
    exact scalar_length main cols
  · rw [version,one]
    exact start
  · rw [one]
    exact ⟨_,scalar_length (α := α) mb rfl⟩
  rw [one]
  exact ⟨_,scalar_length (α := α) kb rfl⟩

end Manifest

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
