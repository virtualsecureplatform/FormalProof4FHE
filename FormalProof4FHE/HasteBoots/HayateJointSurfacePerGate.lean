module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceScalar

@[expose] public section
/-! Both accepted schedules fix all array dimensions given only the five comparisons inside each pair of gate loops. -/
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

/-- All remaining shape comparisons have one gate index. The borrow
guard in each loop uses gate zero as its reference. -/
def PerGate (s : Surface) (proof : Value α) (k : ℕ) :=
  let data := (submitted s proof).get 1
  let key := data.get (keySlot s.kind)
  let mc := data.get (if prefixed s.kind then 2 else 1)
  let mb := (data.get 5).get 0
  let kb := (key.get 3).get 0
  singleGate s.kind = false → ∀ j < k,
    (mc.get j).len = 17 ∧ ((data.get 3).get j).len = 2048 ∧
    (mb.get j).len = (mb.get 0).len ∧
    ((key.get 0).get j).len = 14 ∧ (kb.get j).len = (kb.get 0).len

def OutputSize (s : Surface) (proof : Value α) (k : ℕ) :=
  let data := ((submitted s proof).get 1).get 3
  ∀ j < k, (if singleGate s.kind then data else data.get j).len = 2048

theorem rectangle_of_reads (len : (pack (α := α) xs').len = k)
    (width : ∀ j < k, ((pack (α := α) xs').get j).len = n) :
    Rectangle k n xs' := by
  have eq : xs'.length = k := by simpa [pack,Value.len] using len
  refine ⟨eq,?_⟩
  intro row mem
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mem
  simpa [pack,Value.get,hj,Values.roots,Value.len] using width j (hj.trans_eq eq)

theorem starts (run : e.Accepted m fx s c u z)
    (count : gates true s.kind e.left.call = k) (reg : Registered s v k (c.arg 2))
    (proj : Projection q' s (c.arg 3)) (fmt : Format q' s)
    (many : singleGate s.kind = false) : q'.initial.length = initialCount v k := by
  rw [←reg.version]
  cases s
  · contradiction
  · have len := run.rotation.batchSize 2 (by simp)
    have eq : HayateRustVerifiers.packet true e.left.call = _ := run.packets.1
    change ((HayateRustVerifiers.packet true e.left.call).get 2).len = gates true Surface.batch16.kind e.left.call at len
    rw [eq,proj.initial rfl,count] at len
    change q'.initial.length = k
    simpa [shape,many,Value.len,Values.roots] using len
  · rw [fmt.noStarts rfl]; rfl
  rw [fmt.noStarts rfl]; rfl

theorem batch_rows (run : e.Accepted m fx s c u z)
    (pub : Public m (c.arg 0) (c.arg 1)) (inputs : Adaptation m)
    (reg : Registered s v k (c.arg 2)) (proj : Projection q' s (c.arg 3))
    (fmt : Format q' s) (many : singleGate s.kind = false)
    (checks : PerGate s (c.arg 3) k) :
    Uniform q' v k ∧ OutputSize s (c.arg 3) k := by
  obtain ⟨left,right⟩ := run.counts pub inputs reg
  have key := run.switching.key_outer many
  rw [right,run.packets.2,proj.key,proj.keyBorrow] at key
  have main := (run.many inputs pub.main.lwe many).2
  rw [reg.count,proj.main,proj.mainBorrow] at main
  have pass := checks many
  rw [proj.main,proj.mainBorrow,proj.key,proj.keyBorrow] at pass
  simp only [shape,many,Bool.false_eq_true,↓reduceIte] at key main pass
  refine ⟨⟨rectangle_of_reads main.1 (fun j hj => (pass j hj).1),
    rectangle_of_reads key.1 (fun j hj => (pass j hj).2.2.2.1),
    starts run left reg proj fmt many,⟨_,rectangle_of_reads main.2 (fun j hj =>
      (pass j hj).2.2.1)⟩,⟨_,rectangle_of_reads key.2 (fun j hj => (pass j hj).2.2.2.2)⟩⟩,?_⟩
  intro j hj
  rw [many,ite_eq_right (by decide : ¬ false = true)]
  exact (pass j hj).2.1

theorem dimensions (ok : Both cfg obj a w view m fx s c u z e rot sw)
    (methods : Methods obj a w view m fx out)
    (init : Initial cfg pk ctx a w m s c)
    (proj : Projection q' s (c.arg 3)) (fmt : Format q' s)
    (checks : PerGate s (c.arg 3) k) :
    Sized q' cfg.version k ∧ OutputSize s (c.arg 3) k := by
  by_cases direct : s = .direct16
  · subst s
    obtain ⟨sizes,len⟩ := direct_rows ok methods.columns.columns methods.roots
      init.publicData methods.adaptation init.registered init.key proj fmt
    exact ⟨sizes,fun _ _ => len⟩
  have many : singleGate s.kind = false := by cases s <;> first | contradiction | rfl
  obtain ⟨rows,accum⟩ := batch_rows ok.run init.publicData methods.adaptation
    init.registered proj fmt many checks
  exact ⟨sized ok methods.roots init.publicData methods.adaptation init.registered
    init.key proj rows,accum⟩

end Manifest

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
