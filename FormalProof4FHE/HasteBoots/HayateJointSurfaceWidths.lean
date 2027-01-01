module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceCarried

@[expose] public section
/-! Count the actual submitted roots for both key positions and for every gate of a batch. -/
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

variable {ys' xs' : List (List Digest)} {d j t g : ℕ}

theorem row_length (prof : Profiled i v k) (rect : Rectangle k n xs') (u : Fin k) :
    let x := shape (α := α) i (pack xs')
    (elements (if singleGate i then x else x.get u.val)).length = n := by
  dsimp only
  rw [←rows_exact rect,Roster.get_shape prof _ u]
  simp [Values.roots,elements]

/-- Length of the root sequence assembled by a successful Rust builder.
When keys precede the borrows the direct role has one gate. -/
theorem input_length (prof : Profiled i v k)
    (columns : coeff b i c = shape i (pack xs')) (cm : Rectangle k d xs')
    (carries : br b c = shape i (pack ys')) (bm : Rectangle k j ys')
    (starts : ∀ u : Fin k, (readAccumulator b i c u.val).length = t)
    (bank : (elements (keyList b c)).length = g) :
    (input b i c k).len = k * (d + t + j) + g := by
  have cs (u : Fin k) := row_length (α := α) prof cm u
  have bs (u : Fin k) := row_length (α := α) prof bm u
  dsimp only at cs bs
  dsimp only [input]
  split
  · rename_i solo
    have one := ((Roster.direct_iff prof).mp solo).2
    let u : Fin k := ⟨0,by omega⟩
    have first := cs u
    have last := bs u
    have mid := starts u
    simp only [readAccumulator,solo,↓reduceIte] at first last mid
    rw [Value.len,columns,carries]
    simp only [List.length_append,first,mid,last,bank,one,Nat.one_mul]
    omega
  rename_i many
  have sizes (l : ℕ) (mem : l ∈ List.range k) :
      (gate (coeff b i c) (acc b i c) (br b c) l).length = d + t + j := by
    let u : Fin k := ⟨l,List.mem_range.mp mem⟩
    have first := cs u
    have last := bs u
    have mid := starts u
    simp only [readAccumulator,ite_eq_right many] at first last mid
    rw [gate,columns,carries,List.length_append,List.length_append]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) first mid) last
  rw [Value.len,List.length_append,bank,List.length_flatMap,
    List.map_eq_replicate_iff.mpr sizes,List.sum_replicate_nat,List.length_range]

theorem opening_width (run : f.Valid m fx b i) (methods : Roster.Methods m)
    (prof : Profiled i v k) (num : gates b i f.call = k)
    (opened : o.Verified obj a w view b v k f)
    (columns : coeff b i f.call = shape i (pack xs')) (cm : Rectangle k d xs')
    (carries : br b f.call = shape i (pack ys')) (bm : Rectangle k j ys')
    (starts : ∀ u : Fin k, (readAccumulator b i f.call u.val).length = t)
    (bank : (elements (keyList b f.call)).length = g) :
    o.request.plan.count = k * (d + t + j) + g := by
  have assembled := (Roster.result run methods).symm.trans opened.roots
  rw [num] at assembled
  rw [←Values.points_length (α := α),←assembled]
  exact input_length prof columns cm carries bm starts bank

end Manifest

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
