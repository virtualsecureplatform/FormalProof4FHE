module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceRowCounts
public import FormalProof4FHE.HasteBoots.HayateGeometryLayout

@[expose] public section
/-! The schedule boundary records exactly the arguments that activate the PQ128 checks and the facts returned by the translated checker. In particular the direct path uses the input stages. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls
open NativeRootMessage (Digest)
open WhirProofBytes (Vec)
open NativeUsizeMessage (Usize)
open NativeBatch.Engine (Context)
open HayateDeferredStages (Slot tables queries original ntt)
open HayateDeferredLayout (Source)
open HayateStageOrder (Same)
open HayateLocations (Version)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 28000
set_option exponentiation.threshold 1024

variable {α β : Type} {n : ℕ} {p : HayateReadRows.Plan n} {b : Bool} {v : Version} {k : ℕ}

open HayateRustSchedule (checker extension)
open HayateRustEntry (Entry)
open HayateRustRoles (singleGate)
open HayateRustVerifiers (params setup gates)
open HayateRustRun (Effects)
open HayateStageOrder (direct)

def requested (b : Bool) (v : Version) (k : ℕ) (same : Same) :=
  if b then HayateStageOrder.rotation v k same else HayateStageOrder.switching v k same

structure Active (b : Bool) (v : Version) (k : ℕ) (c : Call α) : Prop where
  small : k ≤ 1024
  ring : c.arg 0 = .word 1024
  lwe : c.arg 1 = .word 728
  digits : c.arg 2 = .word (Columns.number b)
  extension : c.arg 3 = .word 6
  gates : c.arg 4 = .word k
  mode : c.arg 5 = .flag b
  directArg : c.arg 6 = .flag (direct v k)
  prefixFlag : c.arg 7 = .flag (b && decide (v = .prefixed))
  cap : b = true → c.arg 8 = .word 8

structure Census (b : Bool) (v : Version) (k : ℕ) (rs cs ls : Value α) : Prop where
  count : rs.len = if b then HayateGeometry.tables v k else HayateLocations.keyCount k
  length : b = true → ls.len = rs.len
  slots : b = true → ∀ i < rs.len, ls.get i = Values.row (HayateGeometryLayout.native v k i)
  order : Values.registry cs = requested b v k (Values.equal rs)

def Schedule (m : Model α) :=
  ∀ c, m.primitive checker c → ∀ b v k, Active b v k c →
    c.out = .fields [c.arg 9,c.arg 10,c.arg 11] ∧
    Census b v k (c.arg 9) (c.arg 10) (c.arg 11)

structure Profiled (i : Entry) (v : Version) (k : ℕ) : Prop where
  branchId : HayateRustSchedule.branch i = v
  solo : singleGate i = direct v k

variable {S : Type} {m : Model α} {fx : Effects α S} {f : Span α S} {i : Entry}

theorem Profiled.direct_entry (atEntry : Profiled i v k) (h : HayateParentBytes.direct v k) :
    i = .direct16 := by
  obtain ⟨rfl,rfl⟩ := h
  have solo := atEntry.solo
  cases i <;> first | rfl | contradiction

theorem Profiled.prefixFlag (atEntry : Profiled i v k) : prefixed i = decide (v = .prefixed) := by
  rw [← atEntry.branchId]
  cases i <;> rfl

structure Settings (m : Model α) : Prop where
  columns : Columns.Methods m
  scan : Scan m
  degree : m.named extension = .word 6
  schedule : Schedule m

namespace Span.Valid
variable (ok : f.Valid m fx b i) (methods : Settings m) (shape : Columns.Public b (setup b f.call))
    (select : Profiled i v k) (small : k ≤ 1024) (num : gates b i f.call = k)
    (maxRows : b = true → ((((f.pcs.arg 0).get 0).get 7).get 0).get 2 = .word 8)
include ok methods shape select small num maxRows

theorem active_check : Active b v k f.checked := by
  have row := ok.fields.rows
  rw [ok.paramsArg] at maxRows
  exact ⟨small,ok.fields.ring.trans shape.ring,ok.fields.lwe.trans shape.lwe,
    ok.digit_count methods.columns shape,ok.fields.degree.trans methods.degree,
    by rw [ok.fields.count,num],ok.fields.mode,by rw [ok.fields.solo,select.solo],
    by rw [ok.fields.prefixFlag,select.prefixFlag],fun h => (row h).trans (maxRows h)⟩

theorem census :
    Census b v k (f.pcs.arg 2) (f.pcs.arg 3) (f.checked.arg 11) ∧
    f.pcs.arg 4 = if b then .variant 1 [f.checked.arg 11] else .variant 0 [] := by
  obtain ⟨ret,checks⟩ := methods.schedule _ ok.check.returns.primitive_call b v k
    (ok.active_check methods shape select small num maxRows)
  rw [ok.roots,ok.claims,ok.layouts,ret]
  cases singleGate i <;> exact ⟨checks,rfl⟩

end Span.Valid

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
