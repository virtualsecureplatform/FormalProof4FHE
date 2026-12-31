module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceRoster

@[expose] public section
/-! Read the submitted coefficient, optional accumulator and borrow fields of each gate against the corresponding header arrays. A direct invocation has no outer gate vector. -/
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
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface)
open HayateRustRun (Effects)
open HayateRustVerifiers (params setup gates)
open ByteOracle.Xof.Deferred (Request)
open Notice.Headers.Session (geometry)
open NativeTranscript (Transcript)
open Wire.Replay (Cursor)
variable {S : Type} {m : Model α} {fx : Effects α S} {f : Span α S} {i : Entry}
    {q : ByteOracle.Xof.Deferred.Request n} {a : Setup} {w : World}
    {pf : Vectors.Proof} {t : Cursor} {x y : Transcript} {c : Call α}
open HayateRustEntry (param resolver nandStatements Applied)
open HayateRustAccepted (Prepared Mapped Resolved)
open HayateRustRun (Run)
variable {s : Surface} {e : Trace α S} {u z : S}
    {obj : Setup → Bool → Value α}
open Circuit Circuit.Replay
open Notice (RoleReader Execution)
open ByteOracle.Xof.Deferred (load resume)
open Wire (Bytes)
variable {goal : Circuit.Statement k → Prop} {task : Spec (Vectors.index b) k goal}
    {claim : Circuit.Statement k} {view : S → HayateFlow.Cursor}
open Notice.Headers (Session)
open HayateParentBytes (initialCount carryCount)
open HayateRustRoles (singleGate)
open Values (elements item)
variable {h : Session v k} {o : Opening n}

namespace Roster
variable (h : Session v k) (b : Bool)

def keys := if b then List.ofFn h.x.1.1 else List.ofFn h.y.1.2
def tail := if b then List.ofFn h.rotationTail else List.ofFn h.switchingTail

def coefficients (j : Fin k) :=
  if b then List.ofFn (h.x.2.2.2.1 j) else List.ofFn (h.y.2.2.2.2.2.1 j)

def initial (j : Fin k) :=
  if b then
    if h' : j.val < initialCount v k then [h.x.2.2.2.2.1 ⟨j.val,h'⟩] else []
  else []

def carries (j : Fin k) :=
  if h' : j.val < carryCount v k then
    if b then List.ofFn (h.x.2.2.2.2.2.1 ⟨j.val,h'⟩)
    else List.ofFn (h.y.2.2.2.2.2.2 ⟨j.val,h'⟩)
  else []

def block (j : Fin k) := coefficients h b j ++ initial h b j ++ carries h b j

def order := if b then HayateParentRoots.rotation h.x h.rotationTail
  else HayateParentRoots.switching h.y h.switchingTail

theorem order_eq :
    order h b = HayateParentRoots.flatten (block h b) ++ keys h b ++
      (if HayateParentBytes.direct v k then tail h b else []) := by
  cases b <;> simp [order,HayateParentRoots.rotation,HayateParentRoots.switching,keys,tail]
  all_goals
    apply congrArg HayateParentRoots.flatten
    funext j
    simp [HayateParentRoots.block,HayateParentRoots.switchBlock,block,coefficients,initial,carries]

def readCoefficients (i : Entry) (c : Call α) (j : ℕ) :=
  elements (if singleGate i then coeff b i c else (coeff b i c).get j)

def readAccumulator (i : Entry) (c : Call α) (j : ℕ) :=
  if singleGate i then unwrap (acc b i c) else ((elements ((acc b i c).get 0))[j]?).toList

def readBorrows (i : Entry) (c : Call α) (j : ℕ) :=
  if singleGate i then [] else elements ((br b c).get j)

structure Linked (i : Entry) (c : Call α) : Prop where
  publicKey : keyList b c = Values.roots (keys h b)
  column : ∀ j : Fin k, readCoefficients b i c j.val = (coefficients h b j).map item
  accumulator : ∀ j : Fin k, readAccumulator b i c j.val = (initial h b j).map item
  carry : ∀ j : Fin k, readBorrows b i c j.val = (carries h b j).map item
  delayed : singleGate i = true → br b c = Values.roots (tail h b)

variable {h b}

theorem Linked.one (ok : Linked h b i c) (j : Fin k) :
    readCoefficients b i c j.val ++ readAccumulator b i c j.val ++ readBorrows b i c j.val =
      (block h b j).map item := by
  rw [block,List.map_append,List.map_append,ok.column,ok.accumulator,ok.carry]

theorem Linked.many (ok : Linked h b i c) (multi : singleGate i = false) :
    (List.range k).flatMap (gate (coeff b i c) (acc b i c) (br b c)) =
      (HayateParentRoots.flatten (block h b)).map item := by
  rw [List.flatMap_def,HayateParentRoots.flatten,List.map_flatten]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  intro j hj _
  have lt : j < k := by simpa using hj
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  simpa only [readCoefficients,readAccumulator,readBorrows,multi,Bool.false_eq_true,
    ite_false,gate] using ok.one ⟨j,lt⟩

theorem direct_iff (h : Profiled i v k) :
    singleGate i = true ↔ HayateParentBytes.direct v k := by
  rw [h.solo]
  cases v <;> simp [HayateStageOrder.direct,HayateParentBytes.direct]

theorem Linked.ordered (ok : Linked h b i c) (sel : Profiled i v k) :
    input b i c k = Values.roots (order h b) := by
  rw [order_eq]
  by_cases solo : singleGate i = true
  · have direct := (direct_iff sel).mp solo
    obtain ⟨rfl,rfl⟩ := direct
    have main := ok.one (0 : Fin 1)
    simp only [readCoefficients,readAccumulator,readBorrows,solo,ite_true,List.append_nil] at main
    simp only [input,solo,ite_true,main]
    simp only [ok.publicKey,ok.delayed solo,Values.roots,elements,
      HayateParentRoots.flatten,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,
      List.append_nil,HayateParentBytes.direct,ite_true,and_self,List.map_append]
  have multi : singleGate i = false := Bool.eq_false_iff.mpr solo
  have no := mt (direct_iff sel).mpr solo
  simp only [input,multi,Bool.false_eq_true,ite_false,ok.many multi,ok.publicKey,
    Values.roots,elements,ite_eq_right no,List.append_nil,List.map_append]

end Roster

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
