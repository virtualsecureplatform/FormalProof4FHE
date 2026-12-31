module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceCircuit

@[expose] public section
/-! Read whole arrays of commitments in their submitted shape. The direct rotation has one scalar accumulator, the fused batch has a vector, and the prefixed and switching calls have none. -/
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

namespace Roster

def rows (xs : Fin k → List Digest) : Value α :=
  .fields (List.ofFn fun j => Values.roots (xs j))

def shape (i : Entry) (x : Value α) := if singleGate i then x.get 0 else x

theorem get_rows (xs : Fin k → List Digest) (j : Fin k) :
    (rows (α := α) xs).get j.val = Values.roots (xs j) := by
  simp [rows,Value.get,j.isLt]

theorem get_shape (sel : Profiled i v k) (xs : Fin k → List Digest) (j : Fin k) :
    (if singleGate i then shape i (rows (α := α) xs)
      else (shape i (rows xs)).get j.val) = Values.roots (xs j) := by
  rw [shape]
  split
  · rename_i solo
    have le := ((direct_iff sel).mp solo).2
    have zero : j.val = 0 := by omega
    exact zero ▸ get_rows xs j
  exact get_rows xs j

def startValues (h : Session v k) : Value α := Values.roots (List.ofFn h.x.2.2.2.2.1)

theorem starts_one (single : k = 1) (h : Session .fused k) (j : Fin k) :
    [(startValues (α := α) h).get 0] = (initial h true j).map item := by
  subst k
  have zero : j = 0 := Subsingleton.elim _ _
  subst j
  simp [startValues,initial,initialCount,Value.get,Values.roots]

theorem starts_many (h : Session .fused k) (j : Fin k) :
    ((elements (startValues (α := α) h))[j.val]?).toList = (initial h true j).map item := by
  simp [elements,startValues,Values.roots,initial,initialCount,j.isLt]

structure Packet (h : Session v k) (b : Bool) (i : Entry) (x : Value α) : Prop where
  columns : x.get (if b then if prefixed i then 2 else 1 else 0) =
    shape i (rows (coefficients h b))
  starts : b = true → v = .fused → x.get 2 = shape i (startValues h)
  borrows : (x.get (if b then 5 else 3)).get 0 =
    if singleGate i then Values.roots (tail h b) else rows (carries h b)

namespace Packet
variable (fields : Packet h b i (packet b c))
include fields

theorem column (sel : Profiled i v k) (j : Fin k) :
    readCoefficients b i c j.val = (coefficients h b j).map item := by
  rw [readCoefficients,coeff,fields.columns,get_shape sel _ j]
  rfl

theorem accumulator (sel : Profiled i v k) (j : Fin k) :
    readAccumulator b i c j.val = (initial h b j).map item := by
  rw [readAccumulator,acc,sel.prefixFlag]
  cases b
  · simp [initial,Value.get,elements,unwrap]
  cases v
  · have val := fields.starts rfl rfl
    rw [val,shape]
    split
    · rename_i solo
      exact starts_one ((direct_iff sel).mp solo).2 _ _
    exact starts_many h j
  simp [initial,initialCount,Value.get,elements,unwrap]

theorem carry (sel : Profiled i v k) (j : Fin k) :
    readBorrows b i c j.val = (carries h b j).map item := by
  rw [readBorrows,br,comparisons,fields.borrows]
  split
  · rename_i solo
    simp [carries,carryCount,(direct_iff sel).mp solo]
  rw [get_rows _ j]
  rfl

theorem linked (sel : Profiled i v k) (bank : keyList b c = Values.roots (keys h b)) :
    Linked h b i c := by
  refine ⟨bank,fields.column sel,fields.accumulator sel,fields.carry sel,?_⟩
  intro solo
  rw [br,comparisons,fields.borrows,ite_eq_left solo]

end Packet
end Roster

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
