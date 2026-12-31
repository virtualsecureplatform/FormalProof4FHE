module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceInstructions
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceUllbcGlobals
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceUllbcCoercions
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceUllbcBorrow
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceUllbcTraits
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceUllbcResults
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceUllbcVectors
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceUllbcHashes
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceExternal
public import FormalProof4FHE.HasteBoots.HayateRustUllbcWriteback
public import FormalProof4FHE.HasteBoots.HayateRustUllbcResult

@[expose] public section
/-! Dispatch projected private calls by the monomorphized function or the resolved trait instance. Both directions of the declaration lookup are checked. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model)
open HayateRustRun (Run Effects)
open HayateRustAccepted (Surface)
open HayateRustUllbc
open HayateRustUllbcProjection (Code Hook compile statements terminator)
open HayateRustUllbcValidation (blockOK table hookOK endOK)
open HayateRustMir (Block Register SiteRef)
open HayateRustOperands (Normal)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 42000
set_option exponentiation.threshold 1024

namespace MachineCode
variable {α S : Type} {i j : Nat} {raw : BasicBlock} {b : Block} {m : Model α} {fx : Effects α S}
    {a : Call α} {s : Surface} {x y : S}
open HayateRustUllbcHeap (Datum Heap Address Root operand read)
open HayateRustUllbcCall (Function Request Reply prepare resolve)
open HayateRustUllbcEffects (effects Change)
open HayateRustUllbcStore (write replace store root_eq)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcEval (tagOrBits unsigned)
open HayateRustUllbcExit (Dispose)
variable {k d n u fuel depth : Nat} {inv : Invocation} {req : Request} {ref : SiteRef}
    {mem tail post after : Heap} {v val : Datum} {xs : List Datum} {ans : Reply}
    {cleanup : Dispose} {pc : Option Nat} {op : ResultOp}

variable {decl : Nat} {fn : Target}
/-- A compact inverse of the declaration numbers. Entries store
    the body index plus one. Both directions of lookup are checked. -/
def directory := (List.range count).foldl
  (fun t i => t ||| ((i+1) <<< (8 * (sourceBody i).decl))) 0

def index (decl : Nat) : Option Nat :=
  match (directory >>> (8 * decl)) &&& 255 with
  | 0 => none
  | i+1 => if i < count ∧ (sourceBody i).decl = decl then some i else none

theorem indexed (got : index decl = some i) : i < count ∧ (sourceBody i).decl = decl := by
  unfold index at got
  split at got
  · contradiction
  split at got <;> first | contradiction | cases got; assumption

set_option maxRecDepth 63000 in
set_option maxHeartbeats 90000000 in
theorem complete :
    (List.range count).all (fun i => index (sourceBody i).decl == some i) = true := by
  decide +kernel

theorem of_body (top : i < count) : index (sourceBody i).decl = some i :=
  beq_iff_eq.mp (List.all_eq_true.mp complete i (List.mem_range.mpr top))

theorem unique (first : i < count) (second : k < count)
    (eq : (sourceBody i).decl = (sourceBody k).decl) : i = k :=
  Option.some.inj ((of_body first).symm.trans ((congrArg index eq).trans (of_body second)))

def declaration (i j : Nat) : Target → Option Nat
  | .direct d _ => some d
  | .trait t m _ => traitImplementation (sourceBody i).decl j t m
  | .indirect _ => none

def route (i j : Nat) (fn : Target) := (declaration i j fn).bind index

theorem route_iff :
    route i j fn = some k ↔ k < count ∧ declaration i j fn = some (sourceBody k).decl := by
  constructor
  · intro h
    obtain ⟨d,got,pos⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨top,rfl⟩ := indexed pos
    exact ⟨top,got⟩
  · rintro ⟨top,got⟩
    rw [route,got,Option.bind_some,of_body top]

def implementation (i j : Nat) : Function → Option Nat
  | .direct d => index d
  | .trait t m => (traitImplementation (sourceBody i).decl j t m).bind index
  | .indirect _ => none

theorem resolved (i j : Nat) (ran : prepare mem inv = some (req,after)) :
    implementation i j req.func = route i j inv.func := by
  obtain ⟨_,_,cur,ok,_⟩ := HayateRustUllbcCall.prepared ran
  rcases req with ⟨call,fn,values⟩
  cases e : inv.func <;> rw [e,resolve] at ok <;> try cases ok; rfl
  obtain ⟨⟨value,_⟩,_,got⟩ := Option.bind_eq_some_iff.mp ok
  cases value <;> first | contradiction | cases got; rfl

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
