module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceTargets

@[expose] public section
/-! Enter a fresh projected frame and restrict the reply to the returned datum and the mutable paths of its actual signature. -/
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

open HayateRustUllbcRawImage (loadFrame)
open HayateRustUllbcMirror (image Mirror)
open HayateRustUllbcRelocate (value push pop pop_push)
open HayateRustUllbcEscape (exportValue export_iff)
open HayateRustUllbcWriteback (update Updates updates_iff)
open HayateRustUllbcEffects (Path)

def enter (i : Nat) (mem : Heap) (xs : List Datum) : Heap :=
  loadFrame (sourceBody i).arity (image mem xs)

theorem mirror (i : Nat) (mem : Heap) (xs : List Datum) : Mirror mem (enter i mem xs) := by
  intro r
  have eq : enter i mem xs (push r) = value push (mem (pop (push r))) := by
    cases r <;> rfl
  rw [eq,pop_push]

theorem arg (arity : xs.length = (sourceBody i).arity) (pos : xs[k]? = some v) :
    enter i mem xs (.localSlot (k+1)) = value push v := by
  obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp pos
  rw [arity] at h
  simp only [enter,loadFrame,ite_eq_left h,image,pos,Option.getD_some]

def paths (i : Nat) := mutablePaths (sourceBody i).decl

def censusLoans :=
  let all := (List.range count).map paths
  (all.countP (fun xs => !xs.isEmpty),all.flatten.length,
    all.flatten.countP (fun p => match p with | .arg _ => false | _ => true))

set_option maxHeartbeats 38000000 in
theorem loans :
    (List.range count).all (fun i =>
      decide ((paths i).length ≤ 2) && (paths i).all fun p =>
        decide (HayateRustUllbcWriteback.source p < (sourceBody i).arity)) = true ∧
      censusLoans = (59,68,8) := by decide +kernel

theorem footprint (top : i < count) :
    (paths i).length ≤ 2 ∧ ∀ p ∈ paths i,
      HayateRustUllbcWriteback.source p < (sourceBody i).arity := by
  have h := List.all_eq_true.mp loans.1 i (List.mem_range.mpr top)
  simpa only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using h

def reply (i : Nat) (mem : Heap) (values : List Datum) (post : Heap) : Option Reply := do
  let v ← exportValue (← (post (.localSlot 0)).present)
  let writes ← (paths i).mapM (update mem values post)
  return ⟨v,writes⟩

theorem reply_iff :
    reply i mem xs post = some ans ↔
      (post (.localSlot 0)).present = some (value push ans.value) ∧
      Updates mem xs post (paths i) ans.changes := by
  constructor
  · intro ok
    rw [reply] at ok
    obtain ⟨v,ret,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨w,good,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨cs,wrote,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact ⟨ret.trans (congrArg some (export_iff.mp good)),updates_iff.mp wrote⟩
  · rintro ⟨ret,wrote⟩
    rw [reply,ret,updates_iff.mpr wrote]
    simp only [Option.bind_eq_bind,Option.bind_some,HayateRustUllbcEscape.imported]
    rfl

theorem preserved_tag (h : reply i mem xs post = some ans) :
    tagOrBits ans.value = tagOrBits (post (.localSlot 0)) := by
  have obs := HayateRustUllbcBranchReads.present (reply_iff.mp h).1
  rw [obs]
  cases ans.value with
  | data _ variant _ => cases variant <;> rfl
  | _ => rfl

theorem no_changes (h : reply i mem xs post = some ans) (no : paths i = []) :
    ans.changes = [] := by
  have updates := (reply_iff.mp h).2
  rw [no] at updates
  exact (Option.some.inj (updates_iff.mpr updates)).symm

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
