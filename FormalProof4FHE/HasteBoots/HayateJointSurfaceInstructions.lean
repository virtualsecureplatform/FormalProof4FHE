module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceChecks
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceUllbc
public import FormalProof4FHE.HasteBoots.HayateRustOperands

@[expose] public section
/-! Connect the projected roots to the complete release blocks. The program counter selects the same block on both sides of the projection. -/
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

def source (i j : Nat) := (sourceBody i).blocks.find? (fun x => x.number == j)
def control (i j : Nat) := (methods i).blocks.find? (fun x => x.number == j)

structure Aligned (i : Nat) (raw : BasicBlock) (b : Block) : Prop where
  number : raw.number = b.number
  body : statements releaseLayout (siteHooks i raw.number) raw.body = b.statements
  exit : terminator releaseLayout (siteHooks i raw.number) raw.exit = b.endOp

theorem aligned (same : compile releaseLayout (siteHooks i) raw = HayateRustUllbcProjection.view b) :
    Aligned i raw b := by
  obtain ⟨no,body,last⟩ := Code.mk.inj same
  exact ⟨no,body,last⟩

theorem lookup (i j : Nat) :
    (source i j).map (compile releaseLayout (siteHooks i)) = (control i j).map HayateRustUllbcProjection.view := by
  have h := congrArg (List.find? (fun x : Code => x.number == j)) (projected i)
  rw [List.find?_map,List.find?_map] at h
  exact h

theorem selected (hit : source i j = some raw) :
    ∃ b, control i j = some b ∧ Aligned i raw b := by
  have h := lookup i j
  rw [hit,Option.map_some] at h
  obtain ⟨b,pick,eq⟩ := Option.map_eq_some_iff.mp h.symm
  exact ⟨b,pick,aligned eq.symm⟩

theorem original (hit : control i j = some b) :
    ∃ raw, source i j = some raw ∧ Aligned i raw b := by
  have h := lookup i j
  rw [hit,Option.map_some] at h
  obtain ⟨raw,pick,eq⟩ := Option.map_eq_some_iff.mp h
  exact ⟨raw,pick,aligned eq⟩

theorem number (hit : source i j = some raw) : raw.number = j := by
  have eq := List.find?_some hit
  exact beq_iff_eq.mp eq

theorem valid (hit : source i j = some raw) :
    blockOK releaseLayout (table (sourceBody i).locals) (siteHooks i) raw = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp (sourceOK i)).2 raw
    (List.mem_of_find?_eq_some hit)

theorem exitOK (hit : source i j = some raw) :
    endOK releaseLayout (table (sourceBody i).locals) raw.exit = true ∧
      hookOK releaseLayout raw (siteHooks i j) = true := by
  rw [←number hit]
  have h := Bool.and_eq_true_iff.mp (valid hit)
  exact ⟨(Bool.and_eq_true_iff.mp h.1).2,h.2⟩

def checked (i : Nat) :=
  ((sourceBody i).locals.head?.map releaseLayout.resultType).getD false

set_option maxHeartbeats 52000000 in
theorem returns :
    (List.range count).all (fun i => checked i == (methods i).checked) = true := by
  decide +kernel

theorem result (top : i < count) : checked i = (methods i).checked :=
  beq_iff_eq.mp (List.all_eq_true.mp returns i (List.mem_range.mpr top))

theorem normal (ok : Normal methods library m fx (.body i) a x y) :
    Run library m fx (.body i) a x y :=
  HayateRustOperands.Normal.run compiled_methods ok

theorem openings (params : Rotation m (a.arg 0))
    (ok : Normal methods library m fx (.body (rootId s)) a x y) :
    ∃ e, Trace.Accepted e m fx s a x y :=
  accepted params (normal ok)

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
