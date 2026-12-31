module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMutation

@[expose] public section
/-! Recover the exact MIR branch, guard tests and return condition from Rust control transfers. Only the actual comparison operands and return slot determine the outcome. -/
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
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcStore (rebuild away)
variable {slot : Root} {r : Register} {ptr : HayateRustUllbcHeap.Address} {src : Place} {arg : HayateRustUllbc.Operand}
    {args : List HayateRustUllbc.Operand} {tag : Nat} {rhs : HayateRustUllbc.Value} {st : HayateRustUllbc.Step} {ss : List HayateRustUllbc.Step}
open HayateRustUllbcRvalue (borrow aggregate)
open HayateRustUllbcHeap (address)
variable {x₀ x₁ : HayateRustUllbc.Operand} {expr : BinOp} {form : Aggregate} {cv : Cast}
open HayateRustMir (Statement Instruction Tick Steps Workers)
open HayateRustUllbcProjection (assignment lower)
variable {D : Type} {mark : D} {hook : Hook} {last : Bool} {stmt : Statement}
open HayateRustUllbcEffects (destination follow)
open HayateRustUllbcExit (leave readBits drop choose)
open HayateRustMir (Arm Method Terminator Exit markers)
open HayateRustJumps (Jump)
variable {code : Method} {term : Terminator} {exit : End} {cond : HayateRustUllbc.Operand}
    {ts us : List (Tick D)} {cs : List Change} {c : Change} {before : Heap}

def nextPC : Option Nat → Nat
  | none => 0
  | some j => j+1

def passed (i : Nat) (mem : Heap) : Prop :=
  checked i = true → tagOrBits (mem (.localSlot 0)) = some 0

def closing (mark : D) (mem : Heap) : Terminator → List (Tick D)
  | .bool d _ _ hook => if observe mem d = 0 then markers mark hook else []
  | _ => []

theorem Tracks.test (tr : Tracks mem r) (direct : cond.direct = some d)
    (got : readBits mem cond = some (n,after)) : r d = n ∧ observe mem d = n := by
  have h : tagOrBits (mem (.localSlot d)) = some n := by
    rw [HayateRustUllbcBranchReads.read_slot direct got]
    rfl
  exact ⟨tr d n h,by rw [observe,h];rfl⟩

theorem chosen {choices : List (Nat × Nat)}
    (w : r d = n) (flag : Bool) :
    Jump (D := D) flag r (.switchInt d choices j) [] (choose n j choices + 1) := by
  rw [HayateRustUllbcBranchReads.selected]
  have selected := HayateRustLeave.selected n choices
  cases e : HayateRustLeave.select n choices <;> rw [e] at selected
  · exact .fallback _ _ _ (by rw [w];exact selected)
  · exact .found _ _ _ _ (by rw [w];exact selected)

theorem jump (tr : Tracks mem r) (typeOK : endOK releaseLayout (table (sourceBody i).locals)
    exit = true) (ok : leave cleanup false mem exit = some (pc,after))
    (ret : pc = none → passed i after) (mark : D) (hook : Hook) :
    let t := terminator releaseLayout hook exit
    Jump (checked i) r t (closing mark mem t) (nextPC pc) := by
  cases exit with
  | abort => contradiction
  | ret =>
    rw [leave] at ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact .ret _ (fun h => tr _ _ (ret rfl h))
  | jump =>
    cases ok
    exact .jump _
  | call =>
    cases ok
    exact .invoke _ _ _
  | drop =>
    rw [leave] at ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact .drop _
  | check =>
    rw [(HayateRustUllbcExit.asserted ok).1]
    exact .assertOk _
  | bool cond t f =>
    obtain ⟨d,eq⟩ := Option.isSome_iff_exists.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp typeOK).1).1
    simp only [terminator,eq,Option.getD_some,closing]
    rcases HayateRustUllbcExit.branch ok with ⟨read,rfl⟩|⟨read,rfl⟩
    · obtain ⟨test,obs⟩ := tr.test eq read
      rw [ite_eq_left obs]
      exact .no _ _ _ _ _ test
    obtain ⟨test,obs⟩ := tr.test eq read
    rw [ite_eq_right (show observe mem d ≠ 0 by omega)]
    exact .yes _ _ _ _ (by omega)
  | switchInt cond choices other =>
    obtain ⟨d,eq⟩ := Option.isSome_iff_exists.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp typeOK).1).1
    obtain ⟨n,read,rfl⟩ := HayateRustUllbcExit.switch ok
    simp only [terminator,eq,Option.getD_some,closing]
    exact chosen (tr.test eq read).1 _

/-- Exactly the tests attached to the chosen arm. Unconditional
successors produce no guard tests. -/
def probes (code : Method) (b : Block) (dst : Nat) : List HayateRustCalls.Guard :=
  match b.endOp.exits code.checked with
  | .choose _ => HayateRustMir.checks code b dst
  | _ => []

def leaveReports (i : Nat) (b : Block) (pc : Option Nat) (mem : Heap) (mark : D) :=
  (probes (methods i) b (nextPC pc)).map Tick.test ++ closing mark mem b.endOp

theorem precise (h : Jump code.checked r b.endOp ts d) (mark : D) :
    Exit code b r (b.endOp.exits code.checked)
      ((probes code b d).map Tick.test ++ ts) d := by
  unfold probes
  generalize hb : b.endOp = term at *
  cases h with
  | jump | drop | assertOk | invoke => exact .goto _
  | ret hook pass =>
    cases flag : code.checked with
    | false => exact .goto _
    | true =>
      exact .branch (a := ⟨0,true,[0],0,none⟩) mark List.mem_cons_self
        (by simp [Arm.allows,pass flag])
  | yes d u z e h =>
    exact .branch (a := ⟨d,false,[0],u+1,none⟩) mark
      List.mem_cons_self (by simp [Arm.allows,h])
  | no d u z e x h =>
    exact .branch (a := ⟨d,true,[0],z+1,e⟩) x
      (by simp) (by simp [Arm.allows,h])
  | found d table other k entry =>
    refine .branch (a := ⟨d,true,[r d],k+1,none⟩) mark ?_ (by simp [Arm.allows])
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,entry,rfl⟩)
  | fallback d table other miss =>
    exact .branch (a := ⟨d,false,table.map Prod.fst,other+1,none⟩) mark
      (List.mem_append_right _ List.mem_cons_self) (by simp [Arm.allows,miss])

theorem leaves (safe : DropSafe cleanup) (top : i < count) (hit : source i j = some raw)
    (align : Aligned i raw b) (tr : Tracks mem r)
    (ok : leave cleanup false mem raw.exit = some (pc,after))
    (ret : pc = none → passed i after) (mark : D) :
    Exit (methods i) b r (b.endOp.exits (methods i).checked)
      (leaveReports i b pc mem mark) (nextPC pc) ∧ Tracks after r := by
  have h := jump tr (exitOK hit).1 ok ret mark (siteHooks i raw.number)
  dsimp only at h
  rw [align.exit,result top] at h
  exact ⟨precise h mark,tr.keep (left_stable safe ok)⟩

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
