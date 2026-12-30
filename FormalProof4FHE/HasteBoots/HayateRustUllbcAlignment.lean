module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Ullbc

@[expose] public section
/-!
# Each released basic block and its projection in both directions
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcAlignment

open HayateRustUllbc HayateRustUllbcProjection HayateRustUllbcValidation
open HayateRustMir (Block)
open HayateRustSource (sourceBody siteHooks releaseLayout methods sourceOK projected)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k s t : Nat} {bb : BasicBlock} {b : Block} {st : Step} {p : Place} {rhs : Value}
def Aligned (i : Nat) (bb : BasicBlock) (b : Block) : Prop :=
  compile releaseLayout (siteHooks i) bb = view b

theorem number (h : Aligned i bb b) : bb.number = b.number :=
  congrArg Code.number h

theorem body (h : Aligned i bb b) :
    statements releaseLayout (siteHooks i bb.number) bb.body = b.statements :=
  congrArg Code.statements h

theorem ending (h : Aligned i bb b) :
    terminator releaseLayout (siteHooks i bb.number) bb.exit = b.endOp :=
  congrArg Code.endOp h

theorem lower (hit : bb ∈ (sourceBody i).blocks) :
    ∃ b ∈ (methods i).blocks, Aligned i bb b := by
  have h := List.mem_map_of_mem (f := compile releaseLayout (siteHooks i)) hit
  rw [projected] at h
  obtain ⟨b,mem,eq⟩ := List.mem_map.mp h
  exact ⟨b,mem,eq.symm⟩

theorem lift (hit : b ∈ (methods i).blocks) :
    ∃ bb ∈ (sourceBody i).blocks, Aligned i bb b := by
  have h := List.mem_map_of_mem (f := view) hit
  rw [← projected] at h
  exact List.mem_map.mp h

theorem position (i k : Nat) :
    (sourceBody i).blocks[k]?.map (compile releaseLayout (siteHooks i)) =
      (methods i).blocks[k]?.map view := by
  rw [← List.getElem?_map, projected, List.getElem?_map]

theorem slots (i : Nat) :
    (sourceBody i).arity < (sourceBody i).locals.length ∧
    faithful (sourceBody i).locals = true := by
  have h := (Bool.and_eq_true_iff.mp (sourceOK i)).1
  exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩

theorem local_type (h : hasType (table (sourceBody i).locals) s t = true) :
    (sourceBody i).locals[s]? = some t := by
  obtain ⟨bound,e⟩ := Bool.and_eq_true_iff.mp h
  have lt : s < (sourceBody i).locals.length := of_decide_eq_true bound
  have eq := congrArg (fun xs : List Nat => xs[s]?) (beq_iff_eq.mp (slots i).2)
  rw [List.getElem?_map, List.getElem?_range lt, Option.map_some, beq_iff_eq.mp e] at eq
  exact eq.symm
abbrev env (i : Nat) := table (sourceBody i).locals

theorem checked (hit : bb ∈ (sourceBody i).blocks) :
    blockOK releaseLayout (env i) (siteHooks i) bb = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp (sourceOK i)).2 bb hit

theorem read (hit : bb ∈ (sourceBody i).blocks) (mem : st ∈ bb.body) :
    stepOK (env i) st = true :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked hit)).1).1 st mem

theorem write (hit : bb ∈ (sourceBody i).blocks) (mem : Step.assign p rhs ∈ bb.body) :
    ∃ d, p.base = some d ∧ placeOK (env i) p = true ∧ valueOK (env i) rhs = true := by
  have h := read hit mem
  simp only [stepOK, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨⟨d,e⟩,ok⟩,val⟩ := h
  exact ⟨d,e,ok,val⟩

theorem exits (hit : bb ∈ (sourceBody i).blocks) :
    endOK releaseLayout (env i) bb.exit = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (checked hit)).1).2

theorem monitoring (hit : bb ∈ (sourceBody i).blocks) :
    hookOK releaseLayout bb (siteHooks i bb.number) = true :=
  (Bool.and_eq_true_iff.mp (checked hit)).2

theorem call (hit : bb ∈ (sourceBody i).blocks) {inv : Invocation}
    (h : bb.exit = .call inv j k) :
    ∃ d, inv.dest.base = some d ∧ placeOK (env i) inv.dest = true ∧
      targetOK (env i) inv.func = true ∧ inv.args.all (argumentOK (env i)) = true := by
  have e := exits hit
  simp only [h, endOK, Bool.and_eq_true, Option.isSome_iff_exists] at e
  obtain ⟨⟨⟨⟨d,eq⟩,ok⟩,target⟩,args⟩ := e
  exact ⟨d,eq,ok,target,args⟩
theorem slot {arg : Operand} (h : testOK (env i) t arg = true) :
    ∃ d, arg.direct = some d ∧ (sourceBody i).locals[d]? = some t := by
  simp only [testOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨ok,ty⟩,argOK⟩ := h
  subst t
  cases arg with
  | lit => cases ok
  | copy p | move p =>
    cases p <;> try cases ok <;> done
    exact ⟨_,rfl,local_type argOK⟩

theorem branch (hit : bb ∈ (sourceBody i).blocks) {cond : Operand}
    (h : bb.exit = .bool cond j k) :
    ∃ d, cond.direct = some d ∧ (sourceBody i).locals[d]? = some releaseLayout.boolean := by
  have e := exits hit
  rw [h] at e
  exact slot e

theorem switch (hit : bb ∈ (sourceBody i).blocks) {cond : Operand}
    {arms : List (Nat × Nat)} (h : bb.exit = .switchInt cond arms j) :
    ∃ d, cond.direct = some d ∧ (sourceBody i).locals[d]? = some releaseLayout.isize := by
  have e := exits hit
  rw [h] at e
  exact slot e

theorem assertion (hit : bb ∈ (sourceBody i).blocks) {cond : Operand}
    {expected : Bool} {panic : Panic} (h : bb.exit = .check cond expected panic j k) :
    ∃ d, cond.direct = some d ∧ (sourceBody i).locals[d]? = some releaseLayout.boolean := by
  have e := exits hit
  rw [h] at e
  exact slot e
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcAlignment
