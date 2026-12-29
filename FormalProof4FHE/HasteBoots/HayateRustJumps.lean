module
public import FormalProof4FHE.HasteBoots.HayateRustControlValues

@[expose] public section
/-!
# Direct Rust branch and normal-return semantics
-/
namespace FormalProof4FHE.HasteBoots.HayateRustJumps

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustRun HayateRustOperands HayateRustDataFlow
open HayateRustAvailable (Log)
open HayateRustSnapshots HayateRustCells
open HayateRustFrozen
open HayateRustValueReads
open HayateRustSwitches
open HayateRustControlValues
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model : Model α} {a c : Call α} {m : Method}
    {p : HayateRustAssignments.Program} {pc dst bits n : Nat} {f : Locals}
    {j l : Journal α} {ref : SiteRef} {x y : S} {ts : Log α S} {invoke : Invoke α S}
variable {bank : Bank α} {slot : Option Nat} {returned : Value α} {w : Option Term}
    {op : Instruction} {bits' : Nat}
variable {r t : Register} {bb : Block} {dest : Destinations}
    {xs ys : Log α S} {ops : List Instruction}
variable {code : MethodCode} {k : Certificate} {tag : Option Producer}
    {old : Option Fact} {d i : Nat}
variable {D : Type}
/-- Exit rules use only Rust destination registers. An exit never
    consults the list of immutable operand checks. A false Boolean
    arm can observe a virtual assertion at that instruction. -/
inductive Jump (checked : Bool) (r : Register) :
    Terminator → List (Tick D) → Nat → Prop
  | ret (hook : Option SiteRef) (pass : checked = true → r 0 = 0) :
      Jump checked r (.ret hook) [] 0
  | jump (j : Nat) : Jump checked r (.jump j) [] (j+1)
  | drop (j : Nat) : Jump checked r (.drop j) [] (j+1)
  | assertOk (j : Nat) : Jump checked r (.assertOk j) [] (j+1)
  | invoke (d : Nat) (fn : Callee) (j : Nat) : Jump checked r (.invoke d fn j) [] (j+1)
  | yes (d u v : Nat) (e : Option SiteRef) (h : r d ≠ 0) :
      Jump checked r (.bool d u v e) [] (u+1)
  | no (d u v : Nat) (e : Option SiteRef) (x : D) (h : r d = 0) :
      Jump checked r (.bool d u v e) (markers x e) (v+1)
  | found (d : Nat) (table : List (Nat × Nat)) (other dst : Nat)
      (entry : (r d,dst) ∈ table) :
      Jump checked r (.switchInt d table other) [] (dst+1)
  | fallback (d : Nat) (table : List (Nat × Nat)) (other : Nat)
      (miss : r d ∉ table.map Prod.fst) :
      Jump checked r (.switchInt d table other) [] (other+1)

variable {block : Block} {endOp : Terminator} {us : List (Tick D)}

/-- The only extra events in the earlier semantics are silent tests. -/
theorem Jump.exit (h : Jump m.checked r endOp us dst) (v : D) (block : Block) :
    ∃ gs : List Guard, Exit m block r (endOp.exits m.checked) (gs.map Tick.test ++ us) dst := by
  cases h with
  | jump | drop | assertOk | invoke => exact ⟨[],.goto _⟩
  | ret hook pass =>
    cases flag : m.checked with
    | false => rw [Terminator.exits]; exact ⟨[],.goto _⟩
    | true =>
      rw [Terminator.exits]
      exact ⟨checks m block 0,.branch (a := ⟨0,true,[0],0,none⟩) v List.mem_cons_self
        (by simp [Arm.allows,pass flag])⟩
  | yes d u z e h =>
    exact ⟨checks m block (u+1),.branch (a := ⟨d,false,[0],u+1,none⟩) v
      List.mem_cons_self (by simp [Arm.allows,h])⟩
  | no d u z e x h =>
    exact ⟨checks m block (z+1),.branch (a := ⟨d,true,[0],z+1,e⟩) x
      (by simp) (by simp [Arm.allows,h])⟩
  | found d table other k entry =>
    refine ⟨checks m block (k+1),.branch (a := ⟨d,true,[r d],k+1,none⟩) v ?_
      (by simp [Arm.allows])⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,entry,rfl⟩)
  | fallback d table other miss =>
    exact ⟨checks m block (other+1),.branch
      (a := ⟨d,false,table.map Prod.fst,other+1,none⟩) v
      (List.mem_append_right _ List.mem_cons_self) (by simp [Arm.allows,miss])⟩

theorem erased (gs : List Guard) :
    events ((gs.map Tick.test : List (Tick D)) ++ us) = events us := by
  induction gs with
  | nil => rfl
  | cons g gs ih => exact ih

theorem checksBefore {gs : List Guard}
    (valid : ∀ g, Tick.test g ∈ gs.map Tick.test ++ xs →
      g.admits (HayateRustControlValues.read model a bank (p.probe g.src)) = true)
    (rest : Observe p m model a invoke bank x xs y) :
    Observe p m model a invoke bank x (gs.map Tick.test ++ xs) y := by
  induction gs with
  | nil => exact rest
  | cons g gs ih =>
    exact .test (valid _ List.mem_cons_self) (ih (fun g mem => valid _ (List.mem_cons_of_mem _ mem)))
end
end FormalProof4FHE.HasteBoots.HayateRustJumps
