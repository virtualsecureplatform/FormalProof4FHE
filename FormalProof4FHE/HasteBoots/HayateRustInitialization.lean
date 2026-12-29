module
public import FormalProof4FHE.HasteBoots.HayateRustDefined

@[expose] public section
/-!
# Availability at every instruction including the return
-/
namespace FormalProof4FHE.HasteBoots.HayateRustInitialization

open HayateRustMir HayateRustCalls HayateRustLocals HayateRustAssignments
open HayateRustProvenance HayateRustRun HayateRustOperands
open HayateRustAvailable (Log)
open HayateRustDefined
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {model : Model α} {a c : Call α} {m : Method} {q : Equations}
    {p : HayateRustAssignments.Program} {k : Partition} {pc dst : Nat} {b : Bool} {f : Locals}
    {j l : Journal α} {ref : SiteRef} {x y : S} {ts : Log α S} {invoke : Invoke α S}
variable {r t : Register} {d i bits rest : Nat} {v : Option Term}
    {op : Instruction} {D : Type} {xs : List (Tick D)}
abbrev Entries := Nat → Nat

def subset (x y : Nat) := (x &&& y) == x

def post : Terminator → Bool
  | .ret (some _) => true
  | _ => false

def readsOptional (p : HayateRustAssignments.Program) (k : Partition)
    (pc bits : Nat) : Option SiteRef → Bool
  | none => true
  | some ref => ready p k pc bits false ref

def observers (p : HayateRustAssignments.Program) (k : Partition)
    (pc bits : Nat) (result : Bool) : Instruction → Bool
  | .visit ref => ready p k pc bits result ref
  | .invoke ref _ _ other =>
    ready p k pc bits false ref && readsOptional p k pc bits other
  | _ => true

def inspect (p : HayateRustAssignments.Program) (k : Partition) (m : Method)
    (bb : Block) : Nat → List Instruction → Nat → Bool × Nat
  | _, [], bits => (true,bits)
  | n, op :: ops, bits =>
    let rest := inspect p k m bb (n+1) ops (live m bits op (p.write bb.number n))
    let ret := post bb.endOp && ops.isEmpty
    (observers p k (bb.number+1) bits ret op && rest.1, rest.2)

def out (p : HayateRustAssignments.Program) (k : Partition) (m : Method)
    (entry : Entries) (bb : Block) (bits : Nat) : Destinations → Bool
  | .stop => true
  | .goto dst => subset (entry dst) bits
  | .choose arms => arms.all fun a =>
    subset (entry a.dst) bits &&
    (checks m bb a.dst).all (fun g => active bits false (p.probe g.src)) &&
    readsOptional p k (bb.number+1) bits a.marker

def supported (p : HayateRustAssignments.Program) (k : Partition) (m : Method)
    (entry : Entries) (bb : Block) :=
  let result := inspect p k m bb 0 bb.instructions (entry (bb.number+1))
  result.1 && out p k m entry bb result.2 (bb.endOp.exits m.checked)

def valid (p : HayateRustAssignments.Program) (k : Partition) (m : Method) (entry : Entries) :=
  subset (entry 1) (fromInputs p) && m.blocks.all (supported p k m entry)
variable {bb : Block} {dest : Destinations} {ents : Entries}

theorem on_return (h : Exit m bb r (bb.endOp.exits m.checked) xs dst)
    (ret : post bb.endOp = true) (returns : m.checked = true) : r 0 = 0 := by
  have endOp : ∃ ref, bb.endOp = .ret (some ref) := by
    unfold post at ret
    split at ret
    · exact ⟨_,by assumption⟩
    · contradiction
  obtain ⟨ref,eq⟩ := endOp
  rw [eq,Terminator.exits,returns,ite_eq_left rfl] at h
  cases h with
  | branch _ mem taken =>
    obtain rfl := List.mem_singleton.mp mem
    simpa only [Arm.allows,List.contains_cons,List.contains_nil,Bool.or_false,beq_iff_eq]
      using taken
end
end FormalProof4FHE.HasteBoots.HayateRustInitialization
