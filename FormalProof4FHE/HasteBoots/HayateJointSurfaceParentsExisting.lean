module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsRegions
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceParentsHistory

@[expose] public section
/-! Preserve the occupied inputs while admitting new heap allocations. -/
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
open HayateRustUllbcResult (Payload transform)
open HayateRustMir (Callee Poll)
open HayateRustUllbcProjection (regular callee)
variable {f : Payload} {id : Nat} {input : Datum} {rest : List Datum}
variable {lib : Imports S} {h : Handler S} {child : Child S} {current updated resultHeap : Heap}
    {z : S} {meth : Callee}
variable {p p' : Passage S} {ps qs : List (Passage S)} {event : Option Receipt}
    {receipt : Receipt} {gas : Nat}
variable {flag : Bool} {data : D}
open HayateRustOperands (Journal Execute Executes Invoke)
open HayateRustRun (Line)
open HayateRustMir (events)
variable {reg reg' reg'' : Journal α} {instr instr' : List (Tick (HayateRustRun.Span α S))}
    {invoke₁ invoke₂ : Invoke α S} {base : S} {log : List (Line α S)}
    {action : Call α}
variable {view : View α S}
open HayateRustCalls (Guard)
namespace Blocks
open HayateRustOperands (Dispatch Ready evaluate)
variable {pick : Decode α S} {entry : Input α S}
namespace Parents
open Loop Loop.Wiring Loop.Wiring.Prelude
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcRelocate (value push)
variable {m₀ m₁ m₂ m₃ : Heap} {a₀ a₁ : Addr} {ev : Receipt} {P : Nat → Heap → Prop}
    {keep : List Nat} {pcs : List Nat}
open HayateRustUllbcEffects (base store_away)
open Scratch (unchanged take_kept writable operation direct prepared_kept write_kept)
variable {fn : Target} {scope : Nat → Bool} {pre : List Nat}
variable {a₂ a₃ : Addr} {ℓ : Nat} {packet : Datum}
open HayateRustUllbcRelocate renaming address → migrate
variable {back : Incoming} {dst srcPC : Nat} {zone : Nat → Bool}

/-- The rotation may allocate fresh boxes. All occupied allocations at
entry, the globals, and the three shared argument slots remain unchanged. -/
structure Existing (mem after : Heap) : Prop where
  occupied : ∀ ℓ, mem (.allocation ℓ) ≠ .vacant → after (.allocation ℓ) = mem (.allocation ℓ)
  globals : ∀ g, after (.global g) = mem (.global g)
  setup : after (.localSlot 2) = mem (.localSlot 2)
  proof : after (.localSlot 4) = mem (.localSlot 4)
  parameters : after (.localSlot 1) = mem (.localSlot 1)

theorem Existing.refl (mem : Heap) : Existing mem mem :=
  ⟨fun _ _ => rfl,fun _ => rfl,rfl,rfl,rfl⟩

theorem Existing.thenKept (prev : Existing m₀ mem) (more : Wiring.Kept [1,2,4] mem after) :
    Existing m₀ after :=
  ⟨fun ℓ h => (more.allocations ℓ).trans (prev.occupied ℓ h),
    fun g => (more.globals g).trans (prev.globals g),
    (more.slot_eq (by decide)).trans prev.setup,(more.slot_eq (by decide)).trans prev.proof,
    (more.slot_eq (by decide)).trans prev.parameters⟩

theorem Existing.fresh (prev : Existing m₀ mem) (empty : mem (.allocation ℓ) = .vacant) :
    m₀ (.allocation ℓ) = .vacant := by
  by_contra live
  exact live ((prev.occupied ℓ live).symm.trans empty)

theorem Existing.store (prev : Existing m₀ mem) (empty : m₀ (.allocation ℓ) = .vacant)
    (addr : HayateRustUllbcEffects.base a₀ = some (.allocation ℓ))
    (done : store mem a₀ v = some after) : Existing m₀ after := by
  refine ⟨?_,fun g => (store_away done (.inr ⟨g,rfl⟩)).trans (prev.globals g),
    (store_away done (.inl (by rw [addr];simp))).trans prev.setup,
    (store_away done (.inl (by rw [addr];simp))).trans prev.proof,
    (store_away done (.inl (by rw [addr];simp))).trans prev.parameters⟩
  intro r present
  have diff : ℓ ≠ r := by rintro rfl;exact present empty
  exact (store_away done (.inl (by rw [addr];simp [diff]))).trans (prev.occupied r present)

theorem Existing.load (prev : Existing mem after) (out : Wiring.Outer a₀)
    (ok : a₀.load mem = some v) : a₀.load after = some v := by
  induction a₀ generalizing v with
  | root r =>
    cases r with
    | localSlot d => exact (out d rfl).elim
    | global g => rw [Addr.load,prev.globals];exact ok
    | allocation ℓ =>
      have occupied : mem (.allocation ℓ) ≠ .vacant := by
        intro h
        rw [Addr.load,h] at ok
        contradiction
      rw [Addr.load,prev.occupied _ occupied]
      exact ok
  | staticText => exact ok
  | field _ _ _ ih | element _ _ ih | metadata _ ih | slice _ _ ih =>
    rw [Addr.load] at ok ⊢
    obtain ⟨obj,read,rest⟩ := Option.bind_eq_some_iff.mp ok
    exact Option.bind_eq_some_iff.mpr ⟨obj,ih out read,rest⟩

theorem Main.kept (original : Main packet s mem) (live : packet ≠ .vacant)
    (preserved : Existing mem after) : Main packet s after := by
  obtain ⟨⟨a,slot,cfg⟩,ℓ,cell,ptr⟩ := original
  have ok : mem (.allocation ℓ) ≠ .vacant := by rwa [cell]
  exact ⟨⟨a,preserved.setup.trans slot,cfg.outside,
      preserved.load (a₀ := rotationConfig a) cfg.outside cfg.main,
      preserved.load (a₀ := switchingConfig (switchAddress a)) cfg.outside cfg.switching⟩,
    ℓ,(preserved.occupied _ ok).trans cell,preserved.proof.trans ptr⟩

theorem Before.existing {exceptions : List Nat}
    (seen : Before lib i dst mem after) (safety : Foreign lib) (drops : LocalDrops lib.cleanup)
    (closed : backwards i zone = true) (top : i < count) (stop : zone dst = true)
    (check : covers i zone exceptions = true)
    (special : ∀ j m₀ m₁, j ∈ exceptions → History lib i j mem m₀ (Existing mem) →
      Existing mem m₀ → Transition lib i j m₀ m₁ → Existing mem m₁) :
    Existing mem after := by
  apply seen.induct closed top stop (.refl mem)
  intro j m₀ m₁ live history prior step
  by_cases loan : j ∈ exceptions
  · exact special _ _ _ loan history prior step
  apply prior.thenKept
  obtain ⟨p,fuel,depth,valid,rfl,rfl,rfl⟩ := step
  have ok := List.all_eq_true.mp check p.raw (List.mem_of_find?_eq_some valid.hit)
  simp only [light,number valid.hit,live,Bool.not_true,Bool.false_or,
    List.contains_eq_mem,decide_eq_false loan,Bool.and_eq_true] at ok
  exact (Scratch.locals_kept valid.localRun ok.1).trans
    (light_exit safety drops ok.2 ⟨_,_,valid.hit,valid.localRun,rfl⟩ valid.called valid.leaves)

end Parents
end Blocks

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
