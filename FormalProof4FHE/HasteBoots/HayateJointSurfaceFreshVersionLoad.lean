module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVersionCode

@[expose] public section
/-! Evaluate the version check on the real heap, with the Rust u32 width. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model Guard Expr)
open HayateRustMir (Method Tick Register SiteRef events Walk)
open HayateRustOperands (Journal Ready evaluate)
open HayateRustAvailable (Timely Timeline Available Needed)
open HayateRustDataFlow (Stable Mode)
open HayateRustSimulation (Permitted accepting)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n fuel depth : Nat} {a c : Call α} {m : Model α}
    {reg : Journal α} {ref : SiteRef} {r : Register} {code : Method}
    {ticks before rest more : StepsOf α S} {g : Guard} {mode : Mode}
    {span : HayateRustRun.Span α S} {es : List Expr}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {pre ps tail : List (Passage S)}
open HayateRustFlow (Follows Event Plan)
open HayateRustRun (Line Across Effects)
open HayateRustCalls (Target)
open HayateRustSimulation (events_append events_test)
variable {D : Type} {mark : D} {ts : List (Tick D)} {pc : Option Nat}
    {es₀ : List (Line α S)} {e : Line α S}
open Erasure (Base State watch written)
open Logged (Router)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop : State α T}
    {point : Decode α (State α T)} {fx : Effects α S} {target : Target}
open HayateRustAccepted (Surface)
open HayateRustFlow (Stage)
variable {plan : HayateRustFlow.Plan} {st : Stage} {name : String}
    {em : Emission α (Base T)} {ts : List (Line α (State α T))}
open Loop.Wiring.Prelude (Radix Other)
open Cells (Services)
open Erasure (Book decorate)
variable {s : Surface} {svc : Services α T} {radix : Radix} {other : Other}
    {initial : Base T} {machine : Imports (State α T)}
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
variable {k l : Nat} {v : Entry}
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcRelocate (value push)
open Parents (Main InputKey Configuration Front ambient)
variable {packet : Datum} {after : Heap} {idx version : Nat}
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (operation splitSteps locals_kept)
open HayateRustUllbcStore (replace)
open HayateRustUllbcMove (take)
open HayateRustUllbc (Place)
variable {slotTy ty decl gidx expected actual : Nat} {ptr : Addr}

theorem version_load (pointer : mem (.localSlot 4) = .pointer ptr none)
    (payload : (ptr.field (.adt decl none) 0).load mem = some (.bits actual))
    (constant : mem (.global gidx) = .bits expected)
    (slotTy ty : Nat) :
    ∃ final, localSteps (compareVersion slotTy ty decl gidx) mem = some final ∧
      observe final 6 = (actual % 2^32 != expected % 2^32).toNat := by
  have field : HayateRustUllbcHeap.read mem (versionField slotTy ty decl) = some (.bits actual) := by
    have pos : HayateRustUllbcHeap.address mem (versionField slotTy ty decl) = some (ptr.field (.adt decl none) 0) := by
      simp only [versionField,HayateRustUllbcHeap.address,Addr.load,pointer,
        Option.bind_eq_bind,Option.bind_some]
      rfl
    rw [HayateRustUllbcHeap.read,pos,Option.bind_eq_bind,Option.bind_some]
    exact payload
  let mid := replace mem (.localSlot 7) (.bits actual)
  have load : MachineCode.step mem (.assign (.slot 7 3061)
      (.use (.copy (versionField slotTy ty decl)) true)) = some mid := by
    simp only [MachineCode.step,MachineCode.evaluate,take,HayateRustUllbcHeap.operand,field,Option.bind_eq_bind,
      Option.bind_some]
    rfl
  let edge := replace mid (.localSlot 7) .vacant
  let finish := replace edge (.localSlot 6) (.bits (actual % 2^32 != expected % 2^32).toNat)
  refine ⟨finish,?_,rfl⟩
  rw [compareVersion,localSteps,load,Option.bind_eq_bind,Option.bind_some,localSteps]
  have move : take mid (.move (.slot 7 3061)) = some (.bits actual,edge) := rfl
  have literal : take edge (.copy (.global gidx 3061)) = some (.bits expected,edge) := by
    change (do let v ← (mem (.global gidx)).present; pure (v,edge)) = _
    rw [constant]
    rfl
  simp only [MachineCode.step,MachineCode.evaluate,MachineCode.binary,move,literal,Option.bind_eq_bind,
    Option.bind_some]
  rfl

theorem version_equal (code : VersionCode i decl gidx)
    (pointer : mem (.localSlot 4) = .pointer ptr none)
    (outer : Loop.Wiring.Outer ptr)
    (payload : (ptr.field (.adt decl none) 0).load mem = some (.bits actual))
    (constant : mem (.global gidx) = .bits expected)
    (low : actual < 2^32) (high : expected < 2^32)
    (test : Loop.signal i 0 6 mem = some 0) : actual = expected := by
  obtain ⟨raw,hit,quiet,slotTy,ty,kept,shape⟩ := code
  rw [Loop.signal,hit,Option.bind_eq_bind,Option.bind_some,ite_eq_left quiet] at test
  obtain ⟨last,steps,zero⟩ := Option.bind_eq_some_iff.mp test
  obtain ⟨mid,pre,run⟩ := splitSteps (n := raw.body.length - 2) steps
  have live := locals_kept pre kept
  rw [shape] at run
  obtain ⟨out,ok,result⟩ := version_load
    ((live.slot_eq (by decide)).trans pointer)
    ((live.load (a₀ := ptr.field (.adt decl none) 0) outer).trans payload)
    ((live.globals gidx).trans constant) slotTy ty
  cases Option.some.inj (ok.symm.trans run)
  rw [Nat.mod_eq_of_lt low,Nat.mod_eq_of_lt high] at result
  by_contra ne
  rw [bne_iff_ne.mpr ne,Option.some.inj zero] at result
  contradiction

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
