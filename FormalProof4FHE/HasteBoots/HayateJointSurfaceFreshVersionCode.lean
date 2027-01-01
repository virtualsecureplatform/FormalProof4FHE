module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVersionStep

@[expose] public section
/-! Identify the submitted field and the static constant in each version comparison. -/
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

def versionField (slotTy ty decl : Nat) : Place :=
  .field (.deref (.slot 4 slotTy) ty) (.adt decl none) 0 3061

def compareVersion (slotTy ty decl gidx : Nat) : List HayateRustUllbc.Step :=
  [.assign (.slot 7 3061) (.use (.copy (versionField slotTy ty decl)) true),
   .assign (.slot 6 1848) (.binary .ne (.move (.slot 7 3061)) (.copy (.global gidx 3061)))]

def versionIndex : Surface → Nat
  | .direct16 | .batch16 => 7
  | .nand17 | .wired17 => 41

def VersionCode (i decl gidx : Nat) :=
  ∃ raw : BasicBlock, source i 0 = some raw ∧ quiet raw.exit = true ∧
    ∃ ptrTy dataTy, let n := raw.body.length - 2
    (raw.body.take n).all (operation [4]) = true ∧
      raw.body.drop n = compareVersion ptrTy dataTy decl gidx

theorem version_code (s : Surface) :
    VersionCode (role true s.kind) (Parents.tagFor s) (versionIndex s) := by
  cases s
  · exact ⟨_,rfl,rfl,6548,1557,rfl,rfl⟩
  · exact ⟨_,rfl,rfl,10787,2520,rfl,rfl⟩
  all_goals exact ⟨_,rfl,rfl,23566,2582,rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
