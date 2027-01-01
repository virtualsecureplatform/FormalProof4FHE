module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDirectRadix

@[expose] public section
/-! Trace the direct rotation configuration and digit count back to the public setup. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Sends Before)
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
variable {α S : Type} {i j k n d fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post after taken middle : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {lift : Bool}
    {keep : List Nat} {ptr : Addr} {raw : Datum} {cells : PortCells}
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcRelocate (map_eq)
variable {ys : List Datum} {req : Request}
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (observedSlot Transition)
open Parents (apart reborrow)
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum} {f : PureFn}
variable {bs : BorrowSite} {s : ScheduleSite} {fn : Nat} {rows : List Datum}
open Loop.Wiring.Prelude (ReadOnly clear)
variable {q : Passage S} {m₇ : Heap}
variable {e : Receipt} {z : Heap} {rs : ScheduleRefs}
open HayateRustVerifiers (role)
variable {b : Bool} {v : Entry} {r : Passage S}
variable {idx : Nat} {w : Heap}
open Parents (Nested ambient outer_push Foreign Existing walk_kept retain)
open Loop.Wiring.Prelude (Walk Other)
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {origin : Heap} {api : Surface} {ℓ : Nat} {num : Option Nat}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open HayateRustUllbcStore (replace root_eq)
variable {src dst tmp off ty ty' : Nat} {place : Place}
open Loop.Wiring.Prelude (Radix GateSlice)
open Loop (indexAt countWith)
open Parents (Main rotation switching Front)
variable {solo : Bool} {packet : Datum} {radix : Radix} {other : Other}
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Prelude (mainConfig rotationConfig rotPath prePath rotPrior prePrior
  rotPath_ok prePath_ok rotEntryPCs preEntryPCs rotCfgPCs preCfgPCs rotEntry_ok preEntry_ok
  rotCfg_ok preCfg_ok)
open Loop.Wiring.Prelude (okValue decomp)
open Loop.Wiring (Wired)
variable {u : Nat}
def directRadixPrior : Incoming
  | 36 => some 33
  | 38 => some 36
  | 39 => some 38
  | 40 => some 39
  | 42 => some 40
  | 45 => some 42
  | 47 => some 45
  | 49 => some 47
  | 50 => some 49
  | _ => none

def directDigitPCs := [36,38,39,40,42,45,47,49,50]

set_option maxHeartbeats 46000000 in
theorem direct_digit_path : uniqueFrom 5 directRadixPrior = true ∧
    directDigitPCs.all (Loop.Wiring.Prelude.clear [38] 5) = true := by decide +kernel

theorem direct_digits_ready (std : PreludeMethods lib radix other)
    (path : Walk lib 5 directDigitPCs mem after) (out : Loop.Wiring.Outer ptr)
    (slot : mem (.localSlot 38) = .pointer ptr none) (load : ptr.load mem = some mainConfig) :
    after (.localSlot 49) = .bits 8 := by
  rw [directDigitPCs] at path
  obtain ⟨_,beginning,part⟩ := path.uncons
  obtain ⟨n,u,config⟩ := directDecomposition beginning std out slot load
  obtain ⟨_,pass,part⟩ := part.uncons
  obtain ⟨_,test,part⟩ := part.uncons
  have branch := test.retained std.safe (directControl pass config) rfl
  obtain ⟨_,extract,part⟩ := part.uncons
  obtain ⟨_,call,part⟩ := part.uncons
  have num := directDigits call std (directMove extract branch)
  obtain ⟨_,map,part⟩ := part.uncons
  obtain ⟨_,pass,part⟩ := part.uncons
  obtain ⟨_,test,last⟩ := part.uncons
  have tag := test.retained std.safe (directBranch pass (directMapped map num)) rfl
  exact directRead last.single tag

theorem direct_begin (start : Main packet api origin) (std : PreludeMethods lib radix other)
    (host : Parents.Host lib) (safe : Storage lib) (one : k = 1)
    (prior : Before lib 5 50 origin mem) (tr : Transition lib 5 50 mem after) :
    RotationReady .direct16 k origin after := by
  obtain ⟨a,ptr,cfg⟩ := start.setup
  obtain ⟨m,hit,part⟩ := prior.segment (srcPC := 33) (pcs := 33 :: directDigitPCs.dropLast)
    direct_digit_path.1 (by decide) rfl
  have early := rotation_saved (v := .direct16) safe host hit rfl
  obtain ⟨mid,first,rest⟩ := part.uncons
  have arg := early.setup.trans ptr
  have ready : mid (.localSlot 38) = .pointer (rotationConfig a) none := by
    apply first.initial (n := 5) std.safe rfl
    rw [←overwrite arg]
    rfl
  have stable := first.kept (keep := []) std.safe rfl
  have load := (stable.load (a₀ := rotationConfig a) cfg.outside).trans
    (early.load cfg.outside cfg.main)
  have walk : Walk lib 5 directDigitPCs mid after := rest.append (rest := [50]) (.cons tr (.nil _))
  exact ⟨⟨rotationConfig a,((walk.kept std.safe direct_digit_path.2).slot_eq
    List.mem_cons_self).trans ready,cfg.outside,cfg.main⟩,
    direct_digits_ready (ptr := rotationConfig a) std walk cfg.outside ready load,fun _ => one,fun h => (h rfl).elim⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
