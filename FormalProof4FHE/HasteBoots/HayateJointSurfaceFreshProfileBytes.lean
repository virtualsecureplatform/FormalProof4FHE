module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshProfileBorrows

@[expose] public section
/-! Validate the representation and compare exactly 64 bytes at each identifier check. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n k l dst fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S} {s : Surface}
    {x y : S} {mem post first after : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {v : Entry}
open Parents (Before)
open Loop (Incoming uniqueFrom)
open Loop.Wiring.Prelude (Transition)
variable {back : Incoming}
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcExit (readBits)
open HayateRustUllbcHeap renaming Address → Addr
open Loop.Wiring.Prelude (Walk)
open Parents (batchPrior walk_kept Foreign)
open Loop.Wiring (Kept Outer)
variable {slot ty yes : Nat}
open Parents (Front atCell Seed)
open HayateRustUllbcRelocate (value push)
variable {packet ident : Datum} {idx : Nat}
open Loop.Wiring (Wired)
open HayateRustUllbcCall (Request)
variable {ptr : Addr} {req : Request}
open Cells (Services Choice)
open Erasure (State Base instrument)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open Loop.Wiring.Prelude (Radix Other)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {svc : Services α T}
    {radix : Radix} {other : Other} {start stop : State α T}

def idBytes (d : Datum) : Option (List Nat) := do
  let .data 3 none [.array ds] := d | none
  let bytes ← ds.mapM Datum.bits?
  if bytes.length == 64 && bytes.all (fun b => b < 256) then some bytes else none

theorem bits_of_decode {ds : List Datum} {bs : List Nat}
    (good : ds.mapM Datum.bits? = some bs) : ds = bs.map Datum.bits := by
  induction ds generalizing bs with
  | nil => cases good; rfl
  | cons d ds ih =>
    rw [List.mapM_cons] at good
    obtain ⟨b,bit,rest⟩ := Option.bind_eq_some_iff.mp good
    obtain ⟨ys,decode,ret⟩ := Option.bind_eq_some_iff.mp rest
    cases ret
    have val : d = .bits b := by
      cases d <;> first | contradiction | exact congrArg Datum.bits (Option.some.inj bit)
    rw [val,ih decode,List.map_cons]

theorem bytes_of_decode {bs : List Nat} (ok : idBytes ident = some bs) :
    ident = .data 3 none [.array (bs.map Datum.bits)] := by
  unfold idBytes at ok
  split at ok
  · obtain ⟨xs,decode,ret⟩ := Option.bind_eq_some_iff.mp ok
    split at ret
    · cases ret
      rw [bits_of_decode decode]
    contradiction
  contradiction

def idDifferent (mem : Heap) : List Datum → Option Bool
  | [.pointer left none,.pointer right none] => do
    let a ← idBytes (← left.load mem)
    let b ← idBytes (← right.load mem)
    return a != b
  | _ => none

theorem compare_id_false (res : idDifferent mem (compared ptr) = some false)
    (read : ptr.load mem = some ident) : mem (.localSlot 15) = ident := by
  simp only [idDifferent,compared,read,Option.bind_eq_bind,Option.bind_some] at res
  obtain ⟨d,loaded,h⟩ := Option.bind_eq_some_iff.mp res
  obtain ⟨bs,first,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨cs,second,ret⟩ := Option.bind_eq_some_iff.mp h
  have eq := bne_eq_false_iff_eq.mp (Option.some.inj ret)
  subst cs
  have val : mem (.localSlot 15) = d := by
    change (mem (.localSlot 15)).present = some d at loaded
    cases slot : mem (.localSlot 15) <;> rw [slot] at loaded <;>
      first | contradiction | exact Option.some.inj loaded
  rw [val,bytes_of_decode first,bytes_of_decode second]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
