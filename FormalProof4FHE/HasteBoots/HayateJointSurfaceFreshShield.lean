module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKeySend

@[expose] public section
/-! Separate public input storage from a mutable transcript borrowed across two frame entries. -/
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
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open Loop.Wiring.Prelude (keyConfig switchingConfig)
variable {src dst ty off : Nat} {place : Place}
variable {solo : Bool}
open HayateRustUllbcHeap (Root)
open HayateRustUllbcEffects (Change)
open HayateRustUllbcEffects (base destination follow store_away Path)
open HayateRustUllbcWriteback (Updates)
variable {key : Bool} {cs : List Change} {c : Change} {loans : List Path}
    {loc : Root} {more : List Nat}
/-- Passing a parent local through the switching handoff maps index d to 4*d+1.
A pre-existing allocation instead reaches 4*d+3. -/
def shield (key : Bool) (keep : List Nat) : Root → Bool
  | .localSlot d => keep.contains d
  | .allocation d => !(key && d % 4 == 1)
  | .global _ => true

def Shielded (key : Bool) (keep : List Nat) (mem after : Heap) :=
  ∀ r, shield key keep r = true → after r = mem r

def SecureRef (key : Bool) (p : Addr) :=
  ∀ loc, base p = some loc → shield key [] loc = true

theorem Shielded.refl (key : Bool) (keep : List Nat) (mem : Heap) :
    Shielded key keep mem mem := fun _ _ => rfl

theorem Shielded.trans (h : Shielded key keep mem middle) (t : Shielded key keep middle after) :
    Shielded key keep mem after := fun r e => (t r e).trans (h r e)

theorem Shielded.slot (h : Shielded key keep mem after) (live : d ∈ keep) :
    after (.localSlot d) = mem (.localSlot d) := h _ (by simp [shield,live])

theorem Shielded.thin (h : Shielded key keep mem after)
    (sub : ∀ d ∈ more, d ∈ keep) : Shielded key more mem after := by
  intro r live
  apply h
  cases r with
  | localSlot d => simp only [shield,List.contains_eq_mem,decide_eq_true_eq] at live ⊢; exact sub d live
  | _ => exact live

theorem shielded_of_kept (h : Loop.Wiring.Kept keep mem after) : Shielded key keep mem after := by
  intro r live
  cases r with
  | localSlot d => exact h.slot_eq (by simpa [shield] using live)
  | global d => exact h.globals d
  | allocation d => exact h.allocations d

theorem Shielded.load (h : Shielded key keep mem after) (valid : SecureRef key ptr) :
    ptr.load after = ptr.load mem := by
  induction ptr with
  | root r =>
    have same := h.thin (more := []) (by simp) r (valid r rfl)
    rw [Addr.load,Addr.load,same]
  | staticText => rfl
  | field _ _ _ ih | element _ _ ih | metadata _ ih | slice _ _ ih =>
    rw [Addr.load,Addr.load,ih valid]

theorem Shielded.kept (h : Shielded false keep mem after) : Loop.Wiring.Kept keep mem after :=
  ⟨fun _ => h _ rfl,fun _ => h _ rfl,List.map_inj_left.mpr (fun _ x => h.slot x)⟩

theorem SecureRef.outer (valid : SecureRef key ptr) : Loop.Wiring.Outer ptr := by
  intro d eq
  have bad := valid _ eq
  contradiction

theorem secure_input (d : Nat) : shield true [] (.allocation (2*(2*d+1)+1)) = true := by
  have t : (2*(2*d+1)+1) % 4 = 3 := by omega
  simp [shield,t]

theorem transcript_cell (d : Nat) :
    shield true keep (.allocation (2*(2*d)+1)) = false := by
  have t : (2*(2*d)+1) % 4 = 1 := by omega
  simp [shield,t]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
