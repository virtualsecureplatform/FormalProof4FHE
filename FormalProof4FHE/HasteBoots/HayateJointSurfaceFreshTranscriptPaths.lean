module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTranscriptLoan

@[expose] public section
/-! Certify predecessor chains between creation and use of mutable references. -/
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
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcExit (leave drop)
open Loop.Wiring.Scratch (direct allowed writable operation write_kept take_kept unchanged)
open Parents (AtExit Issued Prepared mutableAt)
variable {inv : Invocation} {exit : End} {bb : BasicBlock} {event : Option Receipt}
variable {pc : Option Nat}
open Loop.Wiring.Prelude (Walk)
open Loop (indexAt countWith)
open Parents (segment localPointer)
variable {pcs : List Nat} {back : Incoming} {origin : Heap}
open Parents (readPart)
variable {id tag slot : Nat}
def transcriptPrior : Nat → Incoming
  | 5 => fun
    | 141 => some 139
    | 143 => some 141
    | 145 => some 143
    | 164 => some 160
    | 168 => some 164
    | 179 => some 175
    | 182 => some 179
    | 185 => some 182
    | 187 => some 185
    | 191 => some 187
    | 194 => some 191
    | 196 => some 194
    | 198 => some 196
    | 212 => some 209
    | 214 => some 212
    | 263 => some 261
    | 266 => some 263
    | 297 => some 292
    | 290 => some 286
    | _ => none
  | 19 => fun
    | 26 => some 23
    | 28 => some 26
    | 30 => some 28
    | 148 => some 146
    | 150 => some 148
    | 151 => some 150
    | 153 => some 151
    | 175 => some 172
    | _ => none
  | 20 => fun
    | 251 => some 247
    | _ => none
  | _ => fun _ => none

set_option maxHeartbeats 120000000 in
theorem transcript_unique (i : Nat) (used : scopedFrame i = true) :
    uniqueFrom i (transcriptPrior i) = true := by
  simp [scopedFrame] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def borrowSegment (i j src : Nat) (pcs keep : List Nat) :=
  reservedIn i keep && decide (i < count) &&
    Parents.segment (transcriptPrior i) (src :: pcs).reverse j src &&
    plainExit keep i src && pcs.all (plainBlock keep i) &&
    (source i j).any (fun b => b.body.all (operation keep))

theorem certified_segment (ok : borrowSegment i j src pcs keep = true) :
    between i j src pcs keep (transcriptPrior i) = true := by
  simp only [borrowSegment,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨r,top⟩,seq⟩,stable⟩,rest⟩,ops⟩ := ok
  simp only [between,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨r,transcript_unique _ (Bool.and_eq_true_iff.mp r).1⟩,top⟩,seq⟩,stable⟩,rest⟩,ops⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
