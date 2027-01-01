module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateSites

@[expose] public section
/-! Read the count and closure reference from the Rust operands at the three parent sites. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare resolve)
open HayateRustUllbcMove (takeAll)
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcEffects (base destination follow store_away Path Change effects)
open HayateRustUllbcWriteback (Updates)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace root_eq)
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 44000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Before mutableAt)
open Loop.Wiring (Kept)
open Loop.Wiring.Prelude (Transition Walk)
open Loop.Wiring.Scratch (locals_kept args_kept allowed writable operation write_kept)
open Loop (overwrite)
variable {S : Type} {i j k l d n fuel depth idx : Nat} {lib : Imports S}
    {x y : S} {mem post after mid src dst current taken : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {bb : BasicBlock} {req : Request}
    {keep : List Nat} {code : End} {loans : List Path} {cs : List Change} {inv : Invocation}
    {loc : Root} {ptr : Addr} {r : Datum}
variable {pc : Option Nat} {event : Option Receipt} {written : Heap} {hold : List Nat}
open Parents (apart readPart)
open Loop (Incoming uniqueFrom)
variable {wkr : Nat} {val : Datum} {off len transcript : Nat}
    {tail : List Datum} {pcs : List Nat} {origin : Heap}
variable {srcPC target : Nat}
variable {g : Visitor} {total : Nat}
open HayateRustUllbcEval (tagOrBits)
open Loop renaming Word → RegisterWord
open HayateRustMir (events Tick SiteRef Callee)
open HayateRustFlow (Follows Event)
open HayateRustSimulation (events_append)
open HayateRustCalls (Call)
variable {D α : Type} {mark : D} {labelOf : Passage S → D}
    {ref : SiteRef} {flag : Bool} {a : Call α}
    {pick : Decode α S} {entry : Input α S}
open Parents (localPointer Prepared)
open Loop.Wiring.Prelude (Methods Radix Other)
open HayateRustVerifiers (role)
variable {packet : Datum} {radix : Radix} {other : Other} {v : HayateRustEntry.Entry}
    {pin : Nat}
def Visitor.lengthSlot : Visitor → Nat
  | .rotation => 11
  | _ => 8

def Visitor.countSource : Visitor → Nat
  | .rotation => 362
  | .known => 239
  | .extract => 432

def Visitor.countOp : Visitor → Nat
  | .rotation => 23
  | .known => 8
  | .extract => 6

def Visitor.refSource : Visitor → Nat
  | .rotation => 366
  | .known => 242
  | .extract => 441

def Visitor.refOp : Visitor → Nat
  | .rotation => 40
  | .known => 21
  | .extract => 33

theorem Visitor.count_arg (prep : Prepared g.parent g.place mem mid taken xs)
    (start : mem (.localSlot g.lengthSlot) = .bits total) :
    xs[0]? = some (.bits total) := by
  rw [prep.argument 0 g.countSource (by cases g <;> rfl)]
  congr 1
  apply prep.body.extract (lo := g.countOp) (len := 1) start (by cases g <;> rfl)
  intro m live
  rw [←overwrite live]
  cases g <;> rfl

theorem Visitor.closure_arg (prep : Prepared g.parent g.place mem mid taken xs) :
    xs[3]? = some (localPointer (closureSlot g.callback)) := by
  rw [prep.argument 3 g.refSource (by cases g <;> rfl)]
  congr 1
  exact prep.body.set (idx := g.refOp) (len := 2) (by cases g <;> rfl)
    (by intro m; cases g <;> rfl)

def Visitor.keyCell (pin : Nat) := 2 * (2*(2*pin)+1) + 1

def Visitor.atTranscript (pin : Nat) : Visitor → Nat
  | .rotation => 2*145
  | _ => keyCell pin

def Visitor.extra : Visitor → List Datum
  | .rotation => [allocated (2*68)]
  | _ => []

theorem Visitor.distinct (g : Visitor) (pin : Nat) : g.cell ≠ atTranscript pin g := by
  cases g <;> simp only [cell,callback,closureSlot,atTranscript,keyCell] <;> omega

structure Visitor.ParentData (g : Visitor) (total pin : Nat) (mem : Heap) : Prop where
  gates : mem (.localSlot g.lengthSlot) = .bits total
  stored : g ≠ .rotation → mem (.localSlot 1) = transcriptRef pin

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
