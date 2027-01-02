module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateOutputSplit

@[expose] public section
/-! A successful direct borrow keeps its output mask in the original owned statement. -/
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
open HayateRustUllbc renaming Operand → RustOperand, Step → RustStep
open HayateRustUllbcBranchReads (present)
open Parents (localPointer)
open HayateRustCalls (Call)
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
variable {α : Type} {ops : List RustOperand} {rs : List Root} {reg : Nat} {site₀ : HeaderSite}
    {bucket : Heap} {pick : Decode α S} {entry : Input α S} {a : Call α}
    {packet : Datum} {api : Surface} {b : Bool} {fields₀ : HeaderData}
open Parents (Main Front)
open HayateRustUllbcEffects (base)
open Loop.Wiring (Outer)
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open WhirProofBytes (Index Vec)
variable {radix : Radix} {other : Other} {data : Bool → Vec (Vec Index)} {ℓ : Nat}
    {h : HeaderSite} {v : Entry} {rs₀ : List Datum} {tgt : Datum}
open Parents (Nested Sends ambient)
open HayateRustUllbcRelocate (map_eq)
open HayateRustMir (SiteRef)
open HayateRustSource (sourceBody count)
open Erasure (State)
variable {T : Type} {machine : Imports (State α T)} {point : Decode α (State α T)}
    {input : Input α (State α T)}
open Loop.Wiring.Prelude (okValue)
open HayateRustUllbcEval (tagOrBits)
open NativeRootMessage (Digest)
variable {m₁ m₂ m₃ m₄ m₅ : Heap} {err : Datum} {vals : List Datum}
open Loop.Wiring (Wired)
open Loop.Wiring.Scratch (plainStep resultMem)
open Loop (quiet_frame producer)
open HayateRustUllbcStore (away)
open Loop.StdLib (iterator)
variable {addr p₀ : Addr} {start stop : S} {ps₀ : List (Passage S)}
    {fn : Nat} {w : Datum} {ts : List Digest} {c : Digest}
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterAddr
variable {f : PureFn}
open Parents (outer_push Existing Foreign walk_kept retain)
variable {solo pre : Bool} {m₀ : Heap} {startPC : Nat} {cells rows : List Datum}
    {p₁ p₂ p₃ : Addr} {ad : StatementAdapters}
open HayateRustSchedule (branch)
open HayateLocations (Version)
open HayateStatementWords (Gate)
open WhirMultiProof (Raw)
variable {ver : Version} {gs : List (Gate ver)} {a₁ a₂ b₁ b₂ : Datum}
    {os bs : List Datum} {key₀ : HeaderData}
def statementSlot : Addr := .root (.localSlot 82)

def DirectAt (m : Heap) (g : HeaderData) :=
  ∃ la lb ra rb oa ob,
    g.masks.headD .vacant = .vector oa ∧ g.bodies.headD .vacant = linkCell ob ∧
    m (.localSlot 82) = .data 129 none [.vector la,lb,.vector ra,rb,.vector oa,linkCell ob] ∧
    m (.localSlot 85) = .data 4 none [gateBorrow statementSlot 0 la,lb,
      gateBorrow statementSlot 2 ra,rb,gateBorrow statementSlot 4 oa,linkCell ob]

theorem DirectAt.through (saved : DirectAt mem fields₀) (held : SavedSlots [82,85] mem after) :
    DirectAt after fields₀ := by
  obtain ⟨la,lb,ra,rb,oa,ob,masks,bodies,orig,ref⟩ := saved
  exact ⟨la,lb,ra,rb,oa,ob,masks,bodies,(held.slot_eq (by decide)).trans orig,
    (held.slot_eq (by decide)).trans ref⟩

theorem ReadyGates.direct_borrow (ready : ReadyGates .direct16 origin fields₀.statements)
    (data : ProjectedRows .direct16 fields₀)
    (safe : Storage lib) (host : Foreign lib) (service : GatherMethods lib) (split : Splitting lib)
    (seen : Before lib 5 76 origin mem) (tr : Transition lib 5 76 mem after) :
    DirectAt after fields₀ := by
  have owned := ready.direct_output safe host service seen
  obtain ⟨m,ev,obs⟩ := pure_step (d := 85) (fn := 89) tr split.direct rfl
  have arg : m (.localSlot 86) = localPointer 82 := obs.ops.set
    (idx := 4) (len := 1) rfl (fun _ => rfl)
  have passed := (obs.moved 0 86 rfl).trans (congrArg some arg)
  have intact := ((obs.saved [82] rfl).slot_eq List.mem_cons_self).trans owned
  have still := ((obs.kept (keep := [82]) rfl (by decide)).slot_eq List.mem_cons_self).trans owned
  have ans₀ := obs.answer
  rw [borrowStatement,passed] at ans₀
  simp only [Option.bind_eq_bind,Option.bind_some,localPointer,Addr.load,intact] at ans₀
  obtain ⟨gs,gates,masks,bodies⟩ := data
  rw [gates] at ans₀ still
  cases gs with
  | nil => contradiction
  | cons g gs =>
    unfold DirectAt
    rw [masks,bodies]
    exact ⟨_,_,_,_,_,g.2.2,rfl,rfl,still,obs.stored.trans (Option.some.inj ans₀.symm)⟩

theorem ReadyGates.direct_cipher (ready : ReadyGates .direct16 origin fields₀.statements)
    (data : ProjectedRows .direct16 fields₀)
    (safe : Storage lib) (host : Foreign lib) (service : GatherMethods lib) (split : Splitting lib)
    (seen : Before lib 5 286 origin mem) :
    DirectAt mem fields₀ := by
  apply frame_interval (P := fun m => DirectAt m fields₀) seen directOutput_checked.1
    (by decide) rfl
  · exact fun _ _ prior tr => ready.direct_borrow data safe host service split prior tr
  intro j _ _ member prior tr held
  have checked := List.all_eq_true.mp directOutput_checked.2 j member
  exact held.through (safe.guarded_step rfl tr checked
    (fun h => direct_loans safe prior h (by decide))).kept

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
