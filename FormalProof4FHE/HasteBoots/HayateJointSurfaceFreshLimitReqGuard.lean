module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitReqStart

@[expose] public section
/-! Entering the binding body proves a strict unsigned index bound. -/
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

open HayateRustMir (events)
open HayateRustSimulation (events_append)
open HayateRustUllbcHeap (Root)
open Loop (outgoing outgoing_step)
open Erasure (State)
variable {T : Type} {l limit remaining : Nat} {D : Type} {mark : D} {pc : Option Nat}
    {ps₀ : List (Passage S)} {rule : Nat → Heap → Nat → Prop}
    {origin : Heap} {machine : Imports (State α T)} {point : Decode α (State α T)}
    {input : Input α (State α T)}
variable {start stop : State α T} {path : List (Passage (State α T))}
    {dst src : Nat}
variable {g : DigestLoop} {part part' : LoopPart}
variable {v₀ : LoopBound} {s₀ : Nat}
open Parents (mutableAt)
open Loop.Wiring.Scratch (plainStep resultMem)
open Loop.Wiring (Wired)
open Loop (quiet_frame producer)
open HayateRustUllbcEffects (Change effects)
open HayateRustUllbcStore (away replace root_eq)
variable {r : Nat} {cs : List Change} {w : Datum}

open Loop.Wiring.Prelude (Walk)
open Parents (readPart)
variable {ℓ tx size : Nat}
open HayateRustUllbcEffects (base)
variable {f : PureFn}

theorem issue_less (edge : OnEdge lib 86 3 4 mem after)
    (index : Loop.Word mem 9 j) (length : Loop.Word mem 10 size) : j < size := by
  obtain ⟨⟨p,_,_,valid,here,next,rfl,rfl⟩⟩ := edge
  have computed : readPart 86 3 0 2 8 p.mem = some (.bits (Visitor.ltWord j size)) := by
    rw [←index.store,←length.store]
    rfl
  have block : (source 86 3).any (fun b => b.body.length == 2 && quiet b.exit) =
      true := by decide +kernel
  rw [←here,valid.hit,Option.any_some,Bool.and_eq_true,beq_iff_eq] at block
  have whole : p.raw.body.take 2 = p.raw.body := List.take_of_length_le (Nat.le_of_eq block.1)
  simp only [readPart,←here,valid.hit,Option.bind_eq_bind,Option.bind_some,List.drop_zero,
    whole,valid.localRun,pure,Option.some.injEq] at computed
  have live := (congrFun (quiet_frame valid.called block.2) (.localSlot 8)).trans computed
  simp only [Visitor.ltWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt index.2,
    Nat.mod_eq_of_lt length.2] at live
  by_contra no
  rw [decide_eq_false no] at live
  have exit : p.next = some 5 := by
    apply next_block valid here
    rw [←overwrite live]
    rfl
  rw [next] at exit
  contradiction

theorem RequestMethods.accept (methods₀ : RequestMethods lib)
    (edge : OnEdge lib 86 3 4 mem after) (live : issueTest tx ℓ size mem r) :
    ∃ s, r = s+1 ∧ issueBody tx ℓ size after s := by
  obtain ⟨j,index,le,budget,word,n⟩ := live
  have sizeOK : size < 2^64 := lt_of_le_of_lt index.small (by decide)
  have less := issue_less edge ⟨word,le.trans_lt sizeOK⟩ ⟨n,sizeOK⟩
  have saved := shield_transition edge.transition (methods₀.localSlots 3 rfl)
    methods₀.clean (no_loans (by decide +kernel)) (by decide +kernel)
  have lim := index.small
  exact ⟨r-1,by omega,j,index.held (row_kept saved.kept),less,by omega⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
