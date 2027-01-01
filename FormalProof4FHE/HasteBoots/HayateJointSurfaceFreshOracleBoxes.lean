module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshOracleLoans

@[expose] public section
/-! Prove a local slot survives allocation and an indirect write through a box handle. -/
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
open Parents (mainAddress switchAddress atCell Pass)
open NativeRootMessage (Digest)
variable {bank : Bool → List Digest} {ds : List Digest} {front : Bool}
open Parents (localPointer transfer Slicing)
variable {pre : Bool} {m₀ : Heap}
variable {pcs : List Nat} {id : Nat}
open HayateRustUllbcRelocate (pop pop_push addr_inverse value_inverse)
variable {param : Addr} {out : Datum} {r₀ : RosterMethods}
open HayateRustUllbc (Invocation)
open HayateRustUllbcCall (resolve)
open HayateRustUllbcExit (leave)
open HayateRustUllbcEval (tagOrBits)
variable {inv : Invocation} {child : Child S} {current written : Heap}
    {input : Datum} {op : ResultOp} {fromTag toTag : Nat}
open Parents (later preserves protectedDest localPointer readPart mutableAt)
open HayateRustUllbcEffects (Path follow)
open Loop.Wiring.Scratch (operation)
variable {back : Incoming} {target : Nat}
open Parents (BoxReply Boxes new_cell placeAt)
open HayateRustUllbcEffects (store_away)
open Loop.Wiring
open HayateRustUllbcStore (away)
variable {outerTy ptrTy decl slot : Nat}
theorem box_slot (tr : Transition lib i j mem after)
    (site : Loop.producer i j = some (d,decl))
    (locals : keeps [slot] i j = true) (diff : slot ≠ d)
    (built : ∀ x mem req ans y, req.func = .direct decl →
      lib.foreign i j x mem req = some (ans,y) → BoxReply outerTy ptrTy ans) :
    after (.localSlot slot) = mem (.localSlot slot) := by
  obtain ⟨p,_,_,valid,rfl,rfl,rfl⟩ := tr
  obtain ⟨r,event,name,run,assigned,_⟩ := Loop.produced site valid rfl
  obtain ⟨ℓ,v,_,_,changes,_⟩ := built _ _ _ _ _ name run
  obtain ⟨_,ready⟩ := prepared_at valid rfl event
  have saved := ready.saved _ locals
  have seen := valid.called
  rw [event] at seen
  obtain ⟨_,call⟩ := seen.visible
  have effect := call.changed
  rw [changes] at effect
  rw [assigned,(new_cell effect).2,away (by simp [diff]),away (by simp)]
  exact saved.slot_eq List.mem_cons_self

def boxSlotSteps (slot j idx src d : Nat) :=
  (source 7 j).any fun b =>
    (b.body.take idx).all (operation [slot,src]) &&
    ((b.body.drop idx).take 1).all (operation [slot]) &&
    match (b.body.drop idx).drop 1 with
    | .assign _ rhs :: tail => Loop.Wiring.Scratch.inputs [slot,d] rhs && tail.all (operation [slot])
    | _ => false

theorem box_write_slot (safe : Foreign lib) (tr : Transition lib 7 j mem after)
    (pointer : mem (.localSlot src) = raw)
    (check : boxSlotSteps slot j idx src d = true) (endCall : Parents.later [slot] 7 j = true)
    (cast : ∀ m : Heap, m (.localSlot src) = raw →
      readPart 7 j idx 1 d m = some (.pointer (atCell ℓ) none))
    (site : ∀ m : Heap, m (.localSlot d) = .pointer (atCell ℓ) none →
      placeAt j idx m = some (.allocation ℓ)) : after (.localSlot slot) = mem (.localSlot slot) := by
  obtain ⟨mid,⟨b,found,steps⟩,tail⟩ := Parents.transfer tr safe endCall
  simp only [boxSlotSteps,found,Option.any_some,Bool.and_eq_true] at check
  obtain ⟨beginCast,init,rest⟩ := Scratch.splitSteps (n := idx) steps
  obtain ⟨endCast,selected,more⟩ := Scratch.splitSteps (n := 1) rest
  obtain ⟨⟨start,body⟩,check⟩ := check
  have kept := Scratch.locals_kept init start
  have prior := (kept.thin (other := [slot]) (by simp)).trans (Scratch.locals_kept selected body)
  specialize cast beginCast ((kept.slot_eq (by simp)).trans pointer)
  simp only [readPart,found,Option.bind_eq_bind,Option.bind_some,selected,pure,
    Option.some.injEq] at cast
  split at check <;> try contradiction
  rename_i dst rhs rest eq
  rw [eq] at more
  obtain ⟨afterWrite,assign,last⟩ := local_steps more
  rw [MachineCode.step] at assign
  obtain ⟨⟨val,m⟩,eval,wrote⟩ := Option.bind_eq_some_iff.mp assign
  obtain ⟨inputs,skip⟩ := Bool.and_eq_true_iff.mp check
  have hold := Scratch.eval_kept eval inputs
  specialize site m ((hold.slot_eq (by simp)).trans cast)
  dsimp only at wrote
  rw [HayateRustUllbcStore.write] at wrote
  obtain ⟨loc,atLoc,stored⟩ := Option.bind_eq_some_iff.mp wrote
  simp only [placeAt,prefixed.id,found,Option.bind_eq_bind,Option.bind_some,eq,atLoc] at site
  have post := (Scratch.locals_kept last skip).trans tail
  rw [post.slot_eq List.mem_cons_self,store_away stored (.inl (by rw [site];simp))]
  exact (hold.slot_eq List.mem_cons_self).trans (prior.slot_eq List.mem_cons_self)

def clearBoxes (slot : Nat) : Prop :=
  keeps [slot] 7 454 = true ∧ slot ≠ 523 ∧
  boxSlotSteps slot 475 2 523 879 = true ∧ Parents.later [slot] 7 475 = true ∧
  keeps [slot] 7 498 = true ∧ slot ≠ 533 ∧
  boxSlotSteps slot 507 3 533 880 = true ∧ Parents.later [slot] 7 507 = true

set_option maxHeartbeats 19000000 in
theorem boxes_keep (ok : clearBoxes slot) (boxes : Boxes lib) (safe : Foreign lib)
    (pc : j ∈ Parents.boxSites) (prior : Before lib 7 j origin mem)
    (tr : Transition lib 7 j mem after) : after (.localSlot slot) = mem (.localSlot slot) := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := ok
  simp [Parents.boxSites] at pc
  rcases pc with rfl | rfl | rfl | rfl
  · exact box_slot (d := 523) tr rfl a b boxes.first
  · obtain ⟨_,_,walk⟩ := prior.segment (srcPC := 454) (pcs := [454,462,468])
      Parents.nand_closed.2 (by decide) rfl
    obtain ⟨_,first,rest⟩ := walk.uncons
    have active := (Parents.first_box boxes (Existing.refl _) first).2
    have saved := walk_kept (keep := [523]) rest safe (by decide +kernel)
    obtain ⟨ℓ,_,_,_,live⟩ := active.kept saved
    apply box_write_slot (idx := 2) (d := 879) (ℓ := ℓ) safe tr live c d
    · intro m h
      rw [←overwrite h]
      rfl
    intro m h
    rw [←overwrite h]
    rfl
  · exact box_slot (d := 533) tr rfl e f boxes.second
  obtain ⟨_,_,walk⟩ := prior.segment (srcPC := 498) (pcs := [498])
    Parents.nand_closed.2 (by decide) rfl
  obtain ⟨ℓ,_,_,_,live⟩ := (Parents.second_box boxes (Existing.refl _) walk.single).2
  apply box_write_slot (idx := 3) (d := 880) (ℓ := ℓ) safe tr live g h
  · intro m h
    rw [←overwrite h]
    rfl
  intro m h
  rw [←overwrite h]
  rfl

theorem boxes_keep_columns (boxes : Boxes lib) (safe : Foreign lib)
    (pc : j ∈ Parents.boxSites) (prior : Before lib 7 j origin mem)
    (tr : Transition lib 7 j mem after) : after (.localSlot 191) = mem (.localSlot 191) :=
  boxes_keep (by unfold clearBoxes;decide +kernel) boxes safe pc prior tr

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
