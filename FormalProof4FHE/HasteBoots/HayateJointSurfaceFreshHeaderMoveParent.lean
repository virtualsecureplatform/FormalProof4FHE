module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderMoveBinderEdge

@[expose] public section
/-! Invert a reachable binder frame to recover the parent key verification and its arguments. -/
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

theorem binder_parent (seen : Reach lib pick entry 58 x mem xs ans y a) :
    ∃ m ys x₀ ans₀ y₀ a₀, Reach lib pick entry 19 x₀ m ys ans₀ y₀ a₀ ∧
      Nested lib 19 30 58 (enter 19 m ys) (enter 58 mem xs) := by
  have initial : entry.api.id ≠ 58 := by cases entry.api <;> decide
  generalize eq : (58 : Nat) = k at seen initial
  cases seen with
  | first => contradiction
  | @child fuel depth i k x y mem post xs ans a ps p ref ev parent frame pass path member
      called link event =>
    subst k
    have seen : Occurs ps p.number p := ⟨member,rfl⟩
    have valid := seen.valid path
    obtain ⟨ev',hit,recorded,_⟩ := valid.real frame.top link called
    cases Option.some.inj (hit.symm.trans event)
    have got := valid.called
    rw [hit] at got
    obtain ⟨⟨dest,unwind,term⟩,call⟩ := got.visible
    have coded := coherent frame.top valid.hit term
    obtain ⟨result,_,_,arity⟩ := private_call coded call.prepared (reports coded recorded) link
    have target := (resolved i p.number call.prepared).symm.trans result
    have ok := binder_allowed frame.top valid.hit term target
    change (i == 19 && p.number == 30) = true at ok
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨rfl,num⟩ := ok
    have found := valid.hit
    rw [num] at found
    exact ⟨_,_,_,_,_,_,parent,p.mem,(show Occurs ps 30 p from ⟨member,num⟩).prefix_run path,
      _,_,_,_,_,_,_,found,term,valid.localRun,call.prepared,arity,rfl⟩

def binderRoute : Incoming
  | 29 => some 24
  | 30 => some 29
  | 31 => some 30
  | 32 => some 31
  | 34 => some 32
  | j => inBinder j

def toTuple : List Nat := [0,2,4,5,8,12,14,15,17,21,24,29,30,31,32]

def binderKeep : List Nat := [3,4,5,6,7]

theorem binder_kept : Loop.Wiring.Prelude.certified 58 binderRoute = true ∧
    toTuple.all (Loop.Wiring.Prelude.clear binderKeep 58) = true := by
  decide +kernel

theorem binder_held (std : PreludeMethods lib radix other)
    (prior : Before lib 58 34 origin mem) : Loop.Wiring.Kept binderKeep origin mem :=
  (prior.walk (pcs := toTuple) binder_kept.1 (by decide) rfl).kept std.safe binder_kept.2

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
