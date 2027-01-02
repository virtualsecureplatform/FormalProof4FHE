module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderMoveLoans

@[expose] public section
/-! Follow the complete coefficient slice through the input binder to the direct header. -/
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

theorem binder_pass (view : WholeLoan 47 mem rs₀)
    (sent : Sends 19 30 58 mem after) (fixed : rs₀.map (value push) = rs₀) :
    WholeLoan 7 after rs₀ := by
  obtain ⟨mid,taken,vs,ops,kept,rfl,args⟩ := sent.unpack (keep := []) rfl
  refine view.pass ⟨_,_,kept,rfl⟩ ?_ fixed
  obtain ⟨p,_,loan,_⟩ := view
  have copied : mid (.localSlot 46) = .pointer p (some rs₀.length) :=
    ops.slice (lo := 0) (a := 32134) (b := 7055) (c := 533) (e := 32133) loan rfl rfl
  rw [show (7 : Nat) = 6+1 from rfl,args 6 46 rfl,copied,loan]

theorem binder_final (view : WholeLoan 7 mem rs₀) (at₀ : ToHeader .single mem bucket)
    (saved : Loop.Wiring.Kept keep mem taken) : HeaderValue bucket taken 65 (.vector rs₀) := by
  refine view.read ?_ saved
  obtain ⟨p,_,loan,_⟩ := view
  rw [loan]
  refine at₀.extract (lo := 32) (len := 1) loan rfl ?_
  intro m live
  rw [←overwrite live]
  rfl

theorem KeyOrigin.single_header (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other)
    (values : HeaderPacket entry.api packet fields₀)
    (direct : entry.api = .direct16) (one : k = 1)
    (reached : ReachedTuple lib pick entry .single mem bucket taken) :
    PacketFields bucket taken fields₀ .single := by
  obtain ⟨_,_,_,_,_,_,reach,before,at₀,saved⟩ := reached
  obtain ⟨_,_,_,_,_,_,parent,_,prior,sent⟩ := binder_parent reach
  obtain ⟨_,past,last⟩ := step_back (j := 28) prior (Bool.and_eq_true_iff.mp to_binder.1).1
    (by decide) (by decide) rfl
  obtain ⟨frame,proof⟩ := init.frame (solo := true) parent (fun _ => one)
  have packet₀ := (init.storage.binder_setup frame proof past).2
  rw [direct] at packet₀ values
  have loan := values.binder_take std last.transition packet₀
  have next := binder_pass loan sent (by simp only [List.map_map,Function.comp_def,root_fixed])
  exact binder_final (next.kept (binder_held std before) (by decide)) at₀ saved

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
