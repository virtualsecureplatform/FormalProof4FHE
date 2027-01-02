module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderMoveParent

@[expose] public section
/-! Prove that borrowing a whole vector then entering a child preserves its contents. -/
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

def WholeLoan (d : Nat) (mem : Heap) (rows : List Datum) :=
  ∃ ptr : Addr, Loop.Wiring.Outer ptr ∧ mem (.localSlot d) = .pointer ptr (some rows.length) ∧
    ptr.load mem = some (.vector rows)

theorem whole_deref (loaded : ptr.load mem = some (.vector rs₀)) :
    derefHeader mem (.pointer ptr (some rs₀.length)) = some (.vector rs₀) := by
  apply deref_slice
  simp only [borrowSlice,Addr.load,loaded,Option.bind_eq_bind,Option.bind_some,
    Datum.elements,le_refl,ite_true,List.take_length]

theorem WholeLoan.read (view : WholeLoan d mem rs₀) (moved : bucket (.localSlot idx) =
      mem (.localSlot d)) (same : Loop.Wiring.Kept keep mem taken) :
    HeaderValue bucket taken idx (.vector rs₀) := by
  obtain ⟨ptr,outside,slot,loaded⟩ := view
  rw [HeaderValue,moved,slot]
  exact whole_deref ((same.load outside).trans loaded)

theorem WholeLoan.kept (view : WholeLoan d mem rs₀)
    (same : Loop.Wiring.Kept keep mem after) (live : d ∈ keep) :
    WholeLoan d after rs₀ := by
  obtain ⟨ptr,outside,slot,loaded⟩ := view
  exact ⟨ptr,outside,(same.slot_eq live).trans slot,(same.load outside).trans loaded⟩

theorem WholeLoan.pass (view : WholeLoan d mem rs₀)
    (ambient₀ : ambient i mem after) (arg : after (.localSlot idx) =
      value push (mem (.localSlot d))) (fixed : (rs₀.map (value push)) = rs₀) :
    WholeLoan idx after rs₀ := by
  obtain ⟨ptr,outside,slot,loaded⟩ := view
  have next := ambient₀.load outside loaded
  rw [value,map_eq,fixed] at next
  exact ⟨migrate push ptr,Parents.outer_push _,by rw [arg,slot];rfl,next⟩

theorem HeaderPacket.binder_take (values : HeaderPacket .direct16 packet fields₀)
    (std : PreludeMethods lib radix other)
    (step : Transition lib 19 28 mem after) (proof : KeyPacket .direct16 packet mem) :
    WholeLoan 47 after ((fields₀.arrays.key.headD []).map rootWord) := by
  obtain ⟨ℓ,_,cell,ref⟩ := proof
  let rows := (fields₀.arrays.key.headD []).map rootWord
  let p := coefficientAddr .direct16 false ℓ
  have loaded : p.load mem = some (.vector rows) := values.coefficients false ℓ mem cell
  have outer : Loop.Wiring.Outer p := by intro _;exact nofun
  have held := step.kept (keep := []) std.safe rfl
  obtain ⟨q,_,_,valid,here,rfl,rfl⟩ := step
  obtain ⟨e,event,name,result,_,slot⟩ := Loop.produced (d := 47) (fn := 97) (j := 28) rfl valid here
  obtain ⟨m,sent⟩ := prepared_at valid here event
  have borrowed : m (.localSlot 48) = .pointer p none := by
    refine sent.ops.extract (lo := 8) (len := 2) ref rfl ?_
    intro before live
    rw [←overwrite live]
    rfl
  have active := ((sent.saved [] rfl).load (a₀ := p) outer).trans loaded
  have read : derefVec e.taken e.request.values = some e.answer.value :=
    std.value _ _ _ _ _ _ _ _ rfl name result
  have loan := (sent.moved 0 48 rfl).trans (congrArg some borrowed)
  obtain ⟨ys,stored,arg⟩ := vector_argument read loan
  cases Datum.vector.inj (Option.some.inj (stored.symm.trans active))
  exact ⟨p,outer,slot.trans arg,(held.load outer).trans loaded⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
