module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStampRoleArray

@[expose] public section
/-! Follow all four stamped roles into the inner rotation verifier and its real parameter record. -/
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
variable {ids : Fin 4 → Digest} {ord : List (Fin 4)} {solo pre : Bool}
    {m₀ : Heap} {startPC : Nat}

/-- Selected machine words from the geometry of a public role. -/
structure ProfileWord where
  role : Fin 4
  field : Nat
  bits : Nat

def geometryWord (p : Addr) (slot : Nat) : Addr :=
  (profileGeometry p).field (.adt 16 none) slot

def ProfileWord.location (w : ProfileWord) (ptr : Addr) :=
  geometryWord (profileRole ptr w.role) w.field

def ProfileWords (mem : Heap) (ptr : Addr) (words : List ProfileWord) :=
  ∀ w ∈ words, (w.location ptr).load mem = some (.bits w.bits)

variable {words : List ProfileWord}

theorem ProfileWords.enter (stored : ProfileWords mem ptr words) (out : OuterAddr ptr)
    (copy : ambient k mem after) :
    ProfileWords after (migrate push ptr) words :=
  fun w h => copy.load (a₀ := w.location ptr) out (stored w h)

theorem ProfileWords.kept (stored : ProfileWords mem ptr words) (out : OuterAddr ptr)
    (keep₀ : SavedSlots keep mem after) : ProfileWords after ptr words :=
  fun w h => (keep₀.load (a₀ := w.location ptr) out).trans (stored w h)

theorem ProfileWords.existing (stored : ProfileWords mem ptr words) (out : OuterAddr ptr)
    (held : Existing mem after) : ProfileWords after ptr words :=
  fun w h => held.load (a₀ := w.location ptr) out (stored w h)

theorem ProfileWords.secure (stored : ProfileWords mem ptr words) (out : SecureRef true ptr)
    (held : Shielded true keep mem after) : ProfileWords after ptr words :=
  fun w h => (held.load (ptr := w.location ptr) out).trans (stored w h)

theorem pushed_allocation (loc : base ptr = some (.allocation ℓ)) :
    base (migrate push ptr) = some (.allocation (2*ℓ+1)) := by
  induction ptr with
  | root r =>
    have eq : r = .allocation ℓ := Option.some.inj loc
    subst r
    rfl
  | staticText => contradiction
  | field _ _ _ ih | element _ _ ih | metadata _ ih | slice _ _ ih => exact ih loc

def OnAllocation (addr : Addr) := ∃ n, base addr = some (.allocation n)

theorem OnAllocation.pushed (loc : OnAllocation ptr) : OnAllocation (migrate push ptr) := by
  obtain ⟨n,h⟩ := loc
  exact ⟨_,pushed_allocation h⟩

def rolesFact (ids : Fin 4 → Digest) (words : List ProfileWord) : BundleFact where
  holds m addr := RoleIds m addr ids ∧ ProfileWords m addr words ∧ OnAllocation addr
  enter h copy := ⟨h.1.enter copy,h.2.1.enter h.1.1 copy,h.2.2.pushed⟩

def parameterRef (n : Nat) := Datum.pointer (.root (.allocation n)) none

def stageAddr (n : Nat) := Addr.field (.root (.allocation n)) (.adt 43 none) 8

structure ParameterSet (mem : Heap) (ptr : Addr) (n : Nat) (ids : Fin 4 → Digest)
    (words : List ProfileWord := []) : Prop where
  roles : RoleIds mem ptr ids
  cell : mem (.allocation n) = parameterRecord ptr
  geometry : ProfileWords mem ptr words
  location : OnAllocation ptr

theorem parameter_push (a : Addr) :
    value push (parameterRecord a) = parameterRecord (migrate push a) := rfl

theorem ParameterSet.enter (params : ParameterSet mem ptr n ids words) (copy : ambient k mem after) :
    ParameterSet after (migrate push ptr) (2*n+1) ids words := by
  refine ⟨params.roles.enter copy,?_,params.geometry.enter params.roles.1 copy,params.location.pushed⟩
  obtain ⟨t,ys,held,rfl⟩ := copy
  exact (mirror k t ys (.allocation n)).trans
    ((congrArg (value push) ((held.allocations _).trans params.cell)).trans (parameter_push ptr))

theorem ParameterSet.kept (params : ParameterSet mem ptr n ids words) (saved : SavedSlots keep mem after) :
    ParameterSet after ptr n ids words :=
  ⟨params.roles.kept saved,(saved.allocations _).trans params.cell,
    params.geometry.kept params.roles.1 saved,params.location⟩

theorem ParameterSet.existing (params : ParameterSet mem ptr n ids words) (saved : Existing mem after) :
    ParameterSet after ptr n ids words :=
  ⟨params.roles.existing saved,(saved.occupied n (by rw [params.cell]; nofun)).trans params.cell,
    params.geometry.existing params.roles.1 saved,params.location⟩

def RotationParameters (mem : Heap) (ids : Fin 4 → Digest) (words : List ProfileWord := []) :=
  mem (.localSlot 1) = parameterRef 102 ∧ ∃ ptr, ParameterSet mem ptr 102 ids words

structure StampOrigin (lib : Imports S) (entry : Input α S) (ids : Fin 4 → Digest) : Prop where
  data : RoleIds entry.heap (.root (.allocation 0)) ids
  parameters : ParameterMethods lib
  host : Parents.Host lib
  storage : Storage lib

theorem StampOrigin.rotation_fields (init : StampOrigin lib entry ids)
    (geom : ProfileWords entry.heap (.root (.allocation 0)) words)
    (seen : Reach lib pick entry (role true v) x mem xs ans y a) :
    RotationParameters (enter (role true v) mem xs) ids words := by
  obtain ⟨i,_,_,_,_,_,_,parent,prev,call⟩ := rotation_parent seen
  obtain ⟨ptr,ref,data⟩ := BundleFact.reach (prop₀ := rolesFact ids words)
    ⟨init.data,geom,0,rfl⟩ init.host.foreign prev (by omega)
  obtain ⟨copy,cell,loan⟩ := init.parameters.position parent init.host.foreign ref call
  obtain ⟨roles,loaded,loc⟩ := data
  exact ⟨loan,_,roles.enter copy,cell.trans (parameter_push ptr),loaded.enter roles.1 copy,loc.pushed⟩

theorem StampOrigin.rotation (init : StampOrigin lib entry ids)
    (seen : Reach lib pick entry (role true v) x mem xs ans y a) :
    RotationParameters (enter (role true v) mem xs) ids :=
  init.rotation_fields (by intro w h; contradiction) seen

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
