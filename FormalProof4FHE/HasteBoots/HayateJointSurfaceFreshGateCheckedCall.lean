module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateCheckedMethod

@[expose] public section
/-! Extract the five actual arguments at each checked endpoint call. -/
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
open HayateRustUllbcMirror (Mirror)
variable {row obj₀ : Datum} {contents views : List Datum}
variable {mode : ColumnMode} {ref₀ : Datum} {slot₀ : Nat}
open Parents (slice_received vec_received asSlices reborrow Slicing)
variable {sTy rTy mTy tTy : Nat}
variable {tab : Datum} {table₀ : Datum}
variable {dims : Dimensions} {u : TableResult}
theorem CipherColumns.single_reply (cols : CipherColumns true mem fields₀)
    (tr : Transition lib 19 0 mem after)
    (endpoint : ReadOnlyAt lib 19 0 (checkedEndpoint dims true)) :
    ∃ u, TableRun dims true fields₀ u ∧ after (.localSlot 15) = fields₀.checked true u := by
  obtain ⟨mid,ev,obs⟩ := pure_step (d := 15) (fn := 941) tr endpoint rfl
  have ops := obs.ops
  have acc : mid (.localSlot 18) = mem (.localSlot 4) := by
    obtain ⟨_,_,h⟩ := cols.acc.typed
    exact (ops.slice (lo := 113) (a := 18508) (b := 1371) (c := 533) (e := 21453) h rfl rfl).trans h.symm
  have masks : mid (.localSlot 19) = mem (.localSlot 5) := by
    obtain ⟨_,_,h⟩ := cols.masks.typed
    exact (ops.slice (lo := 115) (a := 15520) (b := 1371) (c := 533) (e := 6829) h rfl rfl).trans h.symm
  have bodies : mid (.localSlot 20) = mem (.localSlot 6) := by
    apply cols.bodies.moved (off := 117) ops rfl
    intro x r shape h
    obtain ⟨_,rfl⟩ := shape
    rw [←overwrite h]
    rfl
  obtain ⟨u,run,result⟩ := cols.checked (obs.saved [] (by decide +kernel))
    ((obs.moved 2 18 rfl).trans (congrArg some acc))
    ((obs.moved 3 19 rfl).trans (congrArg some masks))
    ((obs.moved 4 20 rfl).trans (congrArg some bodies)) obs.answer
  exact ⟨u,run,obs.stored.trans result⟩

def ChecksBatch (other : Other) (dims : Dimensions) :=
  other 1075 = checkedEndpoint dims false

theorem CipherColumns.batch_reply (cols : CipherColumns false mem fields₀)
    (std : PreludeMethods lib radix other) (check : ChecksBatch other dims)
    (tr : Transition lib 20 73 mem after) :
    ∃ u, TableRun dims false fields₀ u ∧ after (.localSlot 78) = fields₀.checked false u := by
  obtain ⟨q,_,_,valid,here,rfl,rfl⟩ := tr
  obtain ⟨e,event,name,result,_,slot⟩ := Loop.produced (d := 78) (fn := 1075) (j := 73)
    rfl valid here
  obtain ⟨mid,prep⟩ := prepared_at valid here event
  have ops := prep.ops
  have read : other 1075 e.taken e.request.values = some e.answer.value :=
    std.value _ _ _ _ _ _ _ _ rfl name result
  rw [show other 1075 = _ from check] at read
  have acc : mid (.localSlot 81) = q.mem (.localSlot 4) := by
    obtain ⟨_,_,h⟩ := cols.acc.typed
    exact (ops.slice (lo := 9) (a := 23415) (b := 109234) (c := 533) (e := 41422) h rfl rfl).trans h.symm
  have masks : mid (.localSlot 82) = q.mem (.localSlot 5) := by
    obtain ⟨_,_,h⟩ := cols.masks.typed
    exact (ops.slice (lo := 11) (a := 23417) (b := 109236) (c := 533) (e := 41424) h rfl rfl).trans h.symm
  have bodies : mid (.localSlot 83) = q.mem (.localSlot 6) := by
    obtain ⟨_,_,h⟩ := cols.bodies.typed
    exact (ops.slice (lo := 13) (a := 18522) (b := 1371) (c := 533) (e := 18491) h rfl rfl).trans h.symm
  obtain ⟨u,run,result⟩ := cols.checked (prep.saved [] (by decide +kernel))
    ((prep.moved 2 81 rfl).trans (congrArg some acc))
    ((prep.moved 3 82 rfl).trans (congrArg some masks))
    ((prep.moved 4 83 rfl).trans (congrArg some bodies)) read
  exact ⟨u,run,slot.trans result⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
