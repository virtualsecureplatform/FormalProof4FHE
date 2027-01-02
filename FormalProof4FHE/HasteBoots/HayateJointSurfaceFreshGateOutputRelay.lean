module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateOutputColumn

@[expose] public section
/-! All three ciphertext inputs reach the inner switch routines. -/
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
theorem CipherColumns.finish (src : CipherColumns solo mem fields₀)
    (call : Nested lib (relayId solo) 0 (keySite solo).path.method mem after) :
    CipherColumns solo after fields₀ := by
  obtain ⟨m,before,sent⟩ := call
  have initial := relay_starts before
  subst m
  obtain ⟨mid,t,ys,ops,held,entered,args⟩ :=
    sent.unpack (keep := []) (by cases solo <;> rfl)
  have copy : ambient (keySite solo).path.method mem after := ⟨t,ys,held,entered⟩
  have acc : mid (.localSlot 11) = mem (.localSlot 4) := by
    cases solo with
    | false =>
      obtain ⟨_,_,h⟩ := src.acc.typed
      exact (ops.slice (lo := 8) (a := 23415) (b := 108892) (c := 533) (e := 23423) h rfl rfl).trans h.symm
    | true =>
      obtain ⟨_,_,h⟩ := src.acc.typed
      exact (ops.slice (lo := 8) (a := 18508) (b := 1371) (c := 533) (e := 18522) h rfl rfl).trans h.symm
  have masks : mid (.localSlot 12) = mem (.localSlot 5) := by
    cases solo with
    | false =>
      obtain ⟨_,_,h⟩ := src.masks.typed
      exact (ops.slice (lo := 10) (a := 23417) (b := 108893) (c := 533) (e := 23425) h rfl rfl).trans h.symm
    | true =>
      obtain ⟨_,_,h⟩ := src.masks.typed
      exact (ops.slice (lo := 10) (a := 15520) (b := 1371) (c := 533) (e := 21453) h rfl rfl).trans h.symm
  have bodies : mid (.localSlot 13) = mem (.localSlot 6) := by
    cases solo with
    | false =>
      obtain ⟨_,_,h⟩ := src.bodies.typed
      exact (ops.slice (lo := 12) (a := 18522) (b := 1371) (c := 533) (e := 18452) h rfl rfl).trans h.symm
    | true =>
      apply src.bodies.moved (off := 12) ops rfl
      intro x r shape h
      obtain ⟨_,rfl⟩ := shape
      rw [←overwrite h]
      rfl
  exact ⟨src.acc.renew copy ((args 3 11 (by cases solo <;> rfl)).trans (congrArg _ acc)),
    src.masks.renew copy ((args 4 12 (by cases solo <;> rfl)).trans (congrArg _ masks)),
    src.bodies.renew copy ((args 5 13 (by cases solo <;> rfl)).trans (congrArg _ bodies))⟩

def beforeNormalization := [0,2,4,7,11,14,16,18,20,22,24,26,28,30,32,34,36,37,40,44,46,47,49,53,55,57,59,63,66,69,
   70,71]

theorem CipherColumns.batch_received (src : CipherColumns false origin fields₀)
    (std : PreludeMethods lib radix other) (seen : Before lib 20 73 origin mem) :
    CipherColumns false mem fields₀ := by
  have path := seen.walk (pcs := beforeNormalization) Loop.Wiring.Prelude.keyPath_ok.1
    (by decide) rfl
  exact src.kept (path.kept std.safe (by decide +kernel))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
