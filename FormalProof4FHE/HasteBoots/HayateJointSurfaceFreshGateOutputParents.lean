module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateOutputHandoff

@[expose] public section
/-! Classify the parent of a reached switch relay and recover its ciphertext arguments. -/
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
structure CipherSource (lib : Imports S) (pick : Decode α S) (entry : Input α S)
    (packet : Datum) (k : Nat) (g : HeaderData) : Prop where
  init : KeyOrigin lib entry packet k
  fields : HeaderPacket entry.api packet g
  data : ProjectedRows entry.api.kind g
  stable : ∀ solo, StableCipher solo g
  ready : SourceGates lib pick entry entry.api.kind g.statements
  gather : GatherMethods lib
  split : Splitting lib
  direct : ReadOnlyAt lib 5 286 derefVec

theorem CipherSource.relay (ctx : CipherSource lib pick entry packet k fields₀)
    (seen : Reach lib pick entry (relayId solo) x mem xs ans y a) :
    CipherColumns solo (enter (relayId solo) mem xs) fields₀ := by
  obtain ⟨i,j,_,_,_,_,_,_,parent,batch,single,call⟩ :=
    parent_frame seen (by cases entry.api <;> cases solo <;> decide)
  have init := ctx.init
  have host := init.host
  have front := Parents.front_of_reach init.seed host.foreign init.fixed parent
  have ready := ctx.ready
  have fields := ctx.fields
  have data := ctx.data
  cases solo with
  | true =>
    change (i == 5 && j == 290) = true at single
    simp only [Bool.and_eq_true,beq_iff_eq] at single
    obtain ⟨rfl,rfl⟩ := single
    obtain ⟨variant,main⟩ := front.direct rfl
    rw [variant] at ready fields data main
    have gates : ReadyGates .direct16 _ _ := ready _ _ _ _ _ _ parent
    exact gates.direct_columns data fields main (ctx.stable true) init.storage host.foreign
      ctx.gather ctx.split ctx.direct call
  | false =>
    change Parents.allowed i j 18 = true at batch
    simp only [Parents.allowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at batch
    rcases batch with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain ⟨variant,main,_⟩ := front.fused rfl
      rw [variant] at ready data
      obtain ⟨_,prior,sent⟩ := call
      obtain ⟨_,earlier,walk⟩ := prior.segment (srcPC := 369) (pcs := Parents.batchTail)
        Parents.batch_closed.2 (by decide) rfl
      have stored := main.kept init.live (Parents.batch_preserved host.foreign host.drops earlier)
      have gates : ReadyGates .batch _ _ := ready _ _ _ _ _ _ parent
      have outputs := ReadyGates.batch_cipher (pre := false) gates data init.storage host
        ctx.gather ctx.split earlier
      exact outputs.sent stored variant fields (ctx.stable false) walk sent host
    obtain ⟨variant,main⟩ := front.prefixed rfl
    have kind : entry.api.kind = .general17 := by
      rcases variant with version | version <;> rw [version] <;> rfl
    rw [kind] at ready data
    obtain ⟨_,prior,sent⟩ := call
    obtain ⟨_,earlier,walk⟩ := prior.segment (srcPC := 519) (pcs := Parents.nandTail)
      Parents.nand_closed.2 (by decide) rfl
    have stored := main.kept init.live
      (Parents.nand_preserved host.foreign host.drops host.boxes earlier)
    have gates : ReadyGates .general17 _ _ := ready _ _ _ _ _ _ parent
    have outputs := ReadyGates.batch_cipher (pre := true) gates data init.storage host
      ctx.gather ctx.split earlier
    exact outputs.sent stored variant fields (ctx.stable false) walk sent host

theorem CipherSource.columns (ctx : CipherSource lib pick entry packet k fields₀)
    (seen : Reach lib pick entry (keySite solo).path.method x mem xs ans y a) :
    CipherColumns solo (enter (keySite solo).path.method mem xs) fields₀ := by
  obtain ⟨i,j,_,_,_,_,_,_,parent,batch,single,call⟩ :=
    parent_frame seen (by cases entry.api <;> cases solo <;> decide)
  have edge : i = relayId solo ∧ j = 0 := by
    cases solo with
    | false =>
      change (i == 18 && j == 0) = true at batch
      simpa [relayId] using batch
    | true =>
      change (i == 17 && j == 0) = true at single
      simpa [relayId] using single
  obtain ⟨rfl,rfl⟩ := edge
  exact (ctx.relay parent).finish call

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
