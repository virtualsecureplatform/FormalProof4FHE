module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateOutputRelay

@[expose] public section
/-! The direct Rust handoff borrows the final accumulator and the output mask in place. -/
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
structure StableCipher (solo : Bool) (g : HeaderData) : Prop where
  acc : value push (g.ends solo) = g.ends solo
  mask : value push (g.outMasks solo) = g.outMasks solo
  body : value push (g.outBodies solo) = g.outBodies solo

theorem incoming_vector (copy : Mirror mem after)
    (read : ptr.load mem = some (.vector rows))
    (slot : after (.localSlot d) = value push (.pointer ptr (some rows.length)))
    (fixed : value push tgt = tgt) (eq : tgt = .vector rows) :
    IncomingColumn .vector after d tgt := by
  subst tgt
  exact .entered copy slot ⟨_,_,rfl⟩ (congrArg (Option.map Datum.vector) (vector_view read)) fixed

theorem HeaderPacket.direct_end (fields : HeaderPacket .direct16 packet fields₀)
    (service : ReadOnlyAt lib 5 286 derefVec)
    (safe : Storage lib) (main : Main packet .direct16 origin)
    (prior : Before lib 5 286 origin mem) (tr : Transition lib 5 286 mem after) :
    ∃ rows, fields₀.ends true = .vector rows ∧ WholeLoan 435 after rows := by
  obtain ⟨_,ℓ,cell,data⟩ := main
  let p := endpointAddr .direct16 ℓ
  have kept := safe.direct_prefix prior
  obtain ⟨mid,ev,obs⟩ := pure_step (d := 435) (fn := 73) tr service rfl
  have arg : mid (.localSlot 436) = .pointer p none := by
    apply obs.ops.extract (lo := 17) (len := 2) ((kept.slot_eq (by decide)).trans data) rfl
    intro m h
    rw [←overwrite h]
    rfl
  obtain ⟨rows,read,result⟩ := vector_argument obs.answer
    ((obs.moved 0 436 rfl).trans (congrArg some arg))
  have stored : p.load ev.taken = some (fields₀.ends true) :=
    fields.endpoints ℓ _ (((obs.saved [] rfl).allocations _).trans ((kept.allocations _).trans cell))
  have eq := Option.some.inj (stored.symm.trans read)
  refine ⟨rows,eq,?_⟩
  have outer : OuterAddr p := by intro _; exact nofun
  refine ⟨p,outer,obs.stored.trans result,?_⟩
  have held := (obs.kept (keep := []) rfl (by decide)).allocations ℓ
  exact (fields.endpoints ℓ _ (held.trans ((kept.allocations _).trans cell))).trans
    (congrArg some eq)

theorem DirectAt.sent (source₀ : DirectAt mem fields₀)
    (endpoint : ∃ rows, fields₀.ends true = .vector rows ∧ WholeLoan 435 mem rows)
    (stable : StableCipher true fields₀)
    (sent : Sends 5 290 17 mem after) : CipherColumns true after fields₀ := by
  obtain ⟨rows,eq,p,out,acc,load⟩ := endpoint
  obtain ⟨la,lb,ra,rb,oa,ob,masks,bodies,orig,ref⟩ := source₀
  obtain ⟨mid,t,ys,ops,held,entered,args⟩ := sent.unpack (keep := [82]) rfl
  have copy : Mirror t after := entered.symm ▸ mirror 17 t ys
  have accSlot := ops.slice (lo := 0) (dst := 434) (a := 8059) (b := 1371) (c := 533)
    (e := 8058) acc rfl rfl
  have maskSlot : mid (.localSlot 438) = gateBorrow statementSlot 4 oa := by
    refine ops.extract (lo := 3) (len := 2) ref rfl ?_
    intro m h
    rw [←overwrite h]
    let m₁ := replace m (.localSlot 85) (.data 4 none [gateBorrow statementSlot 0 la,lb,
      gateBorrow statementSlot 2 ra,rb,gateBorrow statementSlot 4 oa,linkCell ob])
    let m₂ := replace m₁ (.localSlot 463) (gateBorrow statementSlot 4 oa)
    have read := Parents.slice_borrow (mem := m₂) (src := 463) (dst := 438)
      (a₀ := statementSlot.field (.adt 129 none) 4) (k := oa.length)
      8088 1371 533 8062 rfl
    let step := localSteps [Parents.reborrow 463 438 8088 1371 533 8062] m₂
    change (step.bind fun t => some (t (.localSlot 438))) = _
    change step.map _ = _ at read
    cases hstep : step <;> rw [hstep] at read <;> exact read
  have bodySlot : mid (.localSlot 439) = linkCell ob := by
    refine ops.extract (lo := 6) (len := 1) ref rfl ?_
    intro m h
    rw [←overwrite h]
    rfl
  have stored : (statementSlot.field (.adt 129 none) 4).load t = some (.vector oa) := by
    rw [statementSlot,Addr.load,Addr.load,(held.slot_eq List.mem_cons_self).trans orig]
    rfl
  refine ⟨incoming_vector copy ((held.load out).trans load)
    ((args 3 434 rfl).trans (congrArg (value push) accSlot)) stable.acc eq,
    incoming_vector copy stored
      ((args 4 438 rfl).trans (congrArg (value push) maskSlot)) stable.mask masks,?_⟩
  refine IncomingColumn.entered copy
    ((args 5 439 rfl).trans (congrArg (value push) bodySlot)) ⟨ob,rfl⟩ ?_ stable.body
  exact congrArg some bodies.symm

theorem ReadyGates.direct_columns (ready : ReadyGates .direct16 origin fields₀.statements)
    (data : ProjectedRows .direct16 fields₀)
    (fields : HeaderPacket .direct16 packet fields₀)
    (main : Main packet .direct16 origin) (stable : StableCipher true fields₀)
    (safe : Storage lib) (host : Foreign lib) (service : GatherMethods lib)
    (split : Splitting lib) (reader : ReadOnlyAt lib 5 286 derefVec)
    (call : Nested lib 5 290 17 origin after) :
    CipherColumns true after fields₀ := by
  obtain ⟨_,before,sent⟩ := call
  obtain ⟨_,prior,path⟩ := before.segment (srcPC := 286) (pcs := [286])
    (transcript_unique _ rfl) (by decide) rfl
  have held := (safe.step (keep := [82,85]) rfl path.single (by decide +kernel)).kept
  exact ((ready.direct_cipher data safe host service split prior).through held).sent
    (fields.direct_end reader safe main prior path.single) stable sent

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
